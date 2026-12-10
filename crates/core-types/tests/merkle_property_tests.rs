//! Randomized property tests for the domain-separated Merkle tree
//! (`crates/core-types/src/merkle.rs`), issue #55.
//!
//! The existing unit tests enumerate `n = 1..=17` with fixed bit flips. This
//! suite extends coverage to random tree sizes `n` in `1..=1024`, random leaf
//! bytes, random indices, and random mutations, checking:
//!
//! 1. **Completeness:** `domain_merkle_proof` output verifies against
//!    `domain_merkle_root` (every index for `n = 1..=64`, plus random indices
//!    of 300 random trees with `n` in `1..=1024`, including boundary sizes).
//! 2. **Mutation soundness:** flipping a random bit of any sibling, flipping
//!    a bit of `leaf_bytes` (or appending/truncating a byte), changing
//!    `leaf_index` to a different real index, presenting a different real
//!    leaf at this index, and truncating / extending / reordering the proof
//!    all make verification fail. Reordering is checked by full reversal,
//!    every adjacent swap, and rotation; sibling replacement with random,
//!    zero, and padding digests is checked too.
//! 3. **Depth binding:** any `leaf_count` whose `expected_merkle_depth`
//!    differs from the tree depth fails, including counts still greater than
//!    the leaf index so the rejection comes from the depth check rather than
//!    the index bound. As a positive control, a `leaf_count` with the *same*
//!    depth still verifies, exactly as documented on
//!    `verify_domain_merkle_proof`.
//! 4. **Padding:** for non-power-of-two `n`, nothing verifies at a padding
//!    index `n..2^d`, even with `leaf_count = 2^d`: not the duplicated-tree
//!    proof, not the real last leaf with its own proof, not attacker-chosen
//!    bytes with a random proof, and not attacker bytes paired with the
//!    *correct* sibling path of that padding position taken from the padded
//!    tree itself (the strongest form: the path is right, only the leaf
//!    digest differs from the padding sentinel).
//! 5. **No duplicate-leaf collision:** the root of `leaves` differs from the
//!    root of `leaves` with the last leaf duplicated up to a power of two
//!    (and from the root after a single last-leaf duplication).
//!
//! Beyond the five properties, the suite also checks that an internal node
//! presented as a leaf (the PR #46 second-preimage shape) is rejected on
//! random subtrees, that a proof from one tree fails against the root of a
//! second tree differing in one leaf, and that flipping one bit of any leaf
//! changes the root.
//!
//! ## Determinism and hash choice
//!
//! Randomness comes from a splitmix64 PRNG seeded with fixed constants (one
//! seed per test), so every failure reproduces exactly; there are no new
//! dependencies. The test hash `h32` is a splitmix64 sponge (four lanes,
//! fixed per-lane seeds): the one-byte domain tag is absorbed as input in a
//! packed header word with the lane index and the input length, so the tag
//! cannot cancel and leaf / node / padding digests stay separated. Mutation assertions are made sound by
//! first asserting that the mutated input recomputes to a root different
//! from the tree root (or, for length mutations, that the length differs
//! from the expected depth): verification failure then follows from the
//! verifier's own computation, not from hash-collision luck. All seeds below
//! were verified locally in both debug and release profiles.

use core_types::merkle::{
    domain_merkle_proof, domain_merkle_root, expected_merkle_depth, hash_internal_node,
    padding_digest, verify_domain_merkle_proof, LEAF_DOMAIN_TAG,
};
// ---------------------------------------------------------------------------
// Test hash: splitmix64-sponge h32 with real tag separation.
// ---------------------------------------------------------------------------

/// Splitmix64 finalizer (Stafford variant): a bijective 64-bit avalanche
/// mixer. Used both as the sponge permutation below and (in `Rng`) as the
/// PRNG output function.
fn mix64(mut z: u64) -> u64 {
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// 32-byte domain-separated test hash.
///
/// Four independent lanes each run a splitmix64 sponge and contribute 8
/// output bytes. A lane's state is seeded from a fixed per-lane constant
/// XORed with one packed header word (`tag`, lane index, and `data.len()`),
/// then absorbs `data` in 8-byte little-endian blocks; the final partial
/// block is zero-padded with its length mixed into the top byte, and the
/// total length is absorbed again at the end, so distinct lengths cannot
/// alias. The tag is absorbed as input, so changing the tag changes every
/// lane; there is no per-tag keying trick that could make the tag cancel.
fn h32(tag: u8, data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for lane in 0..4u64 {
        // One packed header word: tag, lane, and length, then the payload.
        let header = (tag as u64) | (lane << 8) | ((data.len() as u64) << 16);
        let mut state = mix64(
            0x0706_0504_0302_0100u64.wrapping_add(lane.wrapping_mul(0x9E37_79B9_7F4A_7C15))
                ^ header,
        );
        let mut chunks = data.chunks_exact(8);
        for chunk in &mut chunks {
            state = mix64(state ^ u64::from_le_bytes(chunk.try_into().unwrap()));
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut last = [0u8; 8];
            last[..rem.len()].copy_from_slice(rem);
            state = mix64(state ^ u64::from_le_bytes(last) ^ ((rem.len() as u64) << 56));
        }
        state = mix64(state ^ (data.len() as u64));
        out[lane as usize * 8..lane as usize * 8 + 8].copy_from_slice(&state.to_le_bytes());
    }
    out
}

// ---------------------------------------------------------------------------
// Deterministic PRNG (splitmix64) and generators.
// ---------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        mix64(self.0)
    }

    /// Uniform value in `0..bound` (bound > 0), via modulo reduction; the
    /// slight bias is irrelevant for test generation.
    fn below(&mut self, bound: usize) -> usize {
        debug_assert!(bound > 0);
        (self.next_u64() % bound as u64) as usize
    }

    /// Uniform value in `lo..=hi`.
    fn range_inclusive(&mut self, lo: usize, hi: usize) -> usize {
        lo + self.below(hi - lo + 1)
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            out.extend_from_slice(&self.next_u64().to_le_bytes());
        }
        out.truncate(len);
        out
    }

    fn digest(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for chunk in out.chunks_mut(8) {
            chunk.copy_from_slice(&self.next_u64().to_le_bytes()[..chunk.len()]);
        }
        out
    }

    /// Random leaf: length 0..=64, biased away from empty so bit flips are
    /// usually available; empty leaves still occur and are handled.
    fn leaf(&mut self) -> Vec<u8> {
        let len = match self.below(8) {
            0 => 0,
            1 => 1,
            _ => self.range_inclusive(2, 64),
        };
        self.bytes(len)
    }

    fn leaves(&mut self, n: usize) -> Vec<Vec<u8>> {
        (0..n).map(|_| self.leaf()).collect()
    }

    /// Random tree size in `1..=1024`, biased toward boundaries: powers of
    /// two and their neighbours occur with elevated probability.
    fn tree_size(&mut self) -> usize {
        match self.below(6) {
            0 => 1usize << self.below(11),                       // 1, 2, 4, ..., 1024
            1 => ((1usize << self.below(10)) + 1).min(1024),     // just above a power of two
            2 => (1usize << self.range_inclusive(1, 10)) - 1,  // just below a power of two
            _ => self.range_inclusive(1, 1024),
        }
    }
}

// ---------------------------------------------------------------------------
// Helpers.
// ---------------------------------------------------------------------------

fn root_of(leaves: &[Vec<u8>]) -> [u8; 32] {
    domain_merkle_root(h32, leaves).expect("non-empty tree has a root")
}

fn proof_of(leaves: &[Vec<u8>], index: usize) -> Vec<[u8; 32]> {
    domain_merkle_proof(h32, leaves, index).expect("in-range index has a proof")
}

fn verifies(leaf: &[u8], index: usize, count: usize, proof: &[[u8; 32]], root: &[u8; 32]) -> bool {
    verify_domain_merkle_proof(h32, leaf, index as u64, count as u64, proof, root)
}

/// Recomputes the root the way the verifier does (leaf digest folded with the
/// proof under the index bits), ignoring the verifier's bounds checks. Used
/// to prove a mutation really changes the recomputed root before asserting
/// that verification fails.
fn recomputed_root(leaf: &[u8], index: usize, proof: &[[u8; 32]]) -> [u8; 32] {
    let mut cur = h32(LEAF_DOMAIN_TAG, leaf);
    let mut idx = index;
    for sibling in proof {
        cur = if idx & 1 == 0 {
            hash_internal_node(&h32, &cur, sibling)
        } else {
            hash_internal_node(&h32, sibling, &cur)
        };
        idx >>= 1;
    }
    cur
}

/// Builds every level of the padded tree (leaf level first), mirroring the
/// normative tree shape. Lets tests extract the correct sibling path for any
/// position — including padding positions the builder refuses to prove — and
/// cross-check it against `domain_merkle_proof` for real indices.
fn padded_levels(leaves: &[Vec<u8>]) -> Vec<Vec<[u8; 32]>> {
    let depth = expected_merkle_depth(leaves.len() as u64).expect("non-empty tree");
    let width = 1usize << depth;
    let mut level: Vec<[u8; 32]> = leaves.iter().map(|l| h32(LEAF_DOMAIN_TAG, l)).collect();
    level.resize(width, padding_digest(&h32));
    let mut levels = vec![level];
    while levels.last().unwrap().len() > 1 {
        let prev = levels.last().unwrap();
        let next: Vec<[u8; 32]> = prev
            .chunks_exact(2)
            .map(|pair| hash_internal_node(&h32, &pair[0], &pair[1]))
            .collect();
        levels.push(next);
    }
    levels
}

fn path_from_levels(levels: &[Vec<[u8; 32]>], index: usize) -> Vec<[u8; 32]> {
    let mut idx = index;
    let mut proof = Vec::new();
    for level in &levels[..levels.len() - 1] {
        proof.push(level[idx ^ 1]);
        idx >>= 1;
    }
    proof
}

/// Flips one bit of `bytes` in place; empty input gains a byte instead, so
/// the result always differs from the input.
fn flip_random_bit(rng: &mut Rng, bytes: &mut Vec<u8>) {
    if bytes.is_empty() {
        bytes.push(0xA5);
        return;
    }
    let bit = rng.below(bytes.len() * 8);
    bytes[bit / 8] ^= 1 << (bit % 8);
}

// ---------------------------------------------------------------------------
// Property 1: completeness.
// ---------------------------------------------------------------------------

#[test]
fn completeness_every_index_for_n_up_to_64() {
    let mut rng = Rng::new(0x55_0001);
    assert_eq!(domain_merkle_root(h32, &[] as &[Vec<u8>]), None);
    for n in 1..=64usize {
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        // Root computation is deterministic.
        assert_eq!(root_of(&leaves), root, "n={n}: root not deterministic");
        let depth = expected_merkle_depth(n as u64).unwrap();
        assert_eq!(domain_merkle_proof(h32, &leaves, n), None, "n={n}");
        let levels = padded_levels(&leaves);
        assert_eq!(levels.last().unwrap()[0], root, "n={n}: level builder disagrees");
        for i in 0..n {
            // Paths come from one level computation (the builder rebuilds
            // the tree per call, which would make this loop quadratic); the
            // builder itself is cross-checked against the levels at the
            // first, middle, and last index of every tree, and at random
            // indices in the random-tree tests.
            let proof = path_from_levels(&levels, i);
            assert_eq!(proof.len(), depth, "n={n} i={i}: proof length");
            if i == 0 || i == n / 2 || i == n - 1 {
                assert_eq!(proof_of(&leaves, i), proof, "n={n} i={i}: builder vs levels");
            }
            assert!(verifies(&leaves[i], i, n, &proof, &root), "n={n} i={i}: valid proof rejected");
        }
    }
}

#[test]
fn completeness_random_trees_up_to_1024() {
    let mut rng = Rng::new(0x55_0002);
    // Boundary sizes first, then 400 random trees.
    let mut sizes: Vec<usize> = vec![1, 2, 3, 1023, 1024];
    for _ in 0..300 {
        sizes.push(rng.tree_size());
    }
    for n in sizes {
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let depth = expected_merkle_depth(n as u64).unwrap();
        let levels = padded_levels(&leaves);
        // Several random indices per tree, plus both ends. Paths come from
        // the levels; the builder is cross-checked at one index per tree.
        let mut indices = vec![0, n - 1];
        for _ in 0..3 {
            indices.push(rng.below(n));
        }
        for (k, i) in indices.into_iter().enumerate() {
            let proof = path_from_levels(&levels, i);
            assert_eq!(proof.len(), depth, "n={n} i={i}");
            if k == 0 {
                assert_eq!(proof_of(&leaves, i), proof, "n={n} i={i}: builder vs levels");
            }
            assert!(verifies(&leaves[i], i, n, &proof, &root), "n={n} i={i}: valid proof rejected");
        }
    }
}

// ---------------------------------------------------------------------------
// Property 2: mutation soundness.
// ---------------------------------------------------------------------------

#[test]
fn mutation_soundness_random_trees() {
    let mut rng = Rng::new(0x55_0003);
    let sentinel = padding_digest(&h32);
    for round in 0..200 {
        let n = rng.range_inclusive(2, 1024);
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let i = rng.below(n);
        let proof = proof_of(&leaves, i);
        let depth = proof.len();
        assert!(depth >= 1);
        assert!(verifies(&leaves[i], i, n, &proof, &root), "round {round}: baseline rejected");

        // (a) Flip a random bit of each sibling in turn.
        for k in 0..depth {
            let mut bad = proof.clone();
            let bit = rng.below(256);
            bad[k][bit / 8] ^= 1 << (bit % 8);
            assert_ne!(
                recomputed_root(&leaves[i], i, &bad),
                root,
                "round {round} n={n} i={i} k={k}: sibling flip kept the root (seed collision)"
            );
            assert!(!verifies(&leaves[i], i, n, &bad, &root), "round {round}: flipped sibling accepted");
        }

        // (b) Replace each sibling with a random digest, the zero digest,
        // and the padding sentinel.
        for k in 0..depth {
            for replacement in [rng.digest(), [0u8; 32], sentinel] {
                if replacement == proof[k] {
                    continue;
                }
                let mut bad = proof.clone();
                bad[k] = replacement;
                assert_ne!(recomputed_root(&leaves[i], i, &bad), root, "round {round} k={k}");
                assert!(!verifies(&leaves[i], i, n, &bad, &root), "round {round}: replaced sibling accepted");
            }
        }

        // (c) Flip a bit of leaf_bytes; also append and truncate a byte.
        let mut bad_leaf = leaves[i].clone();
        flip_random_bit(&mut rng, &mut bad_leaf);
        assert_ne!(bad_leaf, leaves[i]);
        assert_ne!(recomputed_root(&bad_leaf, i, &proof), root, "round {round}");
        assert!(!verifies(&bad_leaf, i, n, &proof, &root), "round {round}: flipped leaf accepted");

        let mut appended = leaves[i].clone();
        appended.push(rng.next_u64() as u8);
        assert!(!verifies(&appended, i, n, &proof, &root), "round {round}: extended leaf accepted");
        if !leaves[i].is_empty() {
            let truncated = &leaves[i][..leaves[i].len() - 1];
            assert!(!verifies(truncated, i, n, &proof, &root), "round {round}: truncated leaf accepted");
        }

        // (d) Change leaf_index to a different real index: neighbours, both
        // ends, and random others.
        let mut wrong_indices = vec![(i + 1) % n, (i + n - 1) % n, 0, n - 1];
        for _ in 0..3 {
            wrong_indices.push(rng.below(n));
        }
        for j in wrong_indices {
            if j == i || leaves[j] == leaves[i] {
                // If the same leaf bytes also sit at index j (duplicate
                // leaves occur in random trees, e.g. two empty leaves), the
                // proof can genuinely authenticate them there too — that is
                // correct behaviour, not a soundness break, so only indices
                // holding different leaf bytes are asserted.
                continue;
            }
            assert_ne!(
                recomputed_root(&leaves[i], j, &proof),
                root,
                "round {round} n={n} i={i} j={j}: wrong index kept the root (seed collision)"
            );
            assert!(!verifies(&leaves[i], j, n, &proof, &root), "round {round}: wrong index accepted");
        }

        // (e) Present a different real leaf at this index with this proof.
        let j = (i + 1 + rng.below(n - 1)) % n;
        if leaves[j] != leaves[i] {
            assert_ne!(recomputed_root(&leaves[j], i, &proof), root, "round {round}");
            assert!(!verifies(&leaves[j], i, n, &proof, &root), "round {round}: foreign leaf accepted");
        }

        // (f) Truncate at every cut, and extend with a random step, the
        // root, and a repeat of the last step. Length mutations fail by the
        // depth check, independent of the hash.
        for cut in 0..depth {
            assert!(!verifies(&leaves[i], i, n, &proof[..cut], &root), "round {round}: truncated proof accepted");
        }
        for extra in [rng.digest(), root, proof[depth - 1], sentinel] {
            let mut longer = proof.clone();
            longer.push(extra);
            assert!(!verifies(&leaves[i], i, n, &longer, &root), "round {round}: extended proof accepted");
        }
        let mut prepended = vec![rng.digest()];
        prepended.extend_from_slice(&proof);
        assert!(!verifies(&leaves[i], i, n, &prepended, &root), "round {round}: prepended proof accepted");

        // (g) Reorder: full reversal, every adjacent swap, and rotation.
        // A reordering that happens to reproduce the original proof (equal
        // siblings) is skipped, and every asserted case is first shown to
        // recompute to a different root.
        if depth >= 2 {
            let mut reordered_cases: Vec<Vec<[u8; 32]>> = Vec::new();
            let mut reversed = proof.clone();
            reversed.reverse();
            reordered_cases.push(reversed);
            for k in 0..depth - 1 {
                let mut swapped = proof.clone();
                swapped.swap(k, k + 1);
                reordered_cases.push(swapped);
            }
            let mut rotated = proof.clone();
            rotated.rotate_left(1);
            reordered_cases.push(rotated);
            for bad in reordered_cases {
                if bad == proof {
                    continue;
                }
                assert_ne!(recomputed_root(&leaves[i], i, &bad), root, "round {round}: reorder kept root");
                assert!(!verifies(&leaves[i], i, n, &bad, &root), "round {round}: reordered proof accepted");
            }
        }
    }
}

#[test]
fn single_leaf_tree_mutations() {
    let mut rng = Rng::new(0x55_0004);
    for round in 0..50 {
        let leaf = rng.leaf();
        let leaves = vec![leaf.clone()];
        let root = root_of(&leaves);
        assert_eq!(root, h32(LEAF_DOMAIN_TAG, &leaf));
        assert!(verifies(&leaf, 0, 1, &[], &root), "round {round}");
        // Any non-empty proof fails (depth is 0).
        assert!(!verifies(&leaf, 0, 1, &[rng.digest()], &root));
        assert!(!verifies(&leaf, 0, 1, &[root], &root));
        // Flipped leaf fails.
        let mut bad = leaf.clone();
        flip_random_bit(&mut rng, &mut bad);
        assert!(!verifies(&bad, 0, 1, &[], &root));
        // leaf_count 0 and 2 fail (no depth / wrong depth).
        assert!(!verifies(&leaf, 0, 0, &[], &root));
        assert!(!verifies(&leaf, 0, 2, &[], &root));
        // The root itself presented as a leaf fails (tag separation).
        assert!(!verifies(&root, 0, 1, &[], &root));
    }
}

// ---------------------------------------------------------------------------
// Property 3: depth binding.
// ---------------------------------------------------------------------------

#[test]
fn depth_binding_random_trees() {
    let mut rng = Rng::new(0x55_0005);
    for round in 0..200 {
        let n = rng.range_inclusive(2, 1024);
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let i = rng.below(n);
        let proof = proof_of(&leaves, i);
        let depth = expected_merkle_depth(n as u64).unwrap();

        // Candidate counts with a different depth, all kept above the leaf
        // index so rejection must come from the depth check, not the index
        // bound: the smallest count of the next depth up, a random count of
        // a higher depth, and (when it stays above the index) the largest
        // count of the next depth down.
        let mut bad_counts: Vec<usize> = vec![(1usize << depth) + 1];
        let higher_depth = depth + rng.range_inclusive(1, 3);
        bad_counts.push(rng.range_inclusive((1usize << (higher_depth - 1)) + 1, 1usize << higher_depth));
        if depth >= 2 {
            let lower = 1usize << (depth - 1);
            if lower > i {
                bad_counts.push(lower);
            }
            let lower_random = rng.range_inclusive((1usize << (depth - 2)) + 1, lower);
            if lower_random > i {
                bad_counts.push(lower_random);
            }
        }
        for count in bad_counts {
            assert!(count > i, "round {round}: precondition count > index");
            assert_ne!(
                expected_merkle_depth(count as u64),
                Some(depth),
                "round {round}: precondition different depth"
            );
            assert!(
                !verifies(&leaves[i], i, count, &proof, &root),
                "round {round} n={n} i={i} count={count}: wrong-depth count accepted"
            );
        }

        // leaf_count = 0 has no depth and always fails.
        assert!(!verifies(&leaves[i], i, 0, &proof, &root));

        // Positive control: a different count with the SAME depth still
        // verifies, as documented (`leaf_count` is not authenticated; only
        // its depth is bound). This proves the rejections above are caused
        // by the depth difference, not by the count merely differing.
        let same_depth_count = if n > (1usize << (depth - 1)) + 1 {
            n - 1 // still depth `depth` when n is not just above a power of two
        } else {
            n + 1 // n = 2^(d-1)+1 (or 2): n+1 keeps depth d for d >= 2
        };
        if same_depth_count != n
            && same_depth_count > i
            && expected_merkle_depth(same_depth_count as u64) == Some(depth)
        {
            assert!(
                verifies(&leaves[i], i, same_depth_count, &proof, &root),
                "round {round} n={n} i={i}: same-depth count should verify per the documented contract"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Property 4: padding.
// ---------------------------------------------------------------------------

#[test]
fn padding_positions_never_verify() {
    let mut rng = Rng::new(0x55_0006);
    let sentinel = padding_digest(&h32);
    let mut checked = 0usize;
    while checked < 150 {
        let n = rng.range_inclusive(3, 1024);
        if n.is_power_of_two() {
            continue;
        }
        checked += 1;
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let depth = expected_merkle_depth(n as u64).unwrap();
        let width = 1usize << depth;
        let levels = padded_levels(&leaves);
        let last = leaves.last().unwrap().clone();
        let last_proof = proof_of(&leaves, n - 1);

        // The duplicated tree (last leaf repeated to full width) and its
        // proofs for the padding positions.
        let mut dup = leaves.clone();
        while dup.len() < width {
            dup.push(last.clone());
        }
        let dup_levels = padded_levels(&dup);

        // Every padding index when there are few, else a sample of 8 plus
        // both ends.
        let mut pad_indices: Vec<usize> = (n..width).collect();
        if pad_indices.len() > 10 {
            let mut sampled = vec![n, width - 1];
            for _ in 0..8 {
                sampled.push(rng.range_inclusive(n, width - 1));
            }
            pad_indices = sampled;
        }

        // Cross-check the level-extracted duplicated-tree path against the
        // builder once per tree (per-index builder calls would be quadratic).
        assert_eq!(
            path_from_levels(&dup_levels, n),
            proof_of(&dup, n),
            "n={n}: level path vs builder"
        );

        for p in pad_indices {
            // Precondition for the strongest case below: no attacker leaf
            // digest used here equals the padding sentinel.
            let true_path = path_from_levels(&levels, p);
            let dup_path = path_from_levels(&dup_levels, p);

            let attacker_leaves: Vec<Vec<u8>> = vec![
                last.clone(),
                Vec::new(),
                rng.leaf(),
                vec![0x02], // padding tag byte as leaf payload
                sentinel.to_vec(),
            ];
            for attacker in &attacker_leaves {
                assert_ne!(
                    h32(LEAF_DOMAIN_TAG, attacker),
                    sentinel,
                    "n={n} p={p}: attacker leaf digest hit the sentinel (seed collision)"
                );
                // (a) Correct sibling path of this padding position, full
                // width count: only the leaf digest is wrong, and that is
                // enough — the recomputed root differs.
                assert_ne!(recomputed_root(attacker, p, &true_path), root, "n={n} p={p}");
                assert!(
                    !verifies(attacker, p, width, &true_path, &root),
                    "n={n} p={p}: padding position verified with its true path"
                );
                // (b) Duplicated-tree proof at this position.
                assert!(
                    !verifies(attacker, p, width, &dup_path, &root),
                    "n={n} p={p}: padding position verified with duplicated-tree proof"
                );
                // (c) Random proof of the correct length.
                let random_proof: Vec<[u8; 32]> = (0..depth).map(|_| rng.digest()).collect();
                assert!(
                    !verifies(attacker, p, width, &random_proof, &root),
                    "n={n} p={p}: padding position verified with random proof"
                );
                // (d) Honest count: rejected by the index bound as well.
                assert!(!verifies(attacker, p, n, &true_path, &root), "n={n} p={p}");
            }

            // (e) The real last leaf with its own genuine proof, moved to
            // the padding index.
            assert!(
                !verifies(&last, p, width, &last_proof, &root),
                "n={n} p={p}: last leaf verified at padding index with its own proof"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Property 5: no duplicate-leaf collision.
// ---------------------------------------------------------------------------

#[test]
fn no_duplicate_leaf_collision() {
    let mut rng = Rng::new(0x55_0007);
    let mut checked = 0usize;
    while checked < 150 {
        let n = rng.range_inclusive(3, 1024);
        if n.is_power_of_two() {
            continue;
        }
        checked += 1;
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let width = 1usize << expected_merkle_depth(n as u64).unwrap();

        // Last leaf duplicated up to a power of two (CVE-2012-2459 shape).
        let mut dup = leaves.clone();
        while dup.len() < width {
            dup.push(leaves.last().unwrap().clone());
        }
        assert_ne!(root, root_of(&dup), "n={n}: padded root collides with duplicated root");

        // A single duplication of the last leaf also changes the root,
        // whether or not n+1 is a power of two.
        let mut once = leaves.clone();
        once.push(leaves.last().unwrap().clone());
        assert_ne!(root, root_of(&once), "n={n}: single duplication kept the root");

        // And no proof from the duplicated tree verifies against the padded
        // root at a real index either (roots differ, so paths must too).
        let i = rng.below(n);
        let dup_proof = proof_of(&dup, i);
        assert!(
            !verifies(&leaves[i], i, width, &dup_proof, &root),
            "n={n} i={i}: duplicated-tree proof verified against padded root"
        );
    }
}

// ---------------------------------------------------------------------------
// Beyond the five properties: domain separation and cross-tree binding.
// ---------------------------------------------------------------------------

#[test]
fn internal_node_cannot_be_presented_as_leaf() {
    // PR #46 second-preimage shape on random subtrees: take a real internal
    // node `H(0x01 || left || right)`, present `left || right` (64 bytes) as
    // a leaf with the proof shortened by one level and the count halved.
    // Tag separation (0x00 vs 0x01) must reject it.
    let mut rng = Rng::new(0x55_0008);
    for round in 0..100 {
        let n = rng.range_inclusive(4, 1024);
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let levels = padded_levels(&leaves);
        // Pick a random internal node at a random level above the leaves.
        let level = rng.below(levels.len() - 1); // children live at this level
        let node_index = rng.below(levels[level].len() / 2);
        let left = levels[level][2 * node_index];
        let right = levels[level][2 * node_index + 1];
        let mut forged_leaf = Vec::with_capacity(64);
        forged_leaf.extend_from_slice(&left);
        forged_leaf.extend_from_slice(&right);

        // The forged leaf's digest must differ from the internal node.
        let node = hash_internal_node(&h32, &left, &right);
        assert_ne!(h32(LEAF_DOMAIN_TAG, &forged_leaf), node, "round {round}: tag separation failed");

        // Proof above the node, and a count whose depth matches its length.
        let mut idx = node_index;
        let mut forged_proof = Vec::new();
        for lvl in &levels[level + 1..levels.len() - 1] {
            forged_proof.push(lvl[idx ^ 1]);
            idx >>= 1;
        }
        let forged_count = 1usize << forged_proof.len();
        assert!(
            !verifies(&forged_leaf, node_index, forged_count, &forged_proof, &root),
            "round {round} n={n} level={level}: internal node verified as leaf"
        );
        // Also against the honest count with the full-length honest proof of
        // the left child.
        let honest_proof = path_from_levels(&levels, node_index << level);
        assert!(
            !verifies(&forged_leaf, node_index << level, n, &honest_proof, &root),
            "round {round}: forged leaf verified with honest proof"
        );
    }
}

#[test]
fn proofs_are_bound_to_their_tree_and_root_is_leaf_sensitive() {
    let mut rng = Rng::new(0x55_0009);
    for round in 0..100 {
        let n = rng.range_inclusive(2, 512);
        let leaves = rng.leaves(n);
        let root = root_of(&leaves);
        let i = rng.below(n);
        let proof = proof_of(&leaves, i);

        // A second tree differing in exactly one leaf (a flipped bit).
        let j = rng.below(n);
        let mut other = leaves.clone();
        flip_random_bit(&mut rng, &mut other[j]);
        let other_root = root_of(&other);
        assert_ne!(root, other_root, "round {round}: one-bit leaf change kept the root");
        assert!(
            !verifies(&leaves[i], i, n, &proof, &other_root),
            "round {round}: proof verified against a foreign root"
        );
        if j != i {
            // The foreign tree's changed leaf does not verify here either.
            assert!(
                !verifies(&other[j], j, n, &proof_of(&other, j), &root),
                "round {round}: foreign leaf verified against this root"
            );
        }
    }
}
