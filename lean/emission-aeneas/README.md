# Emission Aeneas spike (issue #61)

Lean models of `crates/core-types/src/emission.rs`, with machine-checked
functional-equivalence proofs against the spec-locked definitions in
`lean/monetary-invariants/MonetaryInvariants/EmissionSpec.lean`.

## Layout

- `EmissionAeneas/Translated.lean` — one pure function per Rust function
  (`epochSubsidyRust`, `blockSubsidyRust`, `cumulativeEpochSupplyRust`,
  `cumulativeBlockSupplyRust`), following the shape an Aeneas translation
  produces. The Rust `while` loop becomes a fold over the capped epoch range.
- `EmissionAeneas/Equivalence.lean` — equivalence theorems:
  - `epochSubsidyRust_eq` — the Rust `epoch >= 33` guard agrees with the
    spec's division (`2^33 > initialSubsidy`, so the spec value is `0` past
    epoch 33).
  - `blockSubsidyRust_eq`
  - `cumulativeEpochSupplyRust_eq` — the loop capped at 33 epochs equals the
    spec's uncapped recursion, because terms past epoch 33 vanish.
  - `cumulativeBlockSupplyRust_eq` — via
    `cumulativeBlockSupply_eq_formula`, the spec's per-block recursion equals
    the Rust closed form `epochs * interval + remainder * subsidy`.
  - `cumulativeBlockSupplyRust_lt_u64` — the cumulative supply is always
    `< 2^64`, which justifies modelling the Rust `u64` arithmetic with
    `Nat`: no operation in `emission.rs` can overflow (the shift is only
    evaluated for `epoch < 33`, and every product/sum is bounded by
    `34 * 210000 * 5000000000 < 2^64`).

## Verification

```
cd lean/emission-aeneas
lake build
lake exe axioms
```

All theorems depend only on `{propext, Classical.choice, Quot.sound}`; no
`sorry`, no `sorryAx`, no custom axioms.

## Toolchain provenance

This spike was produced in a sandboxed environment without network access to
install Charon/Aeneas, so the translation in `Translated.lean` was written by
hand in Aeneas output style (pure functions, explicit loop-to-fold
conversion) rather than emitted by the Charon+Aeneas pipeline. To reproduce
the translation mechanically:

- Charon: https://github.com/AeneasVerif/charon (pin the commit used)
- Aeneas: https://github.com/AeneasVerif/aeneas (pin the commit used)

```
charon cargo --preset=aeneas
aeneas -backend lean emission.llbc
```

The equivalence proofs are written against the translated function
signatures only, so they carry over to a mechanically generated translation
with the same definitions; the one modelling choice to re-check against a
generated translation is the `Nat` model of `u64` arithmetic, justified by
`cumulativeBlockSupplyRust_lt_u64`.
