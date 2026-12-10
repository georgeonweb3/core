import MonetaryInvariants.EmissionSpec

/-!
# Translated emission functions

Lean models of `crates/core-types/src/emission.rs`, following the shape an
Aeneas translation produces: one pure function per Rust function, integer
operations modelled on `Nat`.

`Nat` is a faithful model of the Rust `u64` arithmetic here because no
operation in `emission.rs` can overflow for any input:

* `INITIAL_SUBSIDY >> epoch` is only evaluated for `epoch < 33 < 64`, so the
  shift is total and equals division by `2 ^ epoch`.
* `HALVING_INTERVAL * epoch_subsidy e ≤ 210000 * 5000000000 = 1.05e15 < 2^64`.
* The `cumulative_epoch_supply` loop sums at most 33 such terms, so the
  running total stays below `3.5e16 < 2^64`.
* `(height % HALVING_INTERVAL) * epoch_subsidy _ ≤ 1.05e15`, and the final
  addition in `cumulative_block_supply` stays below `3.6e16 < 2^64`.

The overflow bounds are also proved in `EmissionAeneas.Equivalence`
(`cumulativeBlockSupplyRust_lt_u64`).
-/

namespace EmissionAeneas

open MonetaryInvariants

/-- Rust `TERMINAL_HALVING_EPOCH`. -/
def terminalHalvingEpoch : Nat := 33

/-- Translation of Rust `epoch_subsidy`:
`if epoch >= TERMINAL_HALVING_EPOCH { 0 } else { INITIAL_SUBSIDY >> epoch }`.
The `>>` is modelled as division by `2 ^ epoch`, exact for `epoch < 64`. -/
def epochSubsidyRust (epoch : Nat) : Nat :=
  if epoch >= terminalHalvingEpoch then 0 else initialSubsidy / (2 ^ epoch)

/-- Translation of Rust `block_subsidy`:
`epoch_subsidy(height / HALVING_INTERVAL)`. -/
def blockSubsidyRust (height : Nat) : Nat :=
  epochSubsidyRust (height / halvingInterval)

/-- Translation of the `while` loop in Rust `cumulative_epoch_supply`, as a
fold over the capped epoch range `0 .. min(epochs, TERMINAL_HALVING_EPOCH)`. -/
def cumulativeEpochSupplyRust (epochs : Nat) : Nat :=
  (List.range (Nat.min epochs terminalHalvingEpoch)).foldl
    (fun total e => total + halvingInterval * epochSubsidyRust e) 0

/-- Translation of Rust `cumulative_block_supply`:
`cumulative_epoch_supply(height / HALVING_INTERVAL)
  + (height % HALVING_INTERVAL) * epoch_subsidy(height / HALVING_INTERVAL)`. -/
def cumulativeBlockSupplyRust (height : Nat) : Nat :=
  cumulativeEpochSupplyRust (height / halvingInterval)
    + (height % halvingInterval) * epochSubsidyRust (height / halvingInterval)

end EmissionAeneas
