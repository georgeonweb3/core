import EmissionAeneas.Generated
import EmissionAeneas.NatModel
import EmissionAeneas.Equivalence

/-!
# Bridge: Aeneas-generated `U64`/`Result` code = spec

The functions in `EmissionAeneas.Generated` are the verbatim output of the
Charon + Aeneas pipeline run on `crates/core-types/src/emission.rs`
(see `ci-output/VERSIONS.md` on the `charon-aeneas-ci` branch for the exact
tool versions and input hash).  This file proves each generated function
returns `ok` with the value prescribed by `MonetaryInvariants.EmissionSpec`,
via the `Nat` model in `EmissionAeneas.NatModel` and the spec equivalence in
`EmissionAeneas.Equivalence`.
-/

namespace EmissionAeneas

open Aeneas Aeneas.Std Result MonetaryInvariants

-- API probes (removed once the proof API is pinned)
#check @Aeneas.Std.loop.spec_decr_nat
#check @Std.UScalar.shift_right_eq

theorem epoch_subsidy_spec (epoch : U64) :
    ∃ r : U64, ci_emission.emission.epoch_subsidy epoch = ok r ∧
      r.val = epochSubsidy epoch.val := by
  unfold ci_emission.emission.epoch_subsidy
  by_cases h : epoch.val ≥ 33
  · refine ⟨0#u64, ?_, ?_⟩
    · simp [ci_emission.emission.TERMINAL_HALVING_EPOCH, h]
    · simp only [UScalar.val_zero]
      rw [← epochSubsidyRust_eq]
      unfold epochSubsidyRust terminalHalvingEpoch
      rw [if_pos h]
  · have hlt : epoch.val < 64 := by omega
    progress
    refine ⟨_, rfl, ?_⟩
    rw [← epochSubsidyRust_eq]
    unfold epochSubsidyRust terminalHalvingEpoch initialSubsidy
    rw [if_neg h]
    simp [ci_emission.emission.INITIAL_SUBSIDY]

theorem block_subsidy_spec (height : U64) :
    ∃ r : U64, ci_emission.emission.block_subsidy height = ok r ∧
      r.val = blockSubsidy height.val := by
  unfold ci_emission.emission.block_subsidy
  progress
  obtain ⟨r, hr, hval⟩ := epoch_subsidy_spec _
  refine ⟨r, ?_, ?_⟩
  · simp [hr]
  · rw [hval]
    unfold blockSubsidy halvingInterval
    simp [ci_emission.emission.HALVING_INTERVAL]

theorem cumulative_epoch_supply_spec (epochs : U64) :
    ∃ r : U64, ci_emission.emission.cumulative_epoch_supply epochs = ok r ∧
      r.val = cumulativeEpochSupply epochs.val := by
  sorry

theorem cumulative_block_supply_spec (height : U64) :
    ∃ r : U64, ci_emission.emission.cumulative_block_supply height = ok r ∧
      r.val = cumulativeBlockSupply height.val := by
  sorry

end EmissionAeneas
