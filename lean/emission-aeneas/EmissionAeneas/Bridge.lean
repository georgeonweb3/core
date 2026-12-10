import EmissionAeneas.Generated
import EmissionAeneas.NatModel
import EmissionAeneas.Equivalence

/-!
# Bridge: Aeneas-generated `U64`/`Result` code = spec

The functions in `EmissionAeneas.Generated` are the verbatim output of the
Charon + Aeneas pipeline run on `crates/core-types/src/emission.rs`
(see `ci-output/VERSIONS.md` on the `charon-aeneas-ci` branch for the exact
tool versions and input hash).  This file proves each generated function
succeeds (`ok`) with the value prescribed by
`MonetaryInvariants.EmissionSpec`, via the `Nat` model in
`EmissionAeneas.NatModel` and the spec equivalence in
`EmissionAeneas.Equivalence`.
-/

namespace EmissionAeneas

open Aeneas Aeneas.Std Result MonetaryInvariants

theorem halving_val : ci_emission.emission.HALVING_INTERVAL.val = 210000 := by
  unfold ci_emission.emission.HALVING_INTERVAL; rfl

theorem initial_val : ci_emission.emission.INITIAL_SUBSIDY.val = 5000000000 := by
  unfold ci_emission.emission.INITIAL_SUBSIDY; rfl

theorem terminal_val :
    ci_emission.emission.TERMINAL_HALVING_EPOCH.val = 33 := by
  unfold ci_emission.emission.TERMINAL_HALVING_EPOCH; rfl

theorem one_val : (1#u64).val = 1 := by rfl

/-- The generated `epoch_subsidy` computes the spec's `epochSubsidy`. -/
@[step]
theorem epoch_subsidy_spec (epoch : U64) :
    ci_emission.emission.epoch_subsidy epoch ⦃ r =>
      r.val = epochSubsidy epoch.val ⦄ := by
  unfold ci_emission.emission.epoch_subsidy
  by_cases h : epoch.val ≥ 33
  · have hge : epoch ≥ ci_emission.emission.TERMINAL_HALVING_EPOCH := by
      simp only [ci_emission.emission.TERMINAL_HALVING_EPOCH]
      scalar_tac
    simp only [hge, ↓reduceIte]
    rw [spec_ok]
    refine ⟨0#u64, rfl, ?_⟩
    show (0#u64).val = epochSubsidy epoch.val
    rw [← epochSubsidyRust_eq]
    unfold epochSubsidyRust terminalHalvingEpoch
    rw [if_pos h]
    rfl
  · have hlt : epoch.val < 64 := by omega
    have hlt' : ¬ epoch ≥ ci_emission.emission.TERMINAL_HALVING_EPOCH := by
      simp only [ci_emission.emission.TERMINAL_HALVING_EPOCH]
      scalar_tac
    simp only [hlt', ↓reduceIte]
    step
    rename_i r hr
    rw [hr.1, initial_val, ← epochSubsidyRust_eq]
    unfold epochSubsidyRust terminalHalvingEpoch initialSubsidy
    rw [if_neg h]
    exact Nat.shiftRight_eq_div_pow _ _

/-- The generated `block_subsidy` computes the spec's `blockSubsidy`. -/
@[step]
theorem block_subsidy_spec (height : U64) :
    ci_emission.emission.block_subsidy height ⦃ r =>
      r.val = blockSubsidy height.val ⦄ := by
  unfold ci_emission.emission.block_subsidy
  step
  rename_i i hi r hr
  rw [hr, hi.1, halving_val]
  exact rfl

/-- Loop invariant proof for the generated `cumulative_epoch_supply_loop`. -/
theorem cumulative_epoch_supply_loop_spec (capped total e : U64)
    (hcap : capped.val ≤ 33) (he : e.val ≤ capped.val)
    (htotal : total.val = cumulativeEpochSupply e.val) :
    ci_emission.emission.cumulative_epoch_supply_loop capped total e ⦃ r =>
      r.val = cumulativeEpochSupply capped.val ⦄ := by
  unfold ci_emission.emission.cumulative_epoch_supply_loop
  apply loop.spec_decr_nat
    (measure := fun s : U64 × U64 => capped.val - s.2.val)
    (inv := fun s : U64 × U64 =>
      s.2.val ≤ capped.val ∧ s.1.val = cumulativeEpochSupply s.2.val)
    (post := fun r : U64 => r.val = cumulativeEpochSupply capped.val)
  · rintro ⟨total', e'⟩ ⟨he', htotal'⟩
    unfold ci_emission.emission.cumulative_epoch_supply_loop.body
    by_cases h : e'.val < capped.val
    · have hlt : e' < capped := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hsub_le : epochSubsidy e'.val ≤ initialSubsidy :=
        epochSubsidy_le_initial _
      have hterm_lt : halvingInterval * epochSubsidy e'.val < 2 ^ 64 := by
        have h1 : halvingInterval * epochSubsidy e'.val
            ≤ halvingInterval * initialSubsidy :=
          Nat.mul_le_mul (Nat.le_refl _) hsub_le
        have h2 : halvingInterval * initialSubsidy < 2 ^ 64 := by
          unfold halvingInterval initialSubsidy; decide
        omega
      have htotal_lt : total'.val + halvingInterval * epochSubsidy e'.val
          < 2 ^ 64 := by
        have h1 : cumulativeEpochSupply (e'.val + 1)
            ≤ 33 * (halvingInterval * initialSubsidy) :=
          cumulativeEpochSupply_le_33 _
        have h2 : cumulativeEpochSupply (e'.val + 1)
            = cumulativeEpochSupply e'.val
              + halvingInterval * epochSubsidy e'.val := rfl
        have h3 : 33 * (halvingInterval * initialSubsidy) < 2 ^ 64 := by
          have := bound34; omega
        omega
      step
      rename_i i hi i1 hi1 total1 htotal1 e1 he1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [he1.1, one_val]; omega
      · rw [htotal1.1, hi1.1, hi, htotal', halving_val, he1.1, one_val]
        show cumulativeEpochSupply e'.val
            + halvingInterval * epochSubsidy e'.val
          = cumulativeEpochSupply (e'.val + 1)
        rfl
      · rw [he1.1, one_val]; omega
    · have hge : ¬ e' < capped := by scalar_tac
      simp only [hge, ↓reduceIte]
      rw [spec_ok]
      refine ⟨ControlFlow.done total', rfl, ?_⟩
      show total'.val = cumulativeEpochSupply capped.val
      rw [htotal']
      congr 1
      omega
  · exact ⟨he, htotal⟩

/-- The generated `cumulative_epoch_supply` computes the spec's
`cumulativeEpochSupply`. -/
@[step]
theorem cumulative_epoch_supply_spec (epochs : U64) :
    ci_emission.emission.cumulative_epoch_supply epochs ⦃ r =>
      r.val = cumulativeEpochSupply epochs.val ⦄ := by
  unfold ci_emission.emission.cumulative_epoch_supply
  step
  rename_i capped hcapped
  have hcap : capped.val ≤ 33 := by
    rw [hcapped]
    simp only [ci_emission.emission.TERMINAL_HALVING_EPOCH]
    omega
  have hloop := cumulative_epoch_supply_loop_spec capped 0#u64 0#u64 hcap
    (by simp) (by rfl)
  rw [spec_ok] at hloop ⊢
  obtain ⟨r, hr, hval⟩ := hloop
  refine ⟨r, hr, ?_⟩
  rw [hval, hcapped]
  simp only [ci_emission.emission.TERMINAL_HALVING_EPOCH]
  exact cumulativeEpochSupply_min33 _

/-- The generated `cumulative_block_supply` computes the spec's
`cumulativeBlockSupply`. -/
@[step]
theorem cumulative_block_supply_spec (height : U64) :
    ci_emission.emission.cumulative_block_supply height ⦃ r =>
      r.val = cumulativeBlockSupply height.val ⦄ := by
  unfold ci_emission.emission.cumulative_block_supply
  have hlt : cumulativeBlockSupply height.val < 2 ^ 64 :=
    cumulativeBlockSupply_lt_u64 _
  step
  rename_i full hfull rem hrem i hi i1 hi1 i2 hi2 r hr
  rw [hr.1, hi2.1, hi1, hi, hrem.1, hfull.1, halving_val]
  exact (cumulativeBlockSupply_eq_formula _).symm

end EmissionAeneas
