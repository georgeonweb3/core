import Mersenne31.Mersenne31Spec
import Mersenne31.Mersenne31Proofs

namespace Mersenne31

/-- 3-fold Mersenne31 reduction, mirroring `crates/core-types/src/mersenne31.rs::fast_reduce`:
three `(x & P) + (x >> 31)` folds, then one conditional subtraction of `P`.
Each fold is exactly `reduceStep` (see `reduceStep_eq_mod_add_div`). -/
def fastReduce3 (x : Nat) : Nat :=
  let s1 := reduceStep x
  let s2 := reduceStep s1
  let s3 := reduceStep s2
  if P ≤ s3 then s3 - P else s3

private theorem reduceStep_bound_64 {x : Nat} (hx : x < 2 ^ 64) :
    reduceStep (reduceStep (reduceStep x)) ≤ P + 1 := by
  have h31 : 2 ^ 31 = P + 1 := by decide
  simp only [reduceStep_eq_mod_add_div]
  omega

/-- The Rust 3-fold `fast_reduce` is exact for every 64-bit input:
`fastReduce3 x = x % (2^31 - 1)` for all `x < 2^64`. -/
theorem fastReduce3_eq_mod (x : Nat) (hx : x < 2 ^ 64) :
    fastReduce3 x = x % (2 ^ 31 - 1) := by
  have hP : P = 2 ^ 31 - 1 := by decide
  have hMod : (reduceStep (reduceStep (reduceStep x))) % P = x % P := by
    rw [reduceStep_mod, reduceStep_mod, reduceStep_mod]
  have hBound : reduceStep (reduceStep (reduceStep x)) ≤ P + 1 :=
    reduceStep_bound_64 hx
  unfold fastReduce3
  dsimp only
  by_cases hGe : P ≤ reduceStep (reduceStep (reduceStep x))
  · rw [if_pos hGe, ← hP, ← hMod]
    have hSubLt : reduceStep (reduceStep (reduceStep x)) - P < P := by
      have hPpos : 0 < P := by decide
      omega
    have hEq : reduceStep (reduceStep (reduceStep x))
        = (reduceStep (reduceStep (reduceStep x)) - P) + P := by omega
    conv => rhs; rw [hEq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hSubLt]
  · rw [if_neg hGe, ← hP, ← hMod]
    have hLt : reduceStep (reduceStep (reduceStep x)) < P := by omega
    rw [Nat.mod_eq_of_lt hLt]

/-- On the 2-fold domain `x < 2^62`, the 3-fold reduction agrees with the
existing `fastReduce` (both equal `x % P`), so existing vectors still match. -/
theorem fastReduce3_eq_fastReduce (x : Nat) (hx : x < 2 ^ 62) :
    fastReduce3 x = fastReduce x := by
  have hP : P = 2 ^ 31 - 1 := by decide
  rw [fastReduce3_eq_mod x (by omega), fastReduce_eq_mod x hx, hP]

end Mersenne31
