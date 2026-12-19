import GoldbachCircleToolkit.ArcMajorFloorKit

/-!
# Worked examples for `GoldbachCircleToolkit.ArcMajorFloorKit`

Small instances of the kernel mass floor, the local value of the Ramanujan coefficient at a
prime, the vanishing at a squared prime power, and the arithmetic floor for the even target `4`
with the denominator cutoff `3`.
-/

namespace GoldbachCircleToolkit.ArcMajorFloorDemo

open Finset
open ArcMajorFloor

/-- The kernel mass floor at `n = 6` with the minimal half-width `1 / 36`: `1 / 4 ≤ kernelMass 6`. -/
theorem arcMajorFloorKitDemo : (1 / 4 : ℝ) ≤ kernelMass 6 (1 / 36) := by
  have h := kernelMass_floor (n := 6) (by decide) (b := 1 / 36) (by norm_num)
  norm_num at h ⊢
  linarith

/-- At a prime the coefficient is the local Euler factor: `coefficient 3 4 = -1 / 4`. -/
theorem coefficientPrimeDemo : coefficient 3 4 = (-(1 / 4 : ℝ) : ℂ) := by
  rw [coefficient_prime (by decide)]
  norm_num [localCoefficient]

/-- The coefficient vanishes at a squared prime power: `coefficient 4 4 = 0`. -/
theorem coefficientHigherPowerDemo : coefficient 4 4 = 0 :=
  coefficient_higher_power (p := 2) (k := 0) (n := 4) (by decide)

/-- The arithmetic floor for the even target `4`, the denominator cutoff `3` and the weight
that is `1` up to `3`: `1 / 3 ≤ Re (coefficient 1 4) + Re (coefficient 2 4) + Re (coefficient 3 4)`. -/
theorem arithmeticFloorDemo : (1 / 3 : ℝ) ≤ ∑ q ∈ Icc 1 3, (coefficient q 4).re := by
  have h := arithmetic_floor (Q := 3) (n := 4) (by decide) (fun q => if q ≤ 3 then 1 else 0)
    (fun k => by split_ifs <;> norm_num)
    (fun i j _ hij => by
      by_cases hi : i ≤ 3
      · by_cases hj : j ≤ 3 <;> simp [hi, hj]
      · by_cases hj : j ≤ 3
        · have : i ≤ 3 := hij.trans hj
          exact absurd this hi
        · simp [hi, hj])
    (fun q hq => ite_eq_right (by omega))
  have hW : ∀ q ∈ Icc 1 3, (if q ≤ 3 then (1 : ℝ) else 0) = 1 := fun q hq => ite_eq_left (mem_Icc.mp hq).2
  simp only [ite_eq_left (by decide : (1 : ℕ) ≤ 3)] at h
  rw [sum_congr rfl (fun q hq => by rw [hW q hq, mul_one])] at h
  exact h

end GoldbachCircleToolkit.ArcMajorFloorDemo
