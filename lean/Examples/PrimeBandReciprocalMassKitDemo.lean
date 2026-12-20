import GoldbachCircleToolkit.PrimeBandReciprocalMassKit

open Finset
open scoped Classical
open GoldbachCircleToolkit.PrimeBandReciprocalMass

namespace GoldbachCircleToolkit.Examples.PrimeBandReciprocalMass

/-- A residue selector and deletion of all prime divisors of N both remain
inside the finite set; neither costs an additional factor. -/
theorem selected_quadratic_interval (N : ℕ) (t : ℝ) (ht : 1 < t) :
    (∑ p ∈ (puncturedBand N t (t ^ 2)).filter (fun p => p % 6 = 1),
      (1 : ℝ) / (p : ℝ)) ≤ 4 := by
  have hS (p : ℕ)
      (hp : p ∈ (puncturedBand N t (t ^ 2)).filter (fun p => p % 6 = 1)) :
      p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) ≤ t ^ (2 : ℝ) := by
    have hm := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨(Nat.mem_primesLE.mp hm.1).2, hm.2.1,
      by simpa only [Real.rpow_two] using
        (Nat.le_floor_iff (sq_nonneg t)).mp (Nat.mem_primesLE.mp hm.1).1⟩
  convert prime_set_power_interval_le _ t 2 ht (by norm_num) hS using 1
  norm_num

/-- Different prime-factor exclusions and different endpoints in every
band still give a constant product normalizer. -/
theorem independently_punctured_product (K : ℕ) (N : Fin K → ℕ) :
    (∏ i : Fin K,
      ∑ p ∈ puncturedBand (N i) (2 + (i.val : ℝ)) ((2 + (i.val : ℝ)) ^ 2),
        (1 : ℝ) / (p : ℝ)) ≤ (4 : ℝ) ^ K := by
  simpa using finite_band_product_le (univ : Finset (Fin K)) N
    (fun i => 2 + (i.val : ℝ)) (by
      intro i hi
      have hp : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
      linarith)

end GoldbachCircleToolkit.Examples.PrimeBandReciprocalMass
