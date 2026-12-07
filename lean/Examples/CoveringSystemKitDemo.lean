import GoldbachCircleToolkit.CoveringSystemKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CoveringSystem

/-- Range sums over `range (3 * 4)` split into a double sum over residues modulo `3`. -/
theorem coveringSystemRangeDemo :
    ∑ n ∈ Finset.range (3 * 4), (n : ℕ)
      = ∑ r ∈ Finset.range 3, ∑ t ∈ Finset.range 4, (r + t * 3 : ℕ) :=
  sum_range_mul_bij (hQ' := by norm_num) _

/-- The residue class `1 mod 3` occurs four times in the full period `3 * 4`. -/
theorem coveringSystemCardDemo :
    ((Finset.range (3 * 4)).filter (fun n : ℕ => (3 : ℤ) ∣ ((n : ℤ) - 1))).card = 4 :=
  card_class (by norm_num : 0 < 3) 1

/-- The two classes `0 mod 2` and `1 mod 2` cover the integers with total density one. -/
theorem coveringSystemDensityDemo : (1 : ℝ) ≤ ∑ _i : Fin 2, (1 : ℝ) / (2 : ℝ) := by
  have h := density_ge_one (a := fun i : Fin 2 => (i.val : ℤ)) (m := fun _ : Fin 2 => 2)
    (fun i => by norm_num) (fun n => ?_)
  · exact h
  · have h2 : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
    rcases h2 with h2 | h2
    · refine ⟨⟨0, by norm_num⟩, ?_⟩
      show (2 : ℤ) ∣ (n - 0)
      omega
    · refine ⟨⟨1, by norm_num⟩, ?_⟩
      show (2 : ℤ) ∣ (n - 1)
      omega

end GoldbachCircleToolkitExamples
