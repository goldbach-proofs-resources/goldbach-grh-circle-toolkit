import GoldbachCircleToolkit.FiniteMatrixSignsKit

/-!
# Signing a family of bounded complex tests

When every entry has norm at most one, the square root of the number
of columns is a common bound on all Euclidean row norms.
-/

namespace GoldbachCircleToolkit.FiniteMatrixSigns

open Finset

/-- Choose the signs once for every test in a finite family. -/
theorem boundedEntriesDemo {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (hJ : J.Nonempty) (f : ι → κ → ℂ) (hf : ∀ i ∈ I, ∀ j ∈ J, ‖f i j‖ ≤ 1) :
    ∃ v : κ → ℝ, IsSignVector v ∧ ∀ i ∈ I, ‖∑ j ∈ J, (v j : ℂ) * f i j‖ ≤
      2 * Real.sqrt J.card * (Real.log (4 * I.card) + 1) := by
  apply exists_signs_complex I J f (fun _ => Real.sqrt J.card)
  · exact fun _ _ => Real.sqrt_pos.2 (Nat.cast_pos.2 (card_pos.2 hJ))
  · intro i hi
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _j ∈ J, (1 : ℝ) ^ 2 :=
        sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hf i hi j hj) _
      _ = _ := by simp

/-- The same family with the optimally scaled bound `2 √#J √(2 log (4 m))`. -/
theorem boundedEntriesSqrtDemo {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (hJ : J.Nonempty) (f : ι → κ → ℂ) (hf : ∀ i ∈ I, ∀ j ∈ J, ‖f i j‖ ≤ 1) :
    ∃ v : κ → ℝ, IsSignVector v ∧ ∀ i ∈ I, ‖∑ j ∈ J, (v j : ℂ) * f i j‖ ≤
      2 * Real.sqrt J.card * Real.sqrt (2 * Real.log (4 * I.card)) := by
  apply exists_signs_complex_sqrt I J f (fun _ => Real.sqrt J.card)
  · exact fun _ _ => Real.sqrt_pos.2 (Nat.cast_pos.2 (card_pos.2 hJ))
  · intro i hi
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ ≤ ∑ _j ∈ J, (1 : ℝ) ^ 2 :=
        sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hf i hi j hj) _
      _ = _ := by simp

end GoldbachCircleToolkit.FiniteMatrixSigns
