/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.BilinearDNNDualKit

open GoldbachCircleToolkit.BilinearDNNDual

namespace GoldbachCircleToolkitExamples

/-- Bilinear DNN spectral dual bound on nonnegative vectors. -/
theorem bilinearDNNDualDemo_dualBound {n : ℕ} (Q S : Fin n → Fin n → ℝ) (lam nu : ℝ)
    (hPSD : ∀ v : Fin n → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        v i * (lam * (if i = j then 1 else 0) + nu - Q i j - S i j) * v j)
    (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (a : Fin n → ℝ) (ha : ∀ i : Fin n, 0 ≤ a i) :
    ∑ i : Fin n, ∑ j : Fin n, a i * Q i j * a j ≤
      lam * (∑ i : Fin n, (a i) ^ 2) + nu * (∑ i : Fin n, a i) ^ 2 :=
  dnn_dual_quadratic_le Q S lam nu hPSD hS a ha

/-- Diagonal-preserving Gershgorin upper bound for symmetric matrices. -/
theorem bilinearDNNDualDemo_diagDominant {n : ℕ} (hne : (Finset.univ : Finset (Fin n)).Nonempty)
    (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j : Fin n, Q i j = Q j i) (v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, v i * Q i j * v j ≤
      (Finset.univ.sup' hne (fun i => Q i i + ∑ j ∈ Finset.univ.erase i, |Q i j|)) *
        ∑ i : Fin n, (v i) ^ 2 :=
  gershgorin_diag_dominant_le hne Q hQ v

/-- Four-dimensional box near-collision count when all `p₁ > 2 * C`. -/
theorem bilinearDNNDualDemo_boxNearCollision (K₁ P₁ K₂ P₂ : Finset ℕ) (C : ℕ)
    (hP₁ : ∀ p₁ ∈ P₁, 2 * C < p₁) :
    (((K₁ ×ˢ P₁) ×ˢ (K₂ ×ˢ P₂)).filter (fun q =>
      |(q.1.1 : ℤ) * (q.2.2 : ℤ) - (q.2.1 : ℤ) * (q.1.2 : ℤ)| ≤ (C : ℤ))).card ≤
        K₁.card * P₁.card * P₂.card := by
  have hpos : ∀ p₁ ∈ P₁, 0 < p₁ := fun p₁ hp₁ => lt_of_le_of_lt (Nat.zero_le _) (hP₁ p₁ hp₁)
  have hbox := mainLobe_near_collision_box_card_le K₁ P₁ K₂ P₂ C hpos
  have hsum : ∑ p₁ ∈ P₁, (2 * C / p₁ + 1) = P₁.card := by
    calc ∑ p₁ ∈ P₁, (2 * C / p₁ + 1)
        = ∑ _p₁ ∈ P₁, 1 := by
          refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
          rw [Nat.div_eq_of_lt (hP₁ p₁ hp₁)]
      _ = P₁.card := by simp
  calc (((K₁ ×ˢ P₁) ×ˢ (K₂ ×ˢ P₂)).filter (fun q =>
          |(q.1.1 : ℤ) * (q.2.2 : ℤ) - (q.2.1 : ℤ) * (q.1.2 : ℤ)| ≤ (C : ℤ))).card
      ≤ K₁.card * P₂.card * ∑ p₁ ∈ P₁, (2 * C / p₁ + 1) := hbox
    _ = K₁.card * P₂.card * P₁.card := by rw [hsum]
    _ = K₁.card * P₁.card * P₂.card := by ring

end GoldbachCircleToolkitExamples
