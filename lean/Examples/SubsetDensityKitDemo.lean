import GoldbachCircleToolkit.SubsetDensityKit
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Testing sums of vectors on one large subset
-/

open Finset GoldbachCircleToolkit.SubsetDensity

namespace GoldbachCircleToolkit.SubsetDensityDemo

variable {α E : Type*} [DecidableEq α] [NormedAddCommGroup E]

theorem vectorData (B : Finset α) (v : α → E) :
    Data B (fun X => ‖∑ i ∈ X,v i‖) (fun X => (X.card : ℝ)) := by
  refine ⟨fun _ _ => norm_nonneg _,fun _ _ => Nat.cast_nonneg _,?_,?_,?_⟩
  · intro X _ eq
    simp [card_eq_zero.mp (Nat.cast_eq_zero.mp eq)]
  · intro W _ X inc
    simpa only [sum_sdiff inc] using norm_add_le (∑ i ∈ W \ X,v i) (∑ i ∈ X,v i)
  intro W _ X inc
  exact le_of_eq (by exact_mod_cast card_sdiff_add_card_eq_card inc)

/-- Pick W before knowing X. A bound on the squared norm per element
on any half of W controls that ratio everywhere, with factor eight. -/
theorem halfDemo (B : Finset α) (ne : B.Nonempty) (v : α → E) :
    ∃ W ⊆ B,W.Nonempty ∧
      ∀ X ⊆ W,W.card ≤ 2 * X.card → ∀ G : ℝ,‖∑ i ∈ X,v i‖^2 ≤ G * X.card →
      ∀ A ⊆ B,‖∑ i ∈ A,v i‖^2 ≤ 8 * G * A.card := by
  have h := vectorData B v
  have bp : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  obtain ⟨W,C,p⟩ := h.select bp ((↑(2:ℕ):ℝ)⁻¹)
  have wp : 0 < W.card := Nat.cast_pos.mp p.pos
  refine ⟨W,p.sub,card_pos.mp wp,?_⟩
  intro X inc size G test A sub
  have xp : (0:ℝ) < X.card := Nat.cast_pos.mpr (by omega)
  have limit : (W.card:ℝ) ≤ 2 * X.card := by exact_mod_cast size
  have b := density_test p h (show 0 < 2 by decide) inc xp limit test
  have g : C^2 ≤ 8 * G := by norm_num at b; exact b
  exact ((density_eq p h (by decide)).2 _ sub).trans
    (mul_le_mul_of_nonneg_right g (Nat.cast_nonneg _))

end GoldbachCircleToolkit.SubsetDensityDemo
