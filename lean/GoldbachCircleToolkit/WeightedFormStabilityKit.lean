/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.TwistedFiberShiftsKit

/-!
# Perturbing both arguments of a weighted complex form

Cauchy's inequality for a bounded physical multiplier, and its stability
when both entries of the corresponding sesquilinear form are approximated.
-/
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace GoldbachCircleToolkit.WeightedFormStability

variable {ι : Type*} [Fintype ι]
  {W f g F G : ι → ℂ} {P V a b d e : ℝ}

/-- A bounded weight acts on two functions measured on the same scale. -/
lemma l2_form (hV : 0 ≤ V) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ i, ‖W i‖ ≤ P)
    (hf : ∑ i, ‖f i‖^2 ≤ V*a^2) (hg : ∑ i, ‖g i‖^2 ≤ V*b^2) :
    ‖∑ i, W i * f i * conj (g i)‖ ≤ V*P*(a*b) := by
  have hs : (∑ i, ‖f i‖ * ‖g i‖) ≤ V*(a*b) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖g i‖)).trans ?_
    exact (mul_le_mul hf hg (by positivity) (by positivity)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, P * (‖f i‖*‖g i‖) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_mul,RCLike.norm_conj,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw _) (by positivity)
    _ ≤ _ := by rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left hs hP).trans_eq (by ring)

/-- Only the original functions and the errors need square-sum bounds. -/
theorem l2_difference (hV : 0 ≤ V) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : ∀ i, ‖W i‖ ≤ P)
    (hf : ∑ i, ‖f i‖^2 ≤ V*a^2) (hg : ∑ i, ‖g i‖^2 ≤ V*b^2)
    (hf' : ∑ i, ‖f i-F i‖^2 ≤ V*d^2) (hg' : ∑ i, ‖g i-G i‖^2 ≤ V*e^2) :
    ‖(∑ i, W i * f i * conj (g i)) - (∑ i, W i * F i * conj (G i))‖ ≤
      V*P*(a*e+d*b+d*e) := by
  -- Expand approximant minus original so that both linear terms use the original functions.
  have hf₀ : ∑ i, ‖(F - f) i‖^2 ≤ V*d^2 := by
    simpa only [Pi.sub_apply, norm_sub_rev (F _) (f _)] using hf'
  have hg₀ : ∑ i, ‖(G - g) i‖^2 ≤ V*e^2 := by
    simpa only [Pi.sub_apply, norm_sub_rev (G _) (g _)] using hg'
  rw [norm_sub_rev, TwistedFiberShiftsKit.BilinearGridError.sum_sub_eq univ
    (fun i => W i * F i) G (fun i => W i * f i) g, add_comm (a*e) (d*b), mul_add, mul_add]
  simp only [← mul_sub]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (l2_form hV hP hd hb hw hf₀ hg)
      (l2_form hV hP ha he hw hf hg₀))) (l2_form hV hP hd he hw hf₀ hg₀))

/-- With an estimate on the second approximant one can avoid the product
of the two error bounds. -/
theorem l2_difference_cross (hV : 0 ≤ V) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : ∀ i, ‖W i‖ ≤ P)
    (hf : ∑ i, ‖f i‖^2 ≤ V*a^2) (hG : ∑ i, ‖G i‖^2 ≤ V*b^2)
    (hf' : ∑ i, ‖f i-F i‖^2 ≤ V*d^2) (hg' : ∑ i, ‖g i-G i‖^2 ≤ V*e^2) :
    ‖(∑ i, W i * f i * conj (g i)) - (∑ i, W i * F i * conj (G i))‖ ≤
      V*P*(a*e+d*b) := by
  have hf₀ : ∑ i, ‖(f-F) i‖^2 ≤ V*d^2 := hf'
  have hg₀ : ∑ i, ‖(g-G) i‖^2 ≤ V*e^2 := hg'
  have eqn : (∑ i, W i * f i * conj (g i)) - (∑ i, W i * F i * conj (G i)) =
      (∑ i, W i * f i * conj ((g-G) i)) + (∑ i, W i * (f-F) i * conj (G i)) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, map_sub]
    ring
  rw [eqn, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (l2_form hV hP ha he hw hf hg₀)
    (l2_form hV hP hd hb hw hf₀ hG))

end GoldbachCircleToolkit.WeightedFormStability
end
