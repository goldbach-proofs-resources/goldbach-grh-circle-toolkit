/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.JointWidthKit

namespace GoldbachCircleToolkit.JointWidth.Examples
open Metric Finset

/-- A common synthesis bound on annihilating functionals gives a price-sensitive joint error. -/
theorem joint_budgetDemo {I C E H : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : I → C) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (S : C → Submodule ℂ E) (x : C → E)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ f : C → E →L[ℂ] ℂ, (∀ i, ‖f i‖ ≤ 1) → (∀ i, ∀ y ∈ S i, f i y = 0) →
      ∃ v : C → H, (∀ t : C → ℝ, ‖∑ i, (t i : ℂ) • v i‖ ^ 2 ≤ B * ∑ i, t i ^ 2) ∧
        ∀ t : C → ℝ, ‖∑ i, (t i : ℂ) * f i (x i)‖ ≤ ‖∑ i, (t i : ℂ) • v i‖) :
    (∑ i, p i * infDist (x (π i)) (S (π i) : Set E)) ^ 2 ≤
         (∑ c, ClusterPrice.price π p c ^ 2) * B := by
  let d : C → ℝ := fun c => infDist (x c) (S c : Set E)
  have hsq : ∑ c, d c ^ 2 ≤ B := by
    apply JointDistance.joint_le S x hB
    intro f hf hz t _
    obtain ⟨v, hv, hdom⟩ := h f hf hz
    exact (pow_le_pow_left₀ (norm_nonneg _) (hdom t) 2).trans
      (hv t)
  exact (ClusterPrice.price_le π p (d ∘ π) d hp (fun _ => infDist_nonneg)
      (fun _ => le_rfl)).trans
    (mul_le_mul_of_nonneg_left hsq (sum_nonneg fun _ _ => sq_nonneg _))

/-- Clip an attempted fit. A price-weighted discrepancy then lower-bounds the original loss. -/
theorem obstructionDemo {I : Type*} [Fintype I] (p x y : I → ℝ) (τ B D : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : 0 < τ) (hx : ∑ i, x i ^ 2 ≤ B)
    (hd : D ≤ ∑ i, p i * |x i - ClassMassPerturbations.clip (p i / τ) (y i)|) :
    D - τ / 4 * B ≤ ∑ i, p i * |x i - y i| := by
  apply sub_le_iff_le_add.mpr
  exact (hd.trans (WeightedClip.weighted_error p x y τ hp ht)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (div_nonneg ht.le (by norm_num))))

end GoldbachCircleToolkit.JointWidth.Examples
