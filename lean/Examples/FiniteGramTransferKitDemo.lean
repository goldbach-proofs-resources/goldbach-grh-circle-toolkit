/- Copyright (c) 2026 YueNing0327. Released under Apache-2.0. -/
import GoldbachCircleToolkit.FiniteGramTransferKit

namespace GoldbachCircleToolkitExamples.FiniteGramTransfer

open Matrix GoldbachCircleToolkit.FiniteGramTransfer
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A single finite matrix computes the image energy and tests whether
a given coefficient vector loses energy under synthesis followed by A.
The sign condition is a test, not a claim that A is a contraction. -/
theorem energyTestDemo {I : Type*} [Fintype I] [DecidableEq I]
    {D : Type*} [AddCommGroup D] [Module ℝ D] (A : D →ₗ[ℝ] E) (e : I → D) :
    ∃ J : Matrix I I ℝ, J.IsSymm ∧ ∀ x : I → ℝ,
      ‖A (∑ i, x i • e i)‖ ^ 2 = (x - J *ᵥ x) ⬝ᵥ (x - J *ᵥ x) ∧
      (‖A (∑ i, x i • e i)‖ ^ 2 ≤ x ⬝ᵥ x ↔ 0 ≤ ((2 * J - J ^ 2) *ᵥ x) ⬝ᵥ x) := by
  obtain ⟨J, hJ, h⟩ := realize_linear_images A e
  refine ⟨J, hJ, fun x => ?_⟩
  obtain ⟨h₁, h₂⟩ := h x x
  rw [real_inner_self_eq_norm_sq] at h₁ h₂
  exact ⟨h₁.symm, by rw [h₂, sub_nonneg]⟩

/-- When a raw lag correlation vanishes on s, the transformed correlation
is still recoverable from two row actions. The array does not depend on
the lag, nor are the shifted coefficients required to vanish outside s. -/
theorem zeroLagSumDemo (s : Finset ℕ) (v : ℕ → E) :
    ∃ J : ℕ → ℕ → ℝ, ∀ (x y : ℕ → ℝ) (t : ℕ),
      ∑ i ∈ s, x i * y (i + t) = 0 →
      ⟪∑ i ∈ s, x i • v i, ∑ i ∈ s, y (i + t) • v i⟫_ℝ =
        ∑ i ∈ s, (rowAct s J (rowAct s J x) i - 2 * rowAct s J x i) * y (i + t) := by
  obtain ⟨J, _, h⟩ := realize_rows s v
  refine ⟨J, fun x y t hz => ?_⟩
  have hd := (h x (fun i => y (i + t))).2
  rw [hz, zero_sub] at hd
  rw [← neg_neg ⟪_, _⟫_ℝ, ← hd, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← neg_mul, neg_sub]

end GoldbachCircleToolkitExamples.FiniteGramTransfer
