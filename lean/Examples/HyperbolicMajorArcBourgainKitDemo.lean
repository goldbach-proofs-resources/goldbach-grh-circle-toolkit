/-
Copyright (c) 2026 han-gong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.HyperbolicMajorArcBourgainKit

/-!
# Demo: Hyperbolic Major-Arc Weighted Kernel, Bourgain Critical `L^6` Large Values, and Grid Sampling

End-to-end instantiations of `GoldbachCircleToolkit.HyperbolicMajorArcBourgain`:

* `ttStarCubeDemo`: applies `tt_star_bound` directly to `P(X) = X^3` on any subset `A ⊆ Icc 1 M`;
* `cubicWeylMinorArcDemo`: applies `cubic_weyl_minor_arc` to `P(X) = X^3` with `ε = 1/10`;
* `bourgainCubicKernelEpsDemo`: invokes `weighted_major_arc_kernel_cubic_eps` at `ε = 1/10`
  for `M^(-3)`-separated frequency sets;
* `continuousHighAmpBourgainZ5Demo`: invokes `continuous_high_amp_bourgain_z5_eps` on `P(X) = X^3`
  with `ε = 1/10`, obtaining the continuous high-amplitude `M^(1/10) * |A|^5` bound from a
  pointwise `1/3` hyperbolic major-arc envelope.
-/

open Finset
open GoldbachCircleToolkit.HyperbolicMajorArcBourgain

/-- End-to-end `TT*` large-values bound for the pure cubic polynomial `X^3`. -/
theorem ttStarCubeDemo (M : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 M)
    (R : Finset ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlarge : ∀ α ∈ R, lam ≤ ‖∑ n ∈ A, phaseExp (evalPhase (Polynomial.X ^ 3)) α n‖) :
    (R.card : ℝ) ^ 2 * lam ^ 2 ≤
      (A.card : ℝ) * ∑ α ∈ R, ∑ β ∈ R,
        ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase (Polynomial.X ^ 3)) (α - β) n‖ :=
  tt_star_bound (Polynomial.X ^ 3) M A hA R lam hlam hlarge

/-- End-to-end complete-interval cubic Weyl minor-arc bound for `X^3` at `ε = 1/10`. -/
theorem cubicWeylMinorArcDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ θ : ℝ,
      ¬inHypArc M (M : ℝ) θ →
      ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase (Polynomial.X ^ 3)) θ n‖ ≤
        C * (M : ℝ) ^ ((3 / 4 : ℝ) + (1 / 10 : ℝ)) :=
  cubic_weyl_minor_arc (Polynomial.X ^ 3) (Polynomial.natDegree_X_pow 3) (1 / 10) (by norm_num)

/-- End-to-end Bourgain critical `γ = 1/3` hyperbolic major-arc kernel bound at `ε = 1/10`. -/
theorem bourgainCubicKernelEpsDemo :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ Qmax : ℝ, 1 ≤ Qmax → Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ) →
      ∀ R : Finset ℝ,
        (∀ α ∈ R, 0 ≤ α ∧ α < 1) →
        (∀ α ∈ R, ∀ β ∈ R, α ≠ β → (1 : ℝ) / (M : ℝ) ^ 3 ≤ |α - β|) →
        ∑ α ∈ R, ∑ β ∈ R, hypArcWeight M Qmax (1 / 3) (α - β) ≤
          C * (M : ℝ) ^ (1 / 10 : ℝ) * (R.card : ℝ) ^ (5 / 3 : ℝ) +
            384 * Qmax ^ (-(1 / 3 : ℝ)) * (R.card : ℝ) ^ 2 :=
  weighted_major_arc_kernel_cubic_eps (1 / 10) (by norm_num)

/-- End-to-end continuous high-amplitude `Z^5` closure on `X^3` at `ε = 1/10`. -/
theorem continuousHighAmpBourgainZ5Demo :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ∀ Qmax : ℝ, 1 ≤ Qmax → Qmax ≤ (M : ℝ) ^ (3 / 2 : ℝ) →
      (∀ θ : ℝ, ‖∑ n ∈ Icc 1 M, phaseExp (evalPhase (Polynomial.X ^ 3)) θ n‖ ≤
        (1 * (M : ℝ) ^ ((1 / 10 : ℝ) / 6)) * (M : ℝ) *
          (hypArcWeight M Qmax (1 / 3) θ + Qmax ^ (-(1 / 3 : ℝ)))) →
      let lam_thr : ℝ := Real.sqrt (770 * (1 * (M : ℝ) ^ ((1 / 10 : ℝ) / 6)) *
        (A.card : ℝ) * (M : ℝ) * Qmax ^ (-(1 / 3 : ℝ)))
      (∫ t in (0 : ℝ)..1,
        if lam_thr < ‖∑ n ∈ A, phaseExp (evalPhase (Polynomial.X ^ 3)) t n‖
        then ‖∑ n ∈ A, phaseExp (evalPhase (Polynomial.X ^ 3)) t n‖ ^ 8 else 0) ≤
        C * (M : ℝ) ^ (1 / 10 : ℝ) * (A.card : ℝ) ^ 5 :=
  continuous_high_amp_bourgain_z5_eps (Polynomial.X ^ 3) (1 / 10) (by norm_num) 1 zero_lt_one
