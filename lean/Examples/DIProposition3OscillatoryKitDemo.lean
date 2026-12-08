import GoldbachCircleToolkit.DIProposition3OscillatoryKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit
open GoldbachCircleToolkit.DIProposition3Oscillatory

/-- The `u ≠ A` lattice step of printed p. 257: for `A = (α₁ − α₂)/c` and an
integer `u ≠ A`, one has `|A − u| ≥ 1/c`. -/
theorem lattice_step_demo {α₁ α₂ u : ℤ} {c : ℕ} (hc : 0 < c)
    (hne : diFrequencyA α₁ α₂ c ≠ (u : ℝ)) :
    1 / (c : ℝ) ≤ |diFrequencyA α₁ α₂ c - (u : ℝ)| :=
  abs_sub_ge_inv_of_lattice hc hne

/-- The printed bound `|B|/2√t ≦ (√2 − 1)θ/c` on `t ≥ N`, printed p. 257. -/
theorem b_derivative_paper_demo {B N c θ : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hθ : 0 < θ)
    (hB : |B| ≤ 2 * θ * (Real.sqrt 2 - 1) * Real.sqrt N / c)
    {t : ℝ} (ht : N ≤ t) :
    |B| / (2 * Real.sqrt t) ≤ (Real.sqrt 2 - 1) * θ / c :=
  diB_derivative_le_paper hN hc hθ hB ht

/-- The `ε` budget: taking the square root of the printed squared estimate
`|B_a|² ≪ θ^{-1} c N^{1+ε} ‖b_N‖₂⁴` gives the shape of (1.27). -/
theorem epsilon_budget_demo {B C θ c N E ε : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (hc : 0 < c) (hN : 0 < N) (hE : 0 ≤ E)
    (h : B ^ 2 ≤ C * θ ^ (-(1 : ℝ)) * c * N ^ ((1 : ℝ) + 2 * ε) * E ^ 2) :
    B ≤ Real.sqrt C * θ ^ (-(1 / 2 : ℝ)) * Real.sqrt c * N ^ ((1 / 2 : ℝ) + ε) * E :=
  diEpsilonBudget hC hθ hc hN hE h

/-- The full unit-group Ramanujan bound is discharged from the upstream von
Sterneck bound.  This is **not** the printed p. 257 zero-frequency line, which
stays open; see the module docstring. -/
theorem unit_group_ramanujan_demo : diUnitGroupRamanujanGcdObligation :=
  diUnitGroupRamanujanGcdObligation_holds

/-- The row-sum Cauchy--Schwarz step of printed p. 256: for a fixed `m₁`, the sum
over `m₂ ≠ m₁` weighted by `w(|m₁ − m₂|)` is at most twice the bound of
`diFixedRowSum_le`.  The split at `m₁` is necessary because `|m₁ − m₂|` is not
injective on `s.erase m₁`. -/
theorem two_sided_row_sum_demo (s : Finset ℕ) (b : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ r, 0 ≤ w r) (m₁ : ℕ) {D : ℕ}
    (hD : ∀ m₂ ∈ s.erase m₁, (m₁ - m₂) + (m₂ - m₁) ≤ D) :
    ∑ m₂ ∈ s.erase m₁, ‖b m₂‖ * w ((m₁ - m₂) + (m₂ - m₁)) ≤
      2 * Real.sqrt (∑ m₂ ∈ s, ‖b m₂‖ ^ 2) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 D, w r ^ 2) :=
  diTwoSidedRowSum_le s b w hw m₁ hD

end GoldbachCircleToolkitExamples
