/-
Copyright (c) 2026 goldbach-desk contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 toolkit: Gamma has a positive lower bound on any compact
vertical strip that avoids its poles.

`stripSet a b R` is the closed rectangle `{z : a <= Re z <= b, |Im z| <= R}`;
`isCompact_stripSet` and `mem_stripSet_iff` set it up. `Gamma_norm_ge_on_compact`
then gives `∃ d > 0, ∀ z in the strip, d <= ‖Gamma z‖`, assuming the strip misses
every nonpositive integer (the poles of Gamma). `Gamma_normSq_ge_on_compact` is
the same statement for `Complex.normSq`, and `Gamma_norm_ge_on_pos_strip` is the
right-half-plane specialisation, where the pole condition holds automatically
because every pole has real part `<= 0`.

Motivation: the companion module `GammaStripDecayKit` gives the matching UPPER
bound along a vertical strip. Contour-shifting needs both: the upper bound
controls the far part, the lower bound keeps the integrand from vanishing where
the residue is taken. Mathlib has continuity and the reflection formula but no
statement of either shape.

Depends ONLY on Mathlib (zero external assumptions).
Static-guard clean.
-/

import Mathlib

open Set

namespace GoldbachCircleToolkit

/-- 竖条 `a ≤ re z ≤ b` 与水平带 `-R ≤ im z ≤ R` 的交。 -/
def stripSet (a b R : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc (-R) R}

/-- 该区域是紧集：它是紧集 `Icc a b ×ˢ Icc (-R) R` 在拓扑同构 `ℂ ≃ ℝ × ℝ` 下的原像。 -/
theorem isCompact_stripSet (a b R : ℝ) : IsCompact (stripSet a b R) := by
  have hbox : IsCompact (Set.Icc a b ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hpre : stripSet a b R
      = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc a b ×ˢ Set.Icc (-R) R) := by
    ext z
    simp only [stripSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply]
  exact hpre ▸ Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr hbox

/-- 条带内的点属于 `stripSet`，用绝对值形式写的判据。 -/
theorem mem_stripSet_iff (a b R : ℝ) (z : ℂ) :
    z ∈ stripSet a b R ↔ a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ R := by
  simp only [stripSet, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- **主下界**：`Γ` 在 `a ≤ Re z ≤ b`、`|Im z| ≤ R` 且避开极点时有正下界。 -/
theorem Gamma_norm_ge_on_compact {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → d ≤ ‖Complex.Gamma z‖ := by
  have hne : (stripSet a b R).Nonempty := by
    refine ⟨(a : ℂ), (mem_stripSet_iff a b R _).mpr ⟨le_rfl, hab, ?_⟩⟩
    simp only [Complex.ofReal_im, abs_zero]
    exact hR.le
  have hcont : ContinuousOn (fun z : ℂ => ‖Complex.Gamma z‖) (stripSet a b R) := by
    intro z hz
    have hz' : a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ R := (mem_stripSet_iff a b R z).mp hz
    exact (Complex.continuousAt_Gamma z (h_away z hz'.1 hz'.2.1 hz'.2.2)).norm.continuousWithinAt
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_stripSet a b R).exists_isMinOn hne hcont
  refine ⟨‖Complex.Gamma z₀‖, ?_, ?_⟩
  · have hz₀' : a ≤ z₀.re ∧ z₀.re ≤ b ∧ |z₀.im| ≤ R := (mem_stripSet_iff a b R z₀).mp hz₀
    have hG : Complex.Gamma z₀ ≠ 0 :=
      Complex.Gamma_ne_zero (h_away z₀ hz₀'.1 hz₀'.2.1 hz₀'.2.2)
    have hnz : ‖Complex.Gamma z₀‖ ≠ 0 := fun h => hG (norm_eq_zero.mp h)
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)
  · intro z h1 h2 h3
    exact hmin ((mem_stripSet_iff a b R z).mpr ⟨h1, h2, h3⟩)

/-- 同一区域上模平方形式的正下界（与 `normSq_Gamma_strip_le` 同型）。 -/
theorem Gamma_normSq_ge_on_compact {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
    (h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R →
      d ≤ Complex.normSq (Complex.Gamma z) := by
  obtain ⟨d, hd, hle⟩ := Gamma_norm_ge_on_compact hab hR h_away
  refine ⟨d ^ 2, pow_pos hd 2, fun z h1 h2 h3 => ?_⟩
  have h := hle z h1 h2 h3
  have hnn : (0 : ℝ) ≤ ‖Complex.Gamma z‖ := norm_nonneg _
  have hsq : d ^ 2 ≤ ‖Complex.Gamma z‖ ^ 2 := by nlinarith [hd.le, h]
  linarith [Complex.sq_norm (Complex.Gamma z)]

/-- `0 < a` 的右半平面特化：此时 `h_away` 自动成立，调用方不必再证 `z ≠ -n`。

条带整体位于 `Re z ≥ a > 0`，而 `Γ` 的极点只在 `0, -1, -2, …` 上（实部 `≤ 0`），
两者不相交，于是极点条件从陈述里消失。这是给右半平面调用方的零代价特化。 -/
theorem Gamma_norm_ge_on_pos_strip {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → d ≤ ‖Complex.Gamma z‖ := by
  have h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n := by
    intro z h1 _ _ n hz
    have hre : (-(n : ℂ)).re = -(n : ℝ) := by simp
    have h1' : a ≤ (-(n : ℂ)).re := by rw [← hz]; exact h1
    rw [hre] at h1'
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  exact Gamma_norm_ge_on_compact hab hR h_away

end GoldbachCircleToolkit
