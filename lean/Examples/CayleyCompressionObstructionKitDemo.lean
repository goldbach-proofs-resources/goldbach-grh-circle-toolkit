/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.CayleyCompressionObstructionKit

open scoped BigOperators
open Complex Real
open GoldbachCircleToolkit.CayleyCompressionObstruction

namespace GoldbachCircleToolkitExamples

/-- End-to-end demo combining the exact mod-`H` interval compression identity with the
off-diagonal Dirichlet-character quadratic-form unification on `I = [1, H / Y_hi)`. -/
theorem cayleyCompressionUnificationDemo {H Y_hi : ℕ} [NeZero H]
    (P_Y I : Finset ℕ)
    (hP : ∀ p ∈ P_Y, 0 < p ∧ p ≤ Y_hi ∧ ¬ p ∣ H ∧ Nat.Coprime p H)
    (hI : ∀ u ∈ I, 0 < u ∧ Y_hi * u < H ∧ Nat.Coprime u H)
    (f : ℕ → ℝ) (V : ℝ) {u q : ℕ} (hu : u ∈ I) (hq : q ∈ I) (w : ℂ) :
    (∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y, if p₁ * u + p₂ * q = H then w else 0) =
      (∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
        if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then w else 0) ∧
    ((Nat.totient H : ℂ)⁻¹) *
      (∑ χ : DirichletCharacter ℂ H,
        χ (-1 : ZMod H) *
          ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - (P_Y.card : ℝ)) / V ^ 2 : ℝ) : ℂ)) *
            ((‖∑ u ∈ I, (f u : ℂ) * χ (u : ZMod H)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ u ∈ I, ∑ q ∈ I, ((f u * f q : ℝ) : ℂ) *
        ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
          if p₁ * u + p₂ * q = H then (((1 / V ^ 2 : ℝ) : ℂ)) else 0 :=
  ⟨(exact_compression_identity_on_interval P_Y I
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩)
      (fun u hu => ⟨(hI u hu).1, (hI u hu).2.1⟩) hu hq w).2,
   compressed_quadratic_form_dirichlet_unification P_Y I hP hI f V⟩

/-- End-to-end demo combining prime-ratio disjointness from the triangle kernel,
vanishing of triangle Cayley symbols on `I × I`, and the exact Cayley dual Parseval wall. -/
theorem cayleyDualParsevalWallDemo {H Y p₁ p₂ r₁ r₂ u q : ℕ} [NeZero H]
    (h4Y : 4 * Y ^ 2 ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H)
    (hp₁ : p₁ ∈ P_Y) (hp₂ : p₂ ∈ P_Y) (hne : p₁ ≠ p₂)
    (hcopr₂ : Nat.Coprime r₂ H) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hsum : r₁ + r₂ ≤ 2 * Y)
    (hu : 1 ≤ u) (hq : 1 ≤ q) (hu_lt : 2 * Y * u < H) (hq_lt : 2 * Y * q < H)
    {V : ℝ} (hV : 0 < V) (b : (ZMod H)ˣ → ℂ)
    (hdisj : ∀ (a : ℕ) (ha : a ∈ P_Y) (c : ℕ) (hc : c ∈ P_Y), a ≠ c →
      b (-(ZMod.unitOfCoprime a (hP a ha).2.2.2 *
        (ZMod.unitOfCoprime c (hP c hc).2.2.2)⁻¹)) = 0) :
    let P : ℝ := (P_Y.card : ℝ)
    let φ : ℝ := (Nat.totient H : ℝ)
    let d : DirichletCharacter ℂ H → ℂ := fun χ =>
      if χ = 1 then 0
      else χ (-1 : ZMod H) *
        ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) / V ^ 2 : ℝ) : ℂ))
    let z : DirichletCharacter ℂ H → ℂ := fun χ =>
      ∑ g : (ZMod H)ˣ, b g * χ (g : ZMod H)
    ((-( (p₁ : ZMod H) * (p₂ : ZMod H)⁻¹)) ≠ -((r₁ : ZMod H) * (r₂ : ZMod H)⁻¹)) ∧
    ((r₁ * u + r₂ * q : ℕ) : ZMod H) ≠ 0 ∧
    (∑ χ : DirichletCharacter ℂ H, ‖d χ - z χ‖ ^ 2) ≥
      φ * (P * (P - 1) / V ^ 4) * (1 - P * (P - 1) / φ) ^ 2 := by
  exact ⟨prime_ratio_disjoint_triangle h4Y (hP p₁ hp₁).1 (hP p₂ hp₂).1 hne
      (hP p₁ hp₁).2.1 (hP p₁ hp₁).2.2.1 (hP p₂ hp₂).2.1 (hP p₂ hp₂).2.2.1
      (hP p₂ hp₂).2.2.2 hcopr₂ hr₁ hr₂ hsum,
   triangle_cayley_vanishes_on_interval hr₁ hr₂ hsum hu hq hu_lt hq_lt,
   (cayley_dual_parseval_wall h4Y P_Y hP hV b hdisj).1⟩

/-- End-to-end demo combining the zero-error centered 4th Dirichlet moment `≤ 9 P⁴ φ(H)`,
the off-diagonal PSD split Holder wall, the exact even/odd PSD trace identity,
and the multiplicative Fourier `ℓ¹` obstruction. -/
theorem cayleyPsdSplitAndFourierL1Demo {H Y : ℕ} [NeZero H]
    (h16Y4 : 16 * Y ^ 4 ≤ H) (hY : 1 ≤ Y) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H)
    {V : ℝ} (hV : 0 < V) (g : (ZMod H)ˣ → ℂ) (x : (ZMod H)ˣ) :
    let P : ℝ := (P_Y.card : ℝ)
    let φ : ℝ := (Nat.totient H : ℝ)
    let μ_off : DirichletCharacter ℂ H → ℝ := fun χ =>
      if χ = 1 then 0
      else (χ (-1 : ZMod H)).re * ((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) / V ^ 2)
    let μ_pos : DirichletCharacter ℂ H → ℝ := fun χ => max (μ_off χ) 0
    let μ_neg : DirichletCharacter ℂ H → ℝ := fun χ => max (-μ_off χ) 0
    let ghat : DirichletCharacter ℂ H → ℂ := fun χ =>
      ((Nat.totient H : ℂ)⁻¹) * ∑ y : (ZMod H)ˣ, g y * star (χ (y : ZMod H))
    (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4) ≤ φ * (9 * P ^ 4) ∧
    ((P * (P - 1) - P ^ 2 * (P - 1) ^ 2 / φ) / V ^ 2) ^ 3 ≤
      ((1 / φ) * ∑ χ : DirichletCharacter ℂ H, (μ_pos χ + μ_neg χ)) ^ 2 * (9 * P ^ 4 / V ^ 2) ∧
    (1 / φ) * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ (-1 : ZMod H) = 1),
        ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 / V ^ 2) = P / (2 * V ^ 2) ∧
    ‖g x‖ ≤ ∑ χ : DirichletCharacter ℂ H, ‖ghat χ‖ := by
  have h4Y : 4 * Y ≤ H := by
    have hY4 : Y ≤ Y ^ 4 := le_self_pow₀ hY (by omega : 4 ≠ 0)
    omega
  exact ⟨(dirichlet_centered_fourth_moment_exact h16Y4 P_Y hP).2.2,
    (offdiag_psd_split_holder_wall h16Y4 P_Y hP hV).1,
    (full_even_odd_psd_trace_exact h4Y P_Y hP hV).1,
    dirichlet_fourier_l1_ge_pointwise g x⟩

end GoldbachCircleToolkitExamples
