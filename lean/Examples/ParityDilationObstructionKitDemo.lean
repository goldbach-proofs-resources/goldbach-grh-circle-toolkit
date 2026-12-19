/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.ParityDilationObstructionKit

open scoped BigOperators
open Complex Real
open GoldbachCircleToolkit.ContinuousParseval
open GoldbachCircleToolkit.ParityDilationObstruction

namespace GoldbachCircleToolkitExamples

/-- End-to-end demo combining the exact primitive-only character identity on `N = 2^k`,
the `χ ↔ χ·χ₄` pointwise pairing identity, and the quarter-window dilation support identity. -/
theorem parityDilationPrimitiveCharDemo {k : ℕ} (hk : 3 ≤ k)
    (S : Finset ℕ) (hodd : ∀ n ∈ S, n % 2 = 1)
    (hwin : ∀ n ∈ S, 2 ^ (k - 2) < n ∧ n < 3 * 2 ^ (k - 2))
    (w : ℕ → ℝ) (χ : ℕ → ℂ) (W : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ (1 : ℝ) / 4 ∨ (3 : ℝ) / 4 ≤ x → W x = 0)
    (u : ℝ) :
    let q := 2 ^ k
    let q' := 2 ^ (k - 1)
    have hq'_dvd : q' ∣ q := Nat.pow_dvd_pow 2 (by omega)
    let P_prim : Finset (DirichletCharacter ℂ q) :=
      Finset.univ \ (Finset.univ.image (DirichletCharacter.changeLevel hq'_dvd))
    (∑ ξ ∈ P_prim,
        ξ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * ξ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) =
      (Nat.totient q' : ℂ) *
        ∑ a ∈ S, ∑ b ∈ S, (if a + b = q then ((w a * w b : ℝ) : ℂ) else 0) ∧
    ‖∑ n ∈ S, (w n : ℂ) * χ n‖ ^ 2 - ‖∑ n ∈ S, (w n : ℂ) * (χ n * chi4Val n)‖ ^ 2 =
      4 * ((∑ n ∈ S.filter (fun n => n % 4 = 1), (w n : ℂ) * χ n) *
        star (∑ n ∈ S.filter (fun n => n % 4 = 3), (w n : ℂ) * χ n)).re ∧
    W u * W ((3 : ℕ) * u) = 0 :=
  ⟨primitive_goldbach_identity_pow2 hk S hodd hwin w,
   chi4_parity_pairing_identity S hodd (fun n => (w n : ℂ)) χ,
   one_level_prime_sum_vanishes_on_quarter_window W hsupp (le_refl 3) u⟩

/-- End-to-end demo combining the exact Hecke transfer operator identity, weighted
Cauchy-Schwarz contraction, and the `(q, n)`-dispersion off-diagonal collapse identity. -/
theorem parityDilationHeckeAndDispersionDemo {ι : Type*}
    (f : ℕ → ℂ) (N p : ℕ) (hp : 0 < p) (α : ℝ)
    (P : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ P, 0 < w i) (g : ι → ℂ)
    (hV : 0 < ∑ i ∈ P, w i)
    {m₁ m₂ n p₁ p₂ q Nz : ℤ} (hn : n ≠ 0) (hcop : IsCoprime n Nz)
    (h1 : m₁ * n + p₁ * q = Nz) (h2 : m₂ * n + p₂ * q = Nz) :
    let V := ∑ i ∈ P, w i
    (∑ q₀ ∈ (Finset.range (N + 1)).filter (fun q₀ => p * q₀ ≤ N),
        f (N - p * q₀) * eChar (α * (q₀ : ℝ))) =
      ((p : ℂ)⁻¹) * ∑ h ∈ Finset.range p,
        (∑ u ∈ Finset.range (N + 1), f u * eChar (((α + (h : ℝ)) / (p : ℝ)) * ((N - u : ℕ) : ℝ))) ∧
    ‖((V⁻¹ : ℝ) : ℂ) * ∑ i ∈ P, ((w i : ℝ) : ℂ) * g i‖ ^ 2 ≤
      V⁻¹ * ∑ i ∈ P, w i * ‖g i‖ ^ 2 ∧
    (∃ d : ℤ, p₂ - p₁ = d * n ∧ m₁ - m₂ = d * q ∧ p₂ * m₁ - p₁ * m₂ = d * Nz) :=
  ⟨hecke_transfer_prime_shift_identity f N p hp α,
   principal_mode_weighted_l2_contraction P w hw g hV,
   qn_dispersion_offdiag_identities hn hcop h1 h2⟩

/-- End-to-end demo combining the `2R × 2R` cyclic bidiagonal determinant theorem, the prime
multiset zero-determinant characterization, and the two-sided prime-dilation vise exponent. -/
theorem parityDilationCyclicViseDemo {R : ℕ} (hR : 1 ≤ R)
    (x y : Fin (2 * R) → ℕ) (hx : ∀ i, Nat.Prime (x i)) (hy : ∀ i, Nat.Prime (y i))
    {H Y ρ : ℝ} (hH : 1 < H) (hY : 0 < Y) (hρ : ρ < (1 : ℝ) / 2) (hYeq : Y = H ^ ρ) :
    ((cyclicBidiagMatrix (fun i => (x i : ℤ)) (fun i => (y i : ℤ))).det = 0 ↔
      Finset.univ.val.map x = Finset.univ.val.map y) ∧
    ((H / Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) * Y ^ ((1 : ℝ) / 2) ≤ Y ↔
      (H / Y) ^ (2 : ℕ) ≤ Y ^ (2 * R)) ∧
    H < (H / Y) ^ (2 : ℕ) := by
  have hdet := det_cyclicBidiagMatrix hR (fun i => (x i : ℤ)) (fun i => (y i : ℤ))
  have hzero := cyclic_det_eq_zero_iff_prime_multiset_eq x y hx hy
  have hvise := twosided_dilation_vise_exponent hH hY hR
  refine ⟨?_, hvise.1, hvise.2 ρ hρ hYeq⟩
  rw [hdet]
  exact hzero

end GoldbachCircleToolkitExamples
