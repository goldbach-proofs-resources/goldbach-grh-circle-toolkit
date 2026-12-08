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

/-- End-to-end demo combining the exact primitive-only Goldbach character identity on `N = 2^k`,
the `χ ↔ χ·χ₄` pointwise pairing identity, and the 1-level quarter-window vanishing theorem. -/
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

/-- End-to-end demo combining the exact Hecke transfer operator identity, `(q, n)`-dispersion
off-diagonal collapse, and the 2-index indicator `X_ind = 1_{q₁ = q₂}` migration theorem. -/
theorem parityDilationHeckeAndDispersionDemo
    (f : ℕ → ℂ) (N p : ℕ) (hp : 0 < p) (α : ℝ)
    {m₁ m₂ n p₁ p₂ q Nz : ℤ} (hn : n ≠ 0) (hcop : IsCoprime n Nz)
    (h1 : m₁ * n + p₁ * q = Nz) (h2 : m₂ * n + p₂ * q = Nz)
    (I_M I_K P_Y I_Q : Finset ℕ) (H : ℕ) (w : ℂ) :
    let E_off :=
      ((((((P_Y ×ˢ P_Y) ×ˢ I_M) ×ˢ I_M) ×ˢ I_K) ×ˢ I_K) ×ˢ I_Q).filter
        (fun e =>
          let a₁ := e.1.1.1.1.1.1
          let a₂ := e.1.1.1.1.1.2
          let b₁ := e.1.1.1.1.2
          let b₂ := e.1.1.1.2
          let c₁ := e.1.1.2
          let c₂ := e.1.2
          let qv := e.2
          a₁ ≠ a₂ ∧ b₁ * c₁ + a₁ * qv = H ∧ b₂ * c₂ + a₂ * qv = H)
    let suppX := E_off.image (fun e => (e.1.1.1.1.2, e.1.1.1.2))
    let X_ind : ℕ × ℕ → ℂ := fun mm => if mm ∈ suppX then 1 else 0
    (∑ q₀ ∈ (Finset.range (N + 1)).filter (fun q₀ => p * q₀ ≤ N),
        f (N - p * q₀) * eChar (α * (q₀ : ℝ))) =
      ((p : ℂ)⁻¹) * ∑ h ∈ Finset.range p,
        (∑ u ∈ Finset.range (N + 1), f u * eChar (((α + (h : ℝ)) / (p : ℝ)) * ((N - u : ℕ) : ℝ))) ∧
    (∃ d : ℤ, p₂ - p₁ = d * n ∧ m₁ - m₂ = d * q ∧ p₂ * m₁ - p₁ * m₂ = d * Nz) ∧
    ((∀ n₀ s₀ : ℕ,
        (∑ e ∈ E_off.filter (fun _e => _e.1.1.2 = n₀ ∧ _e.1.2 = s₀),
            X_ind (e.1.1.1.1.2, e.1.1.1.2) * w) =
        (∑ _e ∈ E_off.filter (fun _e => _e.1.1.2 = n₀ ∧ _e.1.2 = s₀), w)) ∧
      suppX.card ≤ E_off.card) :=
  ⟨hecke_transfer_prime_shift_identity f N p hp α,
   qn_dispersion_offdiag_identities hn hcop h1 h2,
   indicator_support_minor_arc_migration I_M I_K P_Y I_Q H w⟩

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
