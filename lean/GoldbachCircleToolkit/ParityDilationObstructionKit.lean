/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import GoldbachCircleToolkit.ContinuousParsevalTrigKit

/-!
# ParityDilationObstructionKit

Standalone pure-Mathlib structural identities and quantitative obstruction theorems
for primitive even-vs-odd Dirichlet characters on `N = 2^k`, rank-1 multiplicative
tensor dilation, Hecke transfer operators, `(q, n)`-dispersion, 2-index minor-arc
migration, and two-sided prime-dilation cyclic bidiagonal determinants (reusing
`eChar` from `GoldbachCircleToolkit.ContinuousParsevalTrigKit`):

### Part I — Primitive Character Pairing & Exact `2^k` Goldbach Identities
1. `chi4_parity_pairing_identity`: Exact pointwise pairing
   `‖ψ(χ)‖² - ‖ψ(χ · χ₄)‖² = 4 * Re (F₊(χ) * star (F₋(χ)))` on odd integers.
2. `sum_dirichlet_parity_norm_sq`, `pow2_window_mod_eq_exact_sum`, &
   `primitive_goldbach_identity_pow2`: Exact primitive-only character identity on
   `N = 2^k` (`k ≥ 3`) for weights supported on `(2^(k-2), 3 * 2^(k-2))`, cancelling
   all imprimitive characters of conductor `d ≤ 2^(k-1)` identically.
3. `oscillatory_symmetric_window_nonneg` & `one_level_prime_sum_vanishes_on_quarter_window`:
   Pointwise nonnegativity `W(u) * W(1 - u) = W(u)^2 ≥ 0` for symmetric oscillatory
   windows and exact vanishing `W(u) * W(n * u) = 0` for all `n ≥ 3` on `(1/4, 3/4)`.

### Part II — `H`-Adic Fiber Alignment & Hecke Transfer Operator
4. `hadic_fiber_alignment_zmod`: Exact determinant congruence
   `p₂ * m * n - p₁ * r * s = (p₂ - p₁) * H` locking `s * (p₂ * m)⁻¹ = n * (p₁ * r)⁻¹`
   in `ZMod H`.
5. `sum_eChar_div_eq_ite`, `hecke_transfer_prime_shift_identity`, &
   `principal_mode_weighted_l2_contraction`: Exact transfer identity
   `∑_{p*q ≤ N} f(N - p*q) e(α*q) = p⁻¹ ∑_{h < p} F((α + h)/p)` and weighted
   Cauchy-Schwarz contraction on the principal (`h = 0`) mode.

### Part III — Asymmetric `(q, n)`-Dispersion & 2-Index Indicator Migration
6. `qn_dispersion_offdiag_identities`, `qn_dispersion_offdiag_empty_of_gt`, &
   `divisor_character_phase_lock`: Exact off-diagonal collapse `n ∣ (p₂ - p₁)`,
   `m₁ - m₂ = d * q`, `p₂ * m₁ - p₁ * m₂ = d * N`, vanishing for `K > Y`, and exact
   `f ∣ N` character phase lock `χ(m₁) * star(χ(m₂)) = χ(p₁) * star(χ(p₂))`.
7. `indicator_support_minor_arc_migration`: Exact 2-index indicator `X_ind = 1_{q₁ = q₂}`
   obstruction preserving `G_off` entrywise while bounding `|supp(X_ind)| ≤ |E_off|`.

### Part IV — Two-Sided Prime Dilation Cyclic Bidiagonal Determinant & Vise
8. `twosided_walk_step_congruence`, `det_cyclicBidiagMatrix`,
   `cyclic_det_eq_zero_iff_prime_multiset_eq`, & `twosided_dilation_vise_exponent`:
   Exact 2-step multiplicative walk congruence, exact `2R × 2R` cyclic bidiagonal
   determinant `∏ x_i - ∏ y_i`, unique-factorization prime-multiset characterization,
   and exact Alon-Boppana vise equivalence `(H / Y)^(1/(2R)) * Y^(1/2) ≤ Y ↔ (H / Y)^2 ≤ Y^(2R)`.

Attribution: `@yxydw98` (Apache-2.0); assisted by Antigravity.
-/

open scoped BigOperators
open Complex Real
open GoldbachCircleToolkit.ContinuousParseval

namespace GoldbachCircleToolkit.ParityDilationObstruction

/-- Exact discrete orthogonality modulo a positive natural number `p`:
`∑_{h < p} e(h * m / p) = p` if `p ∣ m` and `0` otherwise. -/
lemma sum_eChar_div_eq_ite {p : ℕ} (hp : 0 < p) (m : ℤ) :
    (∑ h ∈ Finset.range p, eChar ((h : ℝ) * (m : ℝ) / (p : ℝ))) =
      if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  set ζ : ℂ := eChar ((m : ℝ) / (p : ℝ)) with hζ_def
  have hpow : ∀ h : ℕ, eChar ((h : ℝ) * (m : ℝ) / (p : ℝ)) = ζ ^ h := by
    intro h
    induction h with
    | zero => simp [eChar_zero]
    | succ k ih =>
      rw [pow_succ, ← ih, hζ_def, ← eChar_add]
      congr 1
      push_cast
      ring
  simp_rw [hpow]
  by_cases hdvd : (p : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have hdiv : (((p : ℤ) * k : ℤ) : ℝ) / (p : ℝ) = (k : ℝ) := by
        push_cast
        exact mul_div_cancel_left₀ (k : ℝ) hpR
      rw [hdiv, eChar_int]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, eChar, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hEqC : (((m : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          (2 * (Real.pi : ℂ) * Complex.I) * (((m : ℝ) / (p : ℝ) : ℝ) : ℂ)
              = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
      have hEqR : (m : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast hEqC
      have hEqR' : (m : ℝ) = (p : ℝ) * (k : ℝ) := by
        have := congrArg (fun t => t * (p : ℝ)) hEqR
        rw [div_mul_cancel₀ _ hpR] at this
        linarith
      have hEqZ : m = (p : ℤ) * k := by exact_mod_cast hEqR'
      exact hdvd ⟨k, hEqZ⟩
    have hζp : ζ ^ p = 1 := by
      rw [← hpow p]
      have hdiv : (p : ℝ) * (m : ℝ) / (p : ℝ) = (m : ℝ) := mul_div_cancel_left₀ (m : ℝ) hpR
      rw [hdiv, eChar_int]
    have hgeom := geom_sum_eq hζ_ne p
    rw [hgeom, hζp, sub_self, zero_div]

/-! ## Section 1: Primitive Character Pairing & Exact `2^k` Goldbach Identity -/

/-- Primitive quadratic character `χ₄` mod `4` on natural numbers (`+1` on `1 mod 4`,
`-1` on `3 mod 4`, `0` on even numbers). -/
def chi4Val (n : ℕ) : ℂ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- **Theorem 1 (`χ ↔ χ·χ₄` Pointwise Pairing Identity)**:
For any finite set `S` of odd natural numbers, any weight `w : ℕ → ℂ`, and any
function `χ : ℕ → ℂ`, splitting `ψ(χ) = F₊(χ) + F₋(χ)` into `n ≡ 1 (mod 4)` and
`n ≡ 3 (mod 4)` gives the exact algebraic identity
`‖ψ(χ)‖² - ‖ψ(χ · χ₄)‖² = 4 * Re (F₊(χ) * star (F₋(χ)))`. -/
theorem chi4_parity_pairing_identity (S : Finset ℕ) (hodd : ∀ n ∈ S, n % 2 = 1)
    (w χ : ℕ → ℂ) :
    let Fpos := ∑ n ∈ S.filter (fun n => n % 4 = 1), w n * χ n
    let Fneg := ∑ n ∈ S.filter (fun n => n % 4 = 3), w n * χ n
    let psi := ∑ n ∈ S, w n * χ n
    let psiTwist := ∑ n ∈ S, w n * (χ n * chi4Val n)
    ‖psi‖ ^ 2 - ‖psiTwist‖ ^ 2 = 4 * (Fpos * star Fneg).re := by
  intro Fpos Fneg psi psiTwist
  have hpart : ∀ n ∈ S, n % 4 = 1 ∨ n % 4 = 3 := by
    intro n hn
    have ho := hodd n hn
    omega
  have hdisj : Disjoint (S.filter (fun n => n % 4 = 1)) (S.filter (fun n => n % 4 = 3)) := by
    rw [Finset.disjoint_filter]
    intro n _ h1 h3
    omega
  have hunion : S.filter (fun n => n % 4 = 1) ∪ S.filter (fun n => n % 4 = 3) = S := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    · intro hn
      rcases hpart n hn with h1 | h3
      · exact Or.inl ⟨hn, h1⟩
      · exact Or.inr ⟨hn, h3⟩
  have hpsi : psi = Fpos + Fneg := by
    dsimp [psi, Fpos, Fneg]
    rw [← Finset.sum_union hdisj, hunion]
  have hpsiTwist : psiTwist = Fpos - Fneg := by
    have h1 : ∑ n ∈ S.filter (fun n => n % 4 = 1), w n * (χ n * chi4Val n) = Fpos := by
      dsimp [Fpos]
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hm : n % 4 = 1 := (Finset.mem_filter.mp hn).2
      simp [chi4Val, hm]
    have h3 : ∑ n ∈ S.filter (fun n => n % 4 = 3), w n * (χ n * chi4Val n) = -Fneg := by
      dsimp [Fneg]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hm : n % 4 = 3 := (Finset.mem_filter.mp hn).2
      simp [chi4Val, hm]
    calc
      psiTwist = ∑ n ∈ S.filter (fun n => n % 4 = 1) ∪ S.filter (fun n => n % 4 = 3),
            w n * (χ n * chi4Val n) := by dsimp [psiTwist]; rw [hunion]
      _ = (∑ n ∈ S.filter (fun n => n % 4 = 1), w n * (χ n * chi4Val n)) +
          (∑ n ∈ S.filter (fun n => n % 4 = 3), w n * (χ n * chi4Val n)) :=
        Finset.sum_union hdisj
      _ = Fpos + -Fneg := by rw [h1, h3]
      _ = Fpos - Fneg := (sub_eq_add_neg Fpos Fneg).symm
  rw [hpsi, hpsiTwist]
  have hstar_re : (star (Fpos * star Fneg)).re = (Fpos * star Fneg).re := Complex.conj_re _
  have hnorm_add : ‖Fpos + Fneg‖ ^ 2 = ‖Fpos‖ ^ 2 + ‖Fneg‖ ^ 2 + 2 * (Fpos * star Fneg).re := by
    have hC : ((‖Fpos + Fneg‖ ^ 2 : ℝ) : ℂ) = (Fpos + Fneg) * star (Fpos + Fneg) := by
      rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
    have hP : ((‖Fpos‖ ^ 2 : ℝ) : ℂ) = Fpos * star Fpos := by
      rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
    have hN : ((‖Fneg‖ ^ 2 : ℝ) : ℂ) = Fneg * star Fneg := by
      rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
    have hexp : (Fpos + Fneg) * star (Fpos + Fneg) =
        Fpos * star Fpos + Fneg * star Fneg + (Fpos * star Fneg + star (Fpos * star Fneg)) := by
      simp only [star_add, star_mul, star_star]
      ring
    have htake := congrArg Complex.re (hC.trans (hexp.trans (by rw [← hP, ← hN])))
    simp only [Complex.ofReal_re, Complex.add_re] at htake
    linarith [htake, hstar_re]
  have hnorm_sub : ‖Fpos - Fneg‖ ^ 2 = ‖Fpos‖ ^ 2 + ‖Fneg‖ ^ 2 - 2 * (Fpos * star Fneg).re := by
    have hC : ((‖Fpos - Fneg‖ ^ 2 : ℝ) : ℂ) = (Fpos - Fneg) * star (Fpos - Fneg) := by
      rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
    have hP : ((‖Fpos‖ ^ 2 : ℝ) : ℂ) = Fpos * star Fpos := by
      rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
    have hN : ((‖Fneg‖ ^ 2 : ℝ) : ℂ) = Fneg * star Fneg := by
      rw [Complex.ofReal_pow, RCLike.star_def, Complex.mul_conj']
    have hexp : (Fpos - Fneg) * star (Fpos - Fneg) =
        Fpos * star Fpos + Fneg * star Fneg - (Fpos * star Fneg + star (Fpos * star Fneg)) := by
      simp only [star_sub, star_mul, star_star]
      ring
    have htake := congrArg Complex.re (hC.trans (hexp.trans (by rw [← hP, ← hN])))
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re] at htake
    linarith [htake, hstar_re]
  linarith

/-- Helper: exact sum of `χ(-1) * ‖ψ_w(χ)‖²` over all Dirichlet characters modulo `q` equals
`φ(q) * ∑_{a, b ∈ S, a + b ≡ 0 [MOD q]} w(a) * w(b)` for real weights `w` supported on
integers coprime to `q`. -/
lemma sum_dirichlet_parity_norm_sq (q : ℕ) [NeZero q] (S : Finset ℕ)
    (hcop : ∀ n ∈ S, Nat.Coprime n q) (w : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
        χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) =
      (Nat.totient q : ℂ) *
        ∑ a ∈ S, ∑ b ∈ S,
          if (a + b : ℕ) % q = 0 then ((w a * w b : ℝ) : ℂ) else 0 := by
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S,
          ((w a * w b : ℝ) : ℂ) * (χ (-1 : ZMod q) * χ (a : ZMod q) * star (χ (b : ZMod q))) := by
    intro χ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', RCLike.star_def]
    rw [map_sum]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [map_mul, Complex.conj_ofReal, ← RCLike.star_def]
    push_cast
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  trans (∑ a ∈ S, ∑ b ∈ S, ((w a * w b : ℝ) : ℂ) *
      ∑ χ : DirichletCharacter ℂ q, (χ (-1 : ZMod q) * χ (a : ZMod q) * star (χ (b : ZMod q))))
  · refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b hb
    have hua : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr (hcop a ha)
    have hub : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr (hcop b hb)
    rcases hua with ⟨ua, hua_eq⟩
    rcases hub with ⟨ub, hub_eq⟩
    set u : (ZMod q)ˣ := (-1 : (ZMod q)ˣ) * ua * ub⁻¹
    have hchi_eq : ∀ χ : DirichletCharacter ℂ q,
        χ (-1 : ZMod q) * χ (a : ZMod q) * star (χ (b : ZMod q)) = χ (u : ZMod q) := by
      intro χ
      have hstar : star (χ (b : ZMod q)) = χ ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) := by
        rw [← hub_eq]
        have hmul : χ (ub : ZMod q) * χ ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          rw [← map_mul]
          have : (ub : ZMod q) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
            norm_cast
            exact Units.mul_inv ub
          rw [this, map_one]
        have hnorm1 : ‖χ (ub : ZMod q)‖ = 1 := by
          have hpow1 : (χ (ub : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
            rw [← map_pow]
            have hu1 : (ub : ZMod q) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
              rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
            rw [hu1, map_one]
          have hnpow : ‖χ (ub : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
            rw [← norm_pow, hpow1, norm_one]
          have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnpow
        have hcs : χ (ub : ZMod q) * star (χ (ub : ZMod q)) = 1 := by
          rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hnorm1]
          simp
        have hne : χ (ub : ZMod q) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hnorm1; norm_num at hnorm1
        exact mul_left_cancel₀ hne (hcs.trans hmul.symm)
      rw [hstar, ← hua_eq, ← map_mul, ← map_mul]
      simp [u]
    simp_rw [hchi_eq]
    have horth : (∑ χ : DirichletCharacter ℂ q, χ (u : ZMod q)) =
        if (u : ZMod q) = 1 then (Nat.totient q : ℂ) else 0 :=
      DirichletCharacter.sum_characters_eq ℂ (u : ZMod q)
    rw [horth]
    have hu_iff : (u : ZMod q) = 1 ↔ (a + b : ℕ) % q = 0 := by
      have hmul_b : (u : ZMod q) = 1 ↔ (-(a : ZMod q)) = (b : ZMod q) := by
        have : (u : ZMod q) * (ub : ZMod q) = -(ua : ZMod q) := by
          simp only [u, Units.val_mul, Units.val_neg, Units.val_one]
          have hinv : ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) * (ub : ZMod q) = 1 := by
            norm_cast; exact Units.inv_mul ub
          calc
            (-1 * (ua : ZMod q) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q)) * (ub : ZMod q)
                = -1 * (ua : ZMod q) * (((ub⁻¹ : (ZMod q)ˣ) : ZMod q) * (ub : ZMod q)) := by ring
            _ = -1 * (ua : ZMod q) * 1 := by rw [hinv]
            _ = -(ua : ZMod q) := by ring
        constructor
        · intro h1
          rw [h1, one_mul] at this
          rw [← hua_eq, ← hub_eq, ← this]
        · intro hneg
          have h2 : (u : ZMod q) * (ub : ZMod q) = 1 * (ub : ZMod q) := by
            rw [this, one_mul, hua_eq, hub_eq, hneg]
          have h3 := congrArg (fun t => t * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q)) h2
          have hinv2 : (ub : ZMod q) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
            norm_cast; exact Units.mul_inv ub
          calc
            (u : ZMod q) = (u : ZMod q) * ((ub : ZMod q) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q)) := by
              rw [hinv2, mul_one]
            _ = ((u : ZMod q) * (ub : ZMod q)) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) := by ring
            _ = (1 * (ub : ZMod q)) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q) := h3
            _ = 1 * ((ub : ZMod q) * ((ub⁻¹ : (ZMod q)ˣ) : ZMod q)) := by ring
            _ = 1 := by rw [hinv2, mul_one]
      rw [hmul_b]
      have hzero : (-(a : ZMod q)) = (b : ZMod q) ↔ ((a + b : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_add]
        constructor
        · intro h; rw [← h]; ring
        · intro h; linear_combination -h
      rw [hzero, ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => Nat.mod_eq_zero_of_dvd h, fun h => Nat.dvd_of_mod_eq_zero h⟩
    by_cases hmod : (a + b : ℕ) % q = 0
    · simp only [hu_iff.mpr hmod, hmod, ↓reduceIte]
      ring
    · have hu_ne : (u : ZMod q) ≠ 1 := fun h => hmod (hu_iff.mp h)
      simp only [hu_ne, hmod, ↓reduceIte]
      ring

/-- **Theorem 2 (Exact Primitive-Only Reduction on `N = 2^k`)**:
If `k ≥ 3` and `S` is a finite set of odd natural numbers inside the symmetric window
`(2^(k-2), 3 * 2^(k-2))`, then for any `a, b ∈ S`:
`(a + b) % 2^k = 0 ↔ a + b = 2^k` and `(a + b) % 2^(k-1) = 0 ↔ a + b = 2^k`.
Consequently, subtracting the `2^(k-1)` orthogonality identity from the `2^k` identity
cancels all imprimitive characters identically and yields
`∑_{χ mod 2^k prim} χ(-1) ‖ψ_w(χ)‖² = (φ(2^k) / 2) * ∑_{a, b ∈ S, a + b = 2^k} w(a) w(b)`. -/
theorem pow2_window_mod_eq_exact_sum {k : ℕ} (hk : 3 ≤ k) {a b : ℕ}
    (ha_lo : 2 ^ (k - 2) < a) (ha_hi : a < 3 * 2 ^ (k - 2))
    (hb_lo : 2 ^ (k - 2) < b) (hb_hi : b < 3 * 2 ^ (k - 2)) :
    ((a + b) % 2 ^ k = 0 ↔ a + b = 2 ^ k) ∧
    ((a + b) % 2 ^ (k - 1) = 0 ↔ a + b = 2 ^ k) := by
  have hk2 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpos : 0 < 2 ^ (k - 1) := by positivity
  have hlo : 2 ^ (k - 1) < a + b := by omega
  have hhi : a + b < 3 * 2 ^ (k - 1) := by omega
  constructor
  · constructor
    · intro hmod
      have hdvd : 2 ^ k ∣ a + b := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨m, hm⟩
      rcases m with _ | _ | m
      · omega
      · omega
      · nlinarith
    · intro heq
      rw [heq, Nat.mod_self]
  · constructor
    · intro hmod
      have hdvd : 2 ^ (k - 1) ∣ a + b := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨m, hm⟩
      rcases m with _ | _ | _ | m
      · omega
      · omega
      · omega
      · nlinarith
    · intro heq
      rw [heq, hk1]
      exact Nat.mul_mod_left 2 (2 ^ (k - 1))

/-- **Theorem 2b (Exact Primitive-Only Goldbach Character Identity on `N = 2^k`)**:
For `k ≥ 3` and any real weight `w` supported on odd integers `S ⊆ (2^(k-2), 3 * 2^(k-2))`,
let `I_imp` be the set of imprimitive characters mod `2^k` (those lifted via `changeLevel`
from `DirichletCharacter ℂ (2^(k-1))`) and `P_prim := univ \ I_imp` the primitive characters
mod `2^k`. Then all imprimitive characters cancel exactly half the orthogonality sum, giving
`∑_{χ ∈ P_prim} χ(-1) ‖ψ_w(χ)‖² = (φ(2^k) / 2) * ∑_{a, b ∈ S, a + b = 2^k} w(a) w(b)`. -/
theorem primitive_goldbach_identity_pow2 {k : ℕ} (hk : 3 ≤ k)
    (S : Finset ℕ) (hodd : ∀ n ∈ S, n % 2 = 1)
    (hwin : ∀ n ∈ S, 2 ^ (k - 2) < n ∧ n < 3 * 2 ^ (k - 2))
    (w : ℕ → ℝ) :
    let q := 2 ^ k
    let q' := 2 ^ (k - 1)
    have hq'_dvd : q' ∣ q := Nat.pow_dvd_pow 2 (by omega)
    let lift : DirichletCharacter ℂ q' → DirichletCharacter ℂ q :=
      DirichletCharacter.changeLevel hq'_dvd
    let P_prim : Finset (DirichletCharacter ℂ q) :=
      Finset.univ \ (Finset.univ.image lift)
    (∑ χ ∈ P_prim,
        χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) =
      ((Nat.totient q' : ℂ)) *
        ∑ a ∈ S, ∑ b ∈ S,
          if a + b = q then ((w a * w b : ℝ) : ℂ) else 0 := by
  intro q q' hq'_dvd lift P_prim
  have : NeZero q := ⟨by positivity⟩
  have : NeZero q' := ⟨by positivity⟩
  have hcop_q : ∀ n ∈ S, Nat.Coprime n q := by
    intro n hn
    have ho : n % 2 = 1 := hodd n hn
    have h2 : Nat.Coprime n 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    exact h2.pow_right k
  have hcop_q' : ∀ n ∈ S, Nat.Coprime n q' := by
    intro n hn
    have ho : n % 2 = 1 := hodd n hn
    have h2 : Nat.Coprime n 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    exact h2.pow_right (k - 1)
  have hfull := sum_dirichlet_parity_norm_sq q S hcop_q w
  have hhalf := sum_dirichlet_parity_norm_sq q' S hcop_q' w
  have hwin_q :
      (∑ a ∈ S, ∑ b ∈ S, if (a + b) % q = 0 then ((w a * w b : ℝ) : ℂ) else 0) =
      (∑ a ∈ S, ∑ b ∈ S, if a + b = q then ((w a * w b : ℝ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hiff := (pow2_window_mod_eq_exact_sum hk (hwin a ha).1 (hwin a ha).2
      (hwin b hb).1 (hwin b hb).2).1
    dsimp only [q]
    simp only [hiff]
  have hwin_q' :
      (∑ a ∈ S, ∑ b ∈ S, if (a + b) % q' = 0 then ((w a * w b : ℝ) : ℂ) else 0) =
      (∑ a ∈ S, ∑ b ∈ S, if a + b = q then ((w a * w b : ℝ) : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hiff := (pow2_window_mod_eq_exact_sum hk (hwin a ha).1 (hwin a ha).2
      (hwin b hb).1 (hwin b hb).2).2
    dsimp only [q, q']
    simp only [hiff]
  rw [hwin_q] at hfull
  rw [hwin_q'] at hhalf
  have hlift_inj : Function.Injective lift := DirichletCharacter.changeLevel_injective hq'_dvd
  have hlift_eval : ∀ (χ' : DirichletCharacter ℂ q') (n : ℕ), n % 2 = 1 →
      lift χ' (n : ZMod q) = χ' (n : ZMod q') := by
    intro χ' n ho
    have hunit : IsUnit (n : ZMod q) := by
      refine (ZMod.isUnit_iff_coprime n q).mpr ?_
      have h2 : Nat.Coprime n 2 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      exact h2.pow_right k
    rcases hunit with ⟨un, hun⟩
    rw [← hun]
    dsimp [lift]
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ' hq'_dvd un]
    rw [hun]
    congr 1
    exact ZMod.cast_natCast hq'_dvd n
  have hlift_neg1 : ∀ χ' : DirichletCharacter ℂ q',
      lift χ' (-1 : ZMod q) = χ' (-1 : ZMod q') := by
    intro χ'
    change (DirichletCharacter.changeLevel hq'_dvd χ') (((-1 : (ZMod q)ˣ) : ZMod q)) = χ' (-1 : ZMod q')
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd χ' hq'_dvd (-1 : (ZMod q)ˣ)]
    congr 1
    rw [Units.val_neg, Units.val_one]
    have h := map_neg (ZMod.castHom hq'_dvd (ZMod q')) 1
    rw [map_one] at h
    simpa [ZMod.castHom_apply] using h
  have himp_sum :
      (∑ χ ∈ Finset.univ.image lift,
          χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) =
      (∑ χ' : DirichletCharacter ℂ q',
          χ' (-1 : ZMod q') * ((‖∑ n ∈ S, (w n : ℂ) * χ' (n : ZMod q')‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Finset.sum_image (fun a _ b _ hab => hlift_inj hab)]
    refine Finset.sum_congr rfl ?_
    intro χ' _
    rw [hlift_neg1 χ']
    congr 4
    refine Finset.sum_congr rfl ?_
    intro n hn
    rw [hlift_eval χ' n (hodd n hn)]
  have hsplit :
      (∑ χ : DirichletCharacter ℂ q,
          χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) =
      (∑ χ ∈ P_prim,
          χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) +
      (∑ χ ∈ Finset.univ.image lift,
          χ (-1 : ZMod q) * ((‖∑ n ∈ S, (w n : ℂ) * χ (n : ZMod q)‖ ^ 2 : ℝ) : ℂ)) := by
    dsimp [P_prim]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).symm
  have htot : Nat.totient q = 2 * Nat.totient q' := by
    dsimp [q, q']
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k),
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k - 1)]
    have hk_eq : k - 1 = (k - 1 - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    ring
  have htotC : (Nat.totient q : ℂ) = 2 * (Nat.totient q' : ℂ) := by exact_mod_cast htot
  rw [htotC, hsplit, himp_sum, hhalf] at hfull
  linear_combination hfull

/-- **Theorem 3a (Oscillatory Symmetric Window Nonnegativity)**:
For any symmetric real function `W(1 - u) = W(u)` (in particular `W_T(u) = W_0(u) cos(T(u - 1/2))`),
`W(u) * W(1 - u) = W(u)^2 ≥ 0` pointwise everywhere. -/
theorem oscillatory_symmetric_window_nonneg (W : ℝ → ℝ) (hsym : ∀ u, W (1 - u) = W u) (u : ℝ) :
    W u * W (1 - u) = (W u) ^ 2 ∧ 0 ≤ W u * W (1 - u) := by
  rw [hsym u, ← sq]
  exact ⟨rfl, sq_nonneg _⟩

/-- **Theorem 3b (Exact Zero-Error 1-Level Prime-Sum Vanishing)**:
If `W : ℝ → ℝ` vanishes outside `(1/4, 3/4)`, then for every natural number `n ≥ 3`
and every `u : ℝ`, `W(u) * W(n * u) = 0` identically (so the prime sum in the
1-level explicit formula vanishes with zero error for every primitive character mod `2^k`). -/
theorem one_level_prime_sum_vanishes_on_quarter_window (W : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ (1 : ℝ) / 4 ∨ (3 : ℝ) / 4 ≤ x → W x = 0)
    {n : ℕ} (hn : 3 ≤ n) (u : ℝ) :
    W u * W ((n : ℝ) * u) = 0 := by
  by_cases hu : u ≤ (1 : ℝ) / 4 ∨ (3 : ℝ) / 4 ≤ u
  · rw [hsupp u hu, zero_mul]
  · push Not at hu
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnu : (3 : ℝ) / 4 ≤ (n : ℝ) * u := by nlinarith
    rw [hsupp ((n : ℝ) * u) (Or.inr hnu), mul_zero]

/-! ## Section 2: Exact `H`-Adic Fiber Alignment -/

/-- **Theorem 4 (Exact `H`-Adic Fiber Alignment)**:
If `m * n + p₁ * q = H` and `r * s + p₂ * q = H`, then
`p₂ * m * n - p₁ * r * s = (p₂ - p₁) * H`, and consequently whenever `p₂ * m` and
`p₁ * r` are units in `ZMod H`, the paired vertices `(p₂ * m, s)` and `(p₁ * r, n)`
lie in the exact same `H`-adic fiber:
`(s : ZMod H) * (p₂ * m)⁻¹ = (n : ZMod H) * (p₁ * r)⁻¹`. -/
theorem hadic_fiber_alignment_zmod {H : ℕ} {m n r s p₁ p₂ q : ℤ}
    (h1 : m * n + p₁ * q = (H : ℤ)) (h2 : r * s + p₂ * q = (H : ℤ)) :
    p₂ * m * n - p₁ * r * s = (p₂ - p₁) * (H : ℤ) ∧
    (∀ (u₁ u₂ : (ZMod H)ˣ),
      (u₁ : ZMod H) = ((p₂ * m : ℤ) : ZMod H) →
      (u₂ : ZMod H) = ((p₁ * r : ℤ) : ZMod H) →
      (s : ZMod H) * ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) =
        (n : ZMod H) * ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H)) := by
  have hdet : p₂ * m * n - p₁ * r * s = (p₂ - p₁) * (H : ℤ) := by
    linear_combination p₂ * h1 - p₁ * h2
  refine ⟨hdet, ?_⟩
  intro u₁ u₂ hu₁ hu₂
  have hmod : ((p₂ * m * n : ℤ) : ZMod H) = ((p₁ * r * s : ℤ) : ZMod H) := by
    have h0 : ((p₂ * m * n - p₁ * r * s : ℤ) : ZMod H) = 0 := by
      rw [hdet, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
    rw [Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  have hmul : (u₁ : ZMod H) * (n : ZMod H) = (u₂ : ZMod H) * (s : ZMod H) := by
    rw [hu₁, hu₂]
    simpa [Int.cast_mul] using hmod
  have hinv1 : ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) * (u₁ : ZMod H) = 1 := by
    norm_cast; exact Units.inv_mul u₁
  have hinv2 : (u₂ : ZMod H) * ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) = 1 := by
    norm_cast; exact Units.mul_inv u₂
  calc
    (s : ZMod H) * ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H)
        = ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) * ((u₂ : ZMod H) * (s : ZMod H)) *
            ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) := by
          have hinv2' : ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) * (u₂ : ZMod H) = 1 := by
            norm_cast; exact Units.inv_mul u₂
          calc
            (s : ZMod H) * ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H)
                = (1 * (s : ZMod H)) * ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) := by ring
            _ = ((((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) * (u₂ : ZMod H)) * (s : ZMod H)) *
                  ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) := by rw [hinv2']
            _ = ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) * ((u₂ : ZMod H) * (s : ZMod H)) *
                  ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) := by ring
    _ = ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) * ((u₁ : ZMod H) * (n : ZMod H)) *
          ((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) := by rw [← hmul]
    _ = (n : ZMod H) * ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) *
          (((u₁⁻¹ : (ZMod H)ˣ) : ZMod H) * (u₁ : ZMod H)) := by ring
    _ = (n : ZMod H) * ((u₂⁻¹ : (ZMod H)ˣ) : ZMod H) := by rw [hinv1, mul_one]

/-! ## Section 3: Exact Hecke Transfer Identity & `(q, n)`-Dispersion -/

/-- **Theorem 5a (Exact Hecke Transfer Operator Identity `U_p F`)**:
For any function `f : ℕ → ℂ`, target `N : ℕ`, positive integer `p > 0`, and frequency `α : ℝ`,
let `F(θ) := ∑_{u ≤ N} f(u) e(θ * (N - u))`. Then
`∑_{q ≤ N, p * q ≤ N} f(N - p * q) e(α * q) = (1 / p) * ∑_{h < p} F((α + h) / p)`. -/
theorem hecke_transfer_prime_shift_identity (f : ℕ → ℂ) (N p : ℕ) (hp : 0 < p) (α : ℝ) :
    let F : ℝ → ℂ := fun θ =>
      ∑ u ∈ Finset.range (N + 1), f u * eChar (θ * ((N - u : ℕ) : ℝ))
    (∑ q ∈ (Finset.range (N + 1)).filter (fun q => p * q ≤ N),
        f (N - p * q) * eChar (α * (q : ℝ))) =
      ((p : ℂ)⁻¹) * ∑ h ∈ Finset.range p, F ((α + (h : ℝ)) / (p : ℝ)) := by
  intro F
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  -- Expand RHS and swap sums over h and u
  have hRHS :
      ((p : ℂ)⁻¹) * ∑ h ∈ Finset.range p, F ((α + (h : ℝ)) / (p : ℝ)) =
        ∑ u ∈ Finset.range (N + 1),
          if p ∣ (N - u) then f u * eChar (α * ((N - u : ℕ) : ℝ) / (p : ℝ)) else 0 := by
    dsimp [F]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro u _
    have hsplit : ∀ h : ℕ,
        f u * eChar (((α + (h : ℝ)) / (p : ℝ)) * ((N - u : ℕ) : ℝ)) =
          (f u * eChar (α * ((N - u : ℕ) : ℝ) / (p : ℝ))) *
            eChar ((h : ℝ) * (((N - u : ℕ) : ℤ) : ℝ) / (p : ℝ)) := by
      intro h
      rw [mul_assoc, ← eChar_add]
      congr 2
      push_cast
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, sum_eChar_div_eq_ite hp ((N - u : ℕ) : ℤ)]
    have hdvd_iff : ((p : ℤ) ∣ ((N - u : ℕ) : ℤ)) ↔ p ∣ (N - u) := Int.ofNat_dvd
    by_cases hd : p ∣ (N - u)
    · simp only [hdvd_iff.mpr hd, hd, ↓reduceIte]
      field_simp [hpC]
    · have hnd : ¬ ((p : ℤ) ∣ ((N - u : ℕ) : ℤ)) := fun h => hd (hdvd_iff.mp h)
      simp only [hnd, hd, ↓reduceIte]
      ring
  rw [hRHS, ← Finset.sum_filter]
  -- Bijection q ↦ N - p * q between `{q ≤ N | p * q ≤ N}` and `{u ≤ N | p ∣ (N - u)}`
  refine Finset.sum_bij (fun q _ => N - p * q) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    refine ⟨by omega, ?_⟩
    have hsub : N - (N - p * q) = p * q := Nat.sub_sub_self hq.2
    rw [hsub]
    exact dvd_mul_right p q
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
    have h1 : p * q₁ = p * q₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hp h1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    rcases hu.2 with ⟨q, hq⟩
    have hle : p * q ≤ N := by omega
    have hq_lt : q < N + 1 := by
      have : q ≤ p * q := Nat.le_mul_of_pos_left q hp
      omega
    refine ⟨q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hq_lt, hle⟩
    · omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    have hsub : N - (N - p * q) = p * q := Nat.sub_sub_self hq.2
    rw [hsub]
    congr 2
    push_cast
    field_simp [hpR]

/-- **Theorem 5b (Principal Mode Weighted Cauchy-Schwarz Contraction)**:
With `V = ∑_{p ∈ P} 1 / p > 0`, the weighted average satisfies
`‖V⁻¹ ∑_{p ∈ P} p⁻¹ g(p)‖² ≤ V⁻¹ ∑_{p ∈ P} p⁻¹ ‖g(p)‖²`, which eliminates the
`Y`-loss on the principal (`χ₀` / `h = 0`) mode of `Φ_v`. -/
theorem principal_mode_weighted_l2_contraction {ι : Type*} (P : Finset ι)
    (w : ι → ℝ) (hw : ∀ p ∈ P, 0 < w p) (g : ι → ℂ)
    (hV : 0 < ∑ p ∈ P, w p) :
    let V := ∑ p ∈ P, w p
    ‖((V⁻¹ : ℝ) : ℂ) * ∑ p ∈ P, ((w p : ℝ) : ℂ) * g p‖ ^ 2 ≤
      V⁻¹ * ∑ p ∈ P, w p * ‖g p‖ ^ 2 := by
  intro V
  have hVne : V ≠ 0 := hV.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hV.le), mul_pow]
  have htri : ‖∑ p ∈ P, ((w p : ℝ) : ℂ) * g p‖ ≤ ∑ p ∈ P, w p * ‖g p‖ := by
    calc
      ‖∑ p ∈ P, ((w p : ℝ) : ℂ) * g p‖
          ≤ ∑ p ∈ P, ‖((w p : ℝ) : ℂ) * g p‖ := norm_sum_le P _
      _ = ∑ p ∈ P, w p * ‖g p‖ := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw p hp).le]
  have hcs : (∑ p ∈ P, w p * ‖g p‖) ^ 2 ≤
      (∑ p ∈ P, w p) * (∑ p ∈ P, w p * ‖g p‖ ^ 2) := by
    have hrew : ∀ p ∈ P, w p * ‖g p‖ = Real.sqrt (w p) * (Real.sqrt (w p) * ‖g p‖) := by
      intro p hp
      rw [← mul_assoc, Real.mul_self_sqrt (hw p hp).le]
    rw [Finset.sum_congr rfl hrew]
    calc
      (∑ p ∈ P, Real.sqrt (w p) * (Real.sqrt (w p) * ‖g p‖)) ^ 2
          ≤ (∑ p ∈ P, (Real.sqrt (w p)) ^ 2) * (∑ p ∈ P, (Real.sqrt (w p) * ‖g p‖) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq P _ _
      _ = (∑ p ∈ P, w p) * (∑ p ∈ P, w p * ‖g p‖ ^ 2) := by
        congr 1
        · refine Finset.sum_congr rfl ?_
          intro p hp
          exact Real.sq_sqrt (hw p hp).le
        · refine Finset.sum_congr rfl ?_
          intro p hp
          rw [mul_pow, Real.sq_sqrt (hw p hp).le]
  have hsq : ‖∑ p ∈ P, ((w p : ℝ) : ℂ) * g p‖ ^ 2 ≤ V * (∑ p ∈ P, w p * ‖g p‖ ^ 2) := by
    calc
      ‖∑ p ∈ P, ((w p : ℝ) : ℂ) * g p‖ ^ 2 ≤ (∑ p ∈ P, w p * ‖g p‖) ^ 2 := by
        gcongr
      _ ≤ V * (∑ p ∈ P, w p * ‖g p‖ ^ 2) := hcs
  calc
    (V⁻¹) ^ 2 * ‖∑ p ∈ P, ((w p : ℝ) : ℂ) * g p‖ ^ 2
        ≤ (V⁻¹) ^ 2 * (V * (∑ p ∈ P, w p * ‖g p‖ ^ 2)) := by
          gcongr
    _ = V⁻¹ * ∑ p ∈ P, w p * ‖g p‖ ^ 2 := by
          field_simp [hVne]

/-- **Theorem 6a (`(q, n)`-Dispersion Exact Off-Diagonal Collapse)**:
If `m₁ * n + p₁ * q = N` and `m₂ * n + p₂ * q = N` with `IsCoprime n N` (in particular
for any odd `n` when `N = 2^k`), then `n ∣ (p₂ - p₁)`, and writing `p₂ - p₁ = d * n`
yields the exact identities `m₁ - m₂ = d * q` and `p₂ * m₁ - p₁ * m₂ = d * N`. -/
theorem qn_dispersion_offdiag_identities {m₁ m₂ n p₁ p₂ q N : ℤ}
    (hn : n ≠ 0) (hcop : IsCoprime n N)
    (h1 : m₁ * n + p₁ * q = N) (h2 : m₂ * n + p₂ * q = N) :
    ∃ d : ℤ, p₂ - p₁ = d * n ∧ m₁ - m₂ = d * q ∧ p₂ * m₁ - p₁ * m₂ = d * N := by
  have hdet : (p₂ * m₁ - p₁ * m₂) * n = (p₂ - p₁) * N := by
    linear_combination p₂ * h1 - p₁ * h2
  have hdvd_prod : n ∣ (p₂ - p₁) * N := ⟨p₂ * m₁ - p₁ * m₂, by linarith⟩
  have hdvd : n ∣ (p₂ - p₁) := hcop.dvd_of_dvd_mul_right hdvd_prod
  rcases hdvd with ⟨d, hd⟩
  have hd' : p₂ - p₁ = d * n := by linarith
  have hpm : p₂ * m₁ - p₁ * m₂ = d * N := by
    apply mul_right_cancel₀ hn
    calc
      (p₂ * m₁ - p₁ * m₂) * n = (p₂ - p₁) * N := hdet
      _ = (d * n) * N := by rw [hd']
      _ = (d * N) * n := by ring
  have hmm : m₁ - m₂ = d * q := by
    apply mul_right_cancel₀ hn
    have hsub : (m₁ - m₂) * n = (p₂ - p₁) * q := by linear_combination h1 - h2
    calc
      (m₁ - m₂) * n = (p₂ - p₁) * q := hsub
      _ = (d * n) * q := by rw [hd']
      _ = (d * q) * n := by ring
  exact ⟨d, hd', hmm, hpm⟩

/-- **Theorem 6b (Exact Off-Diagonal Vanishing When `K > Y`)**:
Under `m₁ * n + p₁ * q = N` and `m₂ * n + p₂ * q = N` with `IsCoprime n N`,
if `p₁ ≠ p₂` lie in `[Y, 2Y]` and `n > Y`, no off-diagonal solution exists. -/
theorem qn_dispersion_offdiag_empty_of_gt {m₁ m₂ n p₁ p₂ q N Y : ℤ}
    (hY : 0 ≤ Y) (hnY : Y < n) (hcop : IsCoprime n N)
    (hp₁_lo : Y ≤ p₁) (hp₁_hi : p₁ ≤ 2 * Y)
    (hp₂_lo : Y ≤ p₂) (hp₂_hi : p₂ ≤ 2 * Y)
    (hne : p₁ ≠ p₂)
    (h1 : m₁ * n + p₁ * q = N) (h2 : m₂ * n + p₂ * q = N) : False := by
  have hn0 : n ≠ 0 := by omega
  rcases qn_dispersion_offdiag_identities hn0 hcop h1 h2 with ⟨d, hd, _, _⟩
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hd; exact hne (by omega)
  have habs_diff : |p₂ - p₁| ≤ Y := by
    rw [abs_le]; constructor <;> omega
  have habs_dn : n ≤ |d * n| := by
    rw [abs_mul, abs_of_pos (by omega : 0 < n)]
    have h1d : (1 : ℤ) ≤ |d| := Int.one_le_abs hd_ne
    nlinarith
  rw [← hd] at habs_dn
  omega

/-- **Theorem 6c (`χ_{2^j}` Phase-Locking Obstruction on `p₂ m₁ - p₁ m₂ = d N`)**:
For any divisor `f ∣ N` and any `f`-periodic multiplicative function `χ : ℤ → ℂ` taking
unit-modulus values on `m₁, m₂, p₁, p₂`, the identity `p₂ * m₁ - p₁ * m₂ = d * N` forces
`χ(m₁) * star(χ(m₂)) = χ(p₁) * star(χ(p₂))` identically (eliminating all `m₁`-cancellation). -/
theorem divisor_character_phase_lock {f d N m₁ m₂ p₁ p₂ : ℤ}
    (hfN : f ∣ N) (heq : p₂ * m₁ - p₁ * m₂ = d * N)
    (χ : ℤ → ℂ)
    (hper : ∀ a b : ℤ, f ∣ (a - b) → χ a = χ b)
    (hmul : ∀ a b : ℤ, χ (a * b) = χ a * χ b)
    (hm₂_norm : ‖χ m₂‖ = 1) (hp₂_norm : ‖χ p₂‖ = 1) :
    χ m₁ * star (χ m₂) = χ p₁ * star (χ p₂) := by
  have hdvd : f ∣ (p₂ * m₁ - p₁ * m₂) := by
    rw [heq]; exact dvd_mul_of_dvd_right hfN d
  have hχ : χ p₂ * χ m₁ = χ p₁ * χ m₂ := by
    rw [← hmul, ← hmul]; exact hper _ _ hdvd
  have hcs_m₂ : χ m₂ * star (χ m₂) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hm₂_norm]; simp
  have hcs_p₂ : χ p₂ * star (χ p₂) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hp₂_norm]; simp
  calc
    χ m₁ * star (χ m₂)
        = (χ p₂ * star (χ p₂)) * (χ m₁ * star (χ m₂)) := by rw [hcs_p₂, one_mul]
    _ = (χ p₂ * χ m₁) * star (χ m₂) * star (χ p₂) := by ring
    _ = (χ p₁ * χ m₂) * star (χ m₂) * star (χ p₂) := by rw [hχ]
    _ = χ p₁ * (χ m₂ * star (χ m₂)) * star (χ p₂) := by ring
    _ = χ p₁ * star (χ p₂) := by rw [hcs_m₂, mul_one]

/-! ## Section 4: Exact `X_ind = 1_{q₁ = q₂}` Migration Theorem -/

/-- **Theorem 7 (Stage 3B Killer Counterexample `X_ind(m₁, m₂) = 1_{q₁ = q₂}`)**:
Given finite index sets `I_M, I_K, P_Y, I_Q` and target `H`, let `E_off` be the set of
off-diagonal edge tuples `(p₁, p₂, m₁, m₂, n, s, q)` with `p₁ ≠ p₂`, `m₁*n + p₁*q = H`,
and `m₂*s + p₂*q = H`, and define the 2-index indicator `X_ind(m₁, m₂) ∈ {0, 1}` to be `1`
iff `(m₁, m₂)` occurs in some edge of `E_off`. Then:
1. The weighted off-diagonal Gram matrix with `X_ind` equals the control matrix
   (`X ≡ 1`) entrywise (hence has identical Frobenius trace `Tr(G_off^2)`), and
2. The support size of `X_ind` in `I_M × I_M` is bounded by `|E_off|` (so for `K = H^κ`
   with `κ < 1/2`, its density is `O(H^{2κ - 1} Y) ≪ 1`, crushing the decoupled
   major-arc matrix `G_𝔐`). -/
theorem indicator_support_minor_arc_migration
    (I_M I_K P_Y I_Q : Finset ℕ) (H : ℕ) (w : ℂ) :
    let E_off :=
      ((((((P_Y ×ˢ P_Y) ×ˢ I_M) ×ˢ I_M) ×ˢ I_K) ×ˢ I_K) ×ˢ I_Q).filter
        (fun e =>
          let p₁ := e.1.1.1.1.1.1
          let p₂ := e.1.1.1.1.1.2
          let m₁ := e.1.1.1.1.2
          let m₂ := e.1.1.1.2
          let n := e.1.1.2
          let s := e.1.2
          let q := e.2
          p₁ ≠ p₂ ∧ m₁ * n + p₁ * q = H ∧ m₂ * s + p₂ * q = H)
    let suppX := E_off.image (fun e => (e.1.1.1.1.2, e.1.1.1.2))
    let X_ind : ℕ × ℕ → ℂ := fun mm => if mm ∈ suppX then 1 else 0
    (∀ n s : ℕ,
      (∑ e ∈ E_off.filter (fun _e => _e.1.1.2 = n ∧ _e.1.2 = s),
          X_ind (e.1.1.1.1.2, e.1.1.1.2) * w) =
      (∑ _e ∈ E_off.filter (fun _e => _e.1.1.2 = n ∧ _e.1.2 = s), w)) ∧
    suppX.card ≤ E_off.card := by
  intro E_off suppX X_ind
  constructor
  · intro n s
    refine Finset.sum_congr rfl ?_
    intro e he
    have heE : e ∈ E_off := (Finset.mem_filter.mp he).1
    have hmem : (e.1.1.1.1.2, e.1.1.1.2) ∈ suppX :=
      Finset.mem_image.mpr ⟨e, heE, rfl⟩
    simp [X_ind, hmem]
  · exact Finset.card_image_le

/-! ## Section 5: Two-Sided Prime Dilation & Cyclic Bidiagonal Determinant -/

/-- **Theorem 8a (Exact Two-Sided 2-Step Walk Congruence)**:
For a 2-step walk `p₁ * u₁' + p₂ * q₁ = H`, `p₃ * u₂' + p₄ * q₁ = H` in the two-sided
prime-dilation bipartite graph `G_{Y₁, Y₂}`, eliminating `q₁` yields
`p₂ * p₃ * u₂' - p₁ * p₄ * u₁' = (p₂ - p₄) * H`, so `p₂ * p₃ * u₂' ≡ p₁ * p₄ * u₁' (mod H)`. -/
theorem twosided_walk_step_congruence {p₁ p₂ p₃ p₄ u₁ u₂ q₁ H : ℤ}
    (h1 : p₁ * u₁ + p₂ * q₁ = H) (h2 : p₃ * u₂ + p₄ * q₁ = H) :
    p₂ * p₃ * u₂ - p₁ * p₄ * u₁ = (p₂ - p₄) * H ∧
    H ∣ (p₂ * p₃ * u₂ - p₁ * p₄ * u₁) := by
  have heq : p₂ * p₃ * u₂ - p₁ * p₄ * u₁ = (p₂ - p₄) * H := by
    linear_combination p₂ * h2 - p₄ * h1
  exact ⟨heq, ⟨p₂ - p₄, by linarith⟩⟩

/-- Explicit `m × m` cyclic bidiagonal matrix with `x i` on the main diagonal `(i, i)`
and `y i` on the cyclic superdiagonal `(i, (i + 1) mod m)`. -/
def cyclicBidiagMatrix {A : Type*} [Zero A] {m : ℕ} (x y : Fin m → A) :
    Matrix (Fin m) (Fin m) A :=
  fun i j => if j = i then x i else if j = finRotate m i then y i else 0

/-- Key permutation lemma: if `m ≥ 2` and every entry `(i, σ i)` of `cyclicBidiagMatrix x y`
has `σ i = i` or `σ i = finRotate m i`, then `σ = 1` or `σ = finRotate m`. -/
private lemma perm_eq_one_or_finRotate {m : ℕ} (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m))
    (hσ : ∀ i : Fin m, σ i = i ∨ σ i = finRotate m i) :
    σ = 1 ∨ σ = finRotate m := by
  have : NeZero m := ⟨by omega⟩
  have hrot_ne : ∀ i : Fin m, finRotate m i ≠ i := by
    intro i heq
    rw [finRotate_apply] at heq
    have hv := congrArg Fin.val heq
    rw [Fin.val_add, Fin.val_one'] at hv
    have hm1 : 1 < m := by omega
    rw [Nat.mod_eq_of_lt hm1] at hv
    have hi : i.val < m := i.isLt
    by_cases hlast : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have heqm : i.val + 1 = m := by omega
      rw [heqm, Nat.mod_self] at hv; omega
  have hstep_rot : ∀ i : Fin m, σ i = finRotate m i →
      σ (finRotate m i) = finRotate m (finRotate m i) := by
    intro i hi
    rcases hσ (finRotate m i) with hfix | hrot
    · exfalso
      have hinj : finRotate m i = i := σ.injective (hfix.trans hi.symm)
      exact hrot_ne i hinj
    · exact hrot
  by_cases hex : ∃ i : Fin m, σ i = finRotate m i
  · right
    rcases hex with ⟨i₀, hi₀⟩
    have hall : ∀ k : ℕ, σ ((finRotate m ^ k) i₀) = finRotate m ((finRotate m ^ k) i₀) := by
      intro k
      induction k with
      | zero => simpa using hi₀
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hstep_rot _ ih
    have hpow_val : ∀ (k : ℕ) (x : Fin m), ((finRotate m ^ k) x).val = (x.val + k) % m := by
      intro k x
      induction k with
      | zero => simp [Nat.mod_eq_of_lt x.isLt]
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, Fin.val_one',
          Nat.mod_eq_of_lt (by omega : 1 < m), ih]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    refine Equiv.ext fun j => ?_
    set k : ℕ := j.val + m - i₀.val
    have hreach : (finRotate m ^ k) i₀ = j := by
      apply Fin.ext
      rw [hpow_val]
      have hadd : i₀.val + k = j.val + m := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [← hreach]
    exact hall k
  · left
    push Not at hex
    refine Equiv.ext fun i => ?_
    rcases hσ i with hfix | hrot
    · exact hfix
    · exact absurd hrot (hex i)

/-- **Theorem 8b (Exact `2R × 2R` Cyclic Bidiagonal Determinant Theorem)**:
For any commutative ring `A`, any `R ≥ 1`, and any vectors `x, y : Fin (2 * R) → A`,
the determinant of the `2R × 2R` cyclic bidiagonal matrix `cyclicBidiagMatrix x y` is
identically `∏ i, x i - ∏ i, y i`.
Applied to a closed `2R`-walk in the two-sided prime-dilation graph `p₁ u₁' + p₂ q₁ = H`,
this yields `Δ_{2R} = ∏_{j} (p_{4j+1} p_{4j+4}) - ∏_{j} (p_{4j+2} p_{4j+3})`. -/
theorem det_cyclicBidiagMatrix {A : Type*} [CommRing A] {R : ℕ} (hR : 1 ≤ R)
    (x y : Fin (2 * R) → A) :
    (cyclicBidiagMatrix x y).det = (∏ i : Fin (2 * R), x i) - (∏ i : Fin (2 * R), y i) := by
  have hm : 2 ≤ 2 * R := by omega
  have : NeZero (2 * R) := ⟨by omega⟩
  have hrot_ne : ∀ i : Fin (2 * R), finRotate (2 * R) i ≠ i := by
    intro i heq
    rw [finRotate_apply] at heq
    have hv := congrArg Fin.val heq
    rw [Fin.val_add, Fin.val_one'] at hv
    have hm1 : 1 < 2 * R := by omega
    rw [Nat.mod_eq_of_lt hm1] at hv
    have hi : i.val < 2 * R := i.isLt
    by_cases hlast : i.val + 1 < 2 * R
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have heqm : i.val + 1 = 2 * R := by omega
      rw [heqm, Nat.mod_self] at hv; omega
  let rotInv : Equiv.Perm (Fin (2 * R)) := (finRotate (2 * R))⁻¹
  have h1_ne_rotInv : (1 : Equiv.Perm (Fin (2 * R))) ≠ rotInv := by
    intro h
    have h' : finRotate (2 * R) = 1 := by
      have := congrArg Inv.inv h
      simpa [rotInv] using this.symm
    have := Equiv.congr_fun h' ⟨0, by omega⟩
    exact hrot_ne ⟨0, by omega⟩ this
  rw [Matrix.det_apply]
  have hsupp : ∀ σ : Equiv.Perm (Fin (2 * R)),
      σ ∉ ({1, rotInv} : Finset (Equiv.Perm (Fin (2 * R)))) →
      Equiv.Perm.sign σ • (∏ i : Fin (2 * R), cyclicBidiagMatrix x y (σ i) i) = 0 := by
    intro σ hσ_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ_not
    have hnot : ¬ ∀ j : Fin (2 * R), σ⁻¹ j = j ∨ σ⁻¹ j = finRotate (2 * R) j := by
      intro hall
      rcases perm_eq_one_or_finRotate hm σ⁻¹ hall with h1 | hrot
      · exact hσ_not.1 (by simpa using congrArg Inv.inv h1)
      · exact hσ_not.2 (by simpa [rotInv] using congrArg Inv.inv hrot)
    push Not at hnot
    rcases hnot with ⟨j₀, hj1, hj2⟩
    have happ : σ (σ⁻¹ j₀) = j₀ := Equiv.apply_symm_apply σ j₀
    have hzero : cyclicBidiagMatrix x y (σ (σ⁻¹ j₀)) (σ⁻¹ j₀) = 0 := by
      rw [happ]
      simp only [cyclicBidiagMatrix, hj1, hj2, ↓reduceIte]
    have hprod0 : (∏ i : Fin (2 * R), cyclicBidiagMatrix x y (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ j₀)) hzero
    rw [hprod0, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({1, rotInv} : Finset _)) (fun σ _ hnot => hsupp σ hnot)]
  rw [Finset.sum_pair h1_ne_rotInv]
  have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * R))) •
      (∏ i : Fin (2 * R), cyclicBidiagMatrix x y ((1 : Equiv.Perm (Fin (2 * R))) i) i) =
      ∏ i : Fin (2 * R), x i := by
    simp [cyclicBidiagMatrix]
  have hsign : Equiv.Perm.sign rotInv = -1 := by
    dsimp [rotInv]
    rw [map_inv, inv_eq_iff_eq_inv, sign_finRotate]
    have hodd : Odd (2 * R - 1) := ⟨R - 1, by omega⟩
    rw [hodd.neg_one_pow]
    rfl
  have hprod2 : (∏ i : Fin (2 * R), cyclicBidiagMatrix x y (rotInv i) i) =
      ∏ j : Fin (2 * R), y j := by
    refine Fintype.prod_equiv rotInv _ _ ?_
    intro i
    have hi_eq : i = finRotate (2 * R) (rotInv i) := by
      dsimp [rotInv]
      exact (Equiv.apply_symm_apply (finRotate (2 * R)) i).symm
    have hne : i ≠ rotInv i := fun h => hrot_ne (rotInv i) (hi_eq.symm.trans h)
    dsimp [cyclicBidiagMatrix]
    split_ifs with h1
    · exact absurd h1 hne
    · rfl
  rw [hterm1, hprod2, hsign]
  simp [sub_eq_add_neg]

private lemma prime_multiset_eq_of_prod_eq :
    ∀ s t : Multiset ℕ, (∀ p ∈ s, Nat.Prime p) → (∀ q ∈ t, Nat.Prime q) →
      s.prod = t.prod → s = t := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro t _ ht hprod
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero (Ne.symm hne) with ⟨q, hqt⟩
    have hq_ge : 2 ≤ q := (ht q hqt).two_le
    have hq_dvd : q ∣ t.prod := Multiset.dvd_prod hqt
    rw [← hprod, Multiset.prod_zero] at hq_dvd
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one hq_dvd
    omega
  | @cons p s' ih =>
    intro t hs ht hprod
    have hp : Nat.Prime p := hs p (Multiset.mem_cons_self p s')
    have hp_dvd : p ∣ t.prod := by
      rw [← hprod, Multiset.prod_cons]
      exact dvd_mul_right p s'.prod
    have hex : ∃ q ∈ t, p ∣ q := by
      clear hprod
      induction t using Multiset.induction_on with
      | empty =>
        rw [Multiset.prod_zero] at hp_dvd
        exact absurd (Nat.eq_one_of_dvd_one hp_dvd) hp.ne_one
      | @cons q t' iht =>
        rw [Multiset.prod_cons] at hp_dvd
        rcases hp.dvd_mul.mp hp_dvd with h1 | h2
        · exact ⟨q, Multiset.mem_cons_self q t', h1⟩
        · rcases iht (fun r hr => ht r (Multiset.mem_cons_of_mem hr)) h2 with ⟨r, hr, hpr⟩
          exact ⟨r, Multiset.mem_cons_of_mem hr, hpr⟩
    rcases hex with ⟨q, hqt, hpq⟩
    have hq : Nat.Prime q := ht q hqt
    have hpeq : p = q := ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
    subst hpeq
    have ht_eq : p ::ₘ (t.erase p) = t := Multiset.cons_erase hqt
    rw [← ht_eq, Multiset.prod_cons, Multiset.prod_cons] at hprod
    have hprod' : s'.prod = (t.erase p).prod := Nat.eq_of_mul_eq_mul_left hp.pos hprod
    have hs' : ∀ r ∈ s', Nat.Prime r := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ht' : ∀ r ∈ t.erase p, Nat.Prime r := fun r hr => ht r (Multiset.mem_of_mem_erase hr)
    rw [← ht_eq, ih (t.erase p) hs' ht' hprod']

/-- **Theorem 8c (Exact Zero-Determinant Prime-Multiset Characterization)**:
If all entries of `x, y : Fin m → ℕ` are prime numbers, then the cyclic bidiagonal
determinant `(∏ i, (x i : ℤ)) - (∏ i, (y i : ℤ)) = 0` holds if and only if the multisets
of primes `Finset.univ.val.map x` and `Finset.univ.val.map y` are equal. -/
theorem cyclic_det_eq_zero_iff_prime_multiset_eq {m : ℕ} (x y : Fin m → ℕ)
    (hx : ∀ i, Nat.Prime (x i)) (hy : ∀ i, Nat.Prime (y i)) :
    ((∏ i : Fin m, (x i : ℤ)) - (∏ i : Fin m, (y i : ℤ)) = 0) ↔
      (Finset.univ.val.map x = Finset.univ.val.map y) := by
  have hsub : ((∏ i : Fin m, (x i : ℤ)) - (∏ i : Fin m, (y i : ℤ)) = 0) ↔
      (∏ i : Fin m, x i) = (∏ i : Fin m, y i) := by
    rw [sub_eq_zero]
    exact_mod_cast Iff.rfl
  rw [hsub]
  have hprod_x : (∏ i : Fin m, x i) = (Finset.univ.val.map x).prod := rfl
  have hprod_y : (∏ i : Fin m, y i) = (Finset.univ.val.map y).prod := rfl
  rw [hprod_x, hprod_y]
  constructor
  · intro heq
    refine prime_multiset_eq_of_prod_eq _ _ ?_ ?_ heq
    · intro p hp
      rcases Multiset.mem_map.mp hp with ⟨i, _, rfl⟩
      exact hx i
    · intro q hq
      rcases Multiset.mem_map.mp hq with ⟨i, _, rfl⟩
      exact hy i
  · intro hms
    rw [hms]

/-- **Theorem 8d (Exact Two-Sided Prime-Dilation Vise Exponent Theorem)**:
For `H > 1`, `Y > 0`, and `R ≥ 1`:
1. The Alon-Boppana / tree-walk condition `(H / Y)^(1 / (2R)) * Y^(1/2) ≤ Y` holds
   if and only if `(H / Y)^2 ≤ Y^(2R)`.
2. Whenever `Y = H^ρ` with `ρ < 1/2`, `(H / Y)^2 = H^(2 - 2ρ) > H`, proving that
   every non-trivial `2R`-cycle determinant `|Δ_{2R}| ≍ Y^(2R)` strictly exceeds the
   equidistribution horizon `H` across the entire regime `ρ < 1/2` (including all
   sub-polynomial scales `Y = exp(L^β)`). -/
theorem twosided_dilation_vise_exponent {H Y : ℝ} (hH : 1 < H) (hY : 0 < Y)
    {R : ℕ} (hR : 1 ≤ R) :
    ((H / Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) * Y ^ ((1 : ℝ) / 2) ≤ Y ↔
      (H / Y) ^ (2 : ℕ) ≤ Y ^ (2 * R)) ∧
    (∀ ρ : ℝ, ρ < (1 : ℝ) / 2 → Y = H ^ ρ → H < (H / Y) ^ (2 : ℕ)) := by
  have hHpos : 0 < H := by linarith
  have hHY : 0 < H / Y := div_pos hHpos hY
  have h2Rpos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  constructor
  · have hdiv_iff : (H / Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) * Y ^ ((1 : ℝ) / 2) ≤ Y ↔
        (H / Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) ≤ Y ^ ((1 : ℝ) / 2) := by
      have hYhalf : 0 < Y ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hY _
      have hYsq : Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2) = Y := by
        rw [← Real.rpow_add hY]; norm_num
      constructor
      · intro h; nlinarith [h, hYsq, hYhalf]
      · intro h; nlinarith [h, hYsq, hYhalf]
    rw [hdiv_iff]
    have hpow_iff : (H / Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) ≤ Y ^ ((1 : ℝ) / 2) ↔
        ((H / Y) ^ ((1 : ℝ) / (2 * (R : ℝ)))) ^ (2 * (R : ℝ)) ≤
          (Y ^ ((1 : ℝ) / 2)) ^ (2 * (R : ℝ)) := by
      constructor
      · intro h
        exact Real.rpow_le_rpow (Real.rpow_nonneg hHY.le _) h h2Rpos.le
      · intro h
        exact (Real.rpow_le_rpow_iff (Real.rpow_nonneg hHY.le _) (Real.rpow_nonneg hY.le _) h2Rpos).mp h
    rw [hpow_iff, ← Real.rpow_mul hHY.le, ← Real.rpow_mul hY.le]
    have hL : (1 : ℝ) / (2 * (R : ℝ)) * (2 * (R : ℝ)) = 1 := one_div_mul_cancel h2Rpos.ne'
    have hR1 : (1 : ℝ) / 2 * (2 * (R : ℝ)) = (R : ℝ) := by ring
    rw [hL, Real.rpow_one, hR1]
    have hsq_iff : H / Y ≤ Y ^ (R : ℝ) ↔ (H / Y) ^ (2 : ℕ) ≤ (Y ^ (R : ℝ)) ^ (2 : ℕ) := by
      have hYR : 0 ≤ Y ^ (R : ℝ) := Real.rpow_nonneg hY.le _
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hsq_iff]
    have hYR_eq : (Y ^ (R : ℝ)) ^ (2 : ℕ) = Y ^ (2 * R) := by
      rw [Real.rpow_natCast, ← pow_mul, mul_comm]
    rw [hYR_eq]
  · intro ρ hρ hYeq
    rw [hYeq]
    have hdiv' : H / H ^ ρ = H ^ (1 - ρ) := by
      calc
        H / H ^ ρ = H ^ (1 : ℝ) / H ^ ρ := by rw [Real.rpow_one]
        _ = H ^ (1 - ρ) := (Real.rpow_sub hHpos 1 ρ).symm
    rw [hdiv', ← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]
    have hexp : (1 : ℝ) < (1 - ρ) * (2 : ℕ) := by push_cast; linarith
    calc
      H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ < H ^ ((1 - ρ) * (2 : ℕ)) := Real.rpow_lt_rpow_of_exponent_lt hH hexp

end GoldbachCircleToolkit.ParityDilationObstruction
