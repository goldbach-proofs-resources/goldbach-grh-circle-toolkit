/-
Copyright (c) 2026 yxydw98. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Cayley Compression & Non-Moment Spectral Obstruction Kit

Pure-Mathlib Lean 4.36.0 formalization of the exact structural identities and
unconditional non-moment spectral obstructions governing additive-interval
compressions of multiplicative Cayley operators on `(ZMod H)ˣ`:

1. **Part I — Exact Mod-`H` Compression Identity & Crack 1 ↔ Crack 2 Unification**:
   - `mod_eq_exact_sum_of_lt_two_mul`: on `I = [1, H / Y_hi)`, `p₁ u + p₂ q ≡ 0 (mod H) ↔ p₁ u + p₂ q = H`.
   - `prime_diag_impossible_of_not_dvd`: if `¬ p ∣ H`, then `p u + p q ≠ H`.
   - `exact_compression_identity_on_interval`: `T_{Y,Y} = P_I M^{mod H} P_I = P_I M_off^{mod H} P_I` entrywise.
   - `cayley_offdiag_dirichlet_unification` & `compressed_quadratic_form_dirichlet_unification`:
     exact Dirichlet character diagonalization `μ_off(χ) = χ(-1) (‖P̂(χ)‖² - |P_Y|) / V²`
     unifying even-vs-odd `χ(-1)` cancellation with the prime-dilation quadratic form `⟨f_I, T_{Y,Y} f_I⟩`.

2. **Part II — Prime-Ratio vs. Triangle-Ratio Disjointness & Cayley Dual Parseval Wall**:
   - `prime_ratio_injOn_offDiag`: for `4 * Y ^ 2 ≤ H`, all `|P_Y|(|P_Y| - 1)` off-diagonal ratios
     `-(p₁ * p₂⁻¹) ∈ ZMod H` are distinct.
   - `prime_ratio_disjoint_triangle`: for `4 * Y ^ 2 ≤ H`, `{-(p₁ p₂⁻¹) : p₁ ≠ p₂ ∈ P_Y}` is
     completely disjoint from `{-(r₁ r₂⁻¹) : r₁ + r₂ ≤ 2 * Y}`.
   - `triangle_cayley_vanishes_on_interval`: every triangle pair `r₁ + r₂ ≤ 2 * Y` has
     `r₁ u + r₂ q ≢ 0 (mod H)` on `I × I`, yielding valid `I × I`-vanishing Cayley dual certificates.
   - `cayley_dual_parseval_wall`: exact Parseval lower bound forcing every triangle-supported
     Cayley dual `Z` to satisfy `(1/φ) ∑_χ ‖d(χ) - z(χ)‖² ≥ (P(P - 1) / V⁴) (1 - P(P - 1) / φ(H))²`
     (and `≥ (P(P - 1) / V⁴) (1 - P(P - 1) / φ(H))` strictly over `χ ≠ 1` when `z(1) = 0`).

3. **Part III — Exact UPF 4th-Moment Polynomial, Off-Diagonal PSD Split Wall & Fourier `ℓ¹` Obstruction**:
   - `prime_prod_eq_iff_multiset_eq`: unique prime factorization for `Fin m → ℕ` products.
   - `upf_moment_card_exact_1_2_3_4`: exact `Finset.induction_on` identities for prime-tuple counts
     `C₁ = P`, `C₂ = 2 P² - P`, `C₃ = 6 P³ - 9 P² + 4 P`, `C₄ = 24 P⁴ - 72 P³ + 82 P² - 33 P`.
   - `dirichlet_centered_fourth_moment_exact`:
     for `16 * Y ^ 4 ≤ H`, exact `∑_χ ‖P̂(χ)‖⁸ = φ(H) (24 P⁴ - 72 P³ + 82 P² - 33 P)` and
     `∑_χ (‖P̂(χ)‖² - P)⁴ = φ(H) (9 P⁴ - 42 P³ + 66 P² - 33 P) ≤ φ(H) · 9 P⁴`.
   - `sum_sq_cube_le_sum_sq_mul_sum_pow_four`: elementary Hölder `(∑ aᵢ²)³ ≤ (∑ aᵢ)² (∑ aᵢ⁴)`.
   - `offdiag_psd_split_holder_wall`: unconditional Hölder lower bound forcing BOTH positive and
     negative spectral halves `D_+, D_-` of `D = M_off_perp` to have trace average `≥ (1/6 - o(1)) P / V²`.
   - `full_even_odd_psd_trace_exact`: exact `P / (2 V²)` trace average for both full PSD halves
     `M_even` and `M_odd` whenever `4 * Y ≤ H`.
   - `dirichlet_fourier_l1_ge_pointwise`: `‖g x‖ ≤ ∑_χ ‖ĝ(χ)‖` for every unit `x ∈ (ZMod H)ˣ`.
-/

open scoped BigOperators
open Complex Real Finset

namespace GoldbachCircleToolkit.CayleyCompressionObstruction

/-! ## Helpers: Dirichlet Character Norm, Conjugation, Orthogonality & Parseval -/

private lemma complex_norm_sq_eq_mul_star (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma dirichlet_unit_norm_one {H : ℕ} [NeZero H]
    (χ : DirichletCharacter ℂ H) (u : (ZMod H)ˣ) :
    ‖χ (u : ZMod H)‖ = 1 := by
  have hpow : χ (u : ZMod H) ^ Fintype.card (ZMod H)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hn : ‖χ (u : ZMod H)‖ ^ Fintype.card (ZMod H)ˣ = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hn

private lemma dirichlet_unit_mul_star {H : ℕ} [NeZero H]
    (χ : DirichletCharacter ℂ H) (u : (ZMod H)ˣ) :
    χ (u : ZMod H) * star (χ (u : ZMod H)) = 1 := by
  rw [← complex_norm_sq_eq_mul_star, dirichlet_unit_norm_one χ u, one_pow, Complex.ofReal_one]

private lemma dirichlet_unit_star_eq_inv {H : ℕ} [NeZero H]
    (χ : DirichletCharacter ℂ H) (u : (ZMod H)ˣ) :
    star (χ (u : ZMod H)) = χ ((u⁻¹ : (ZMod H)ˣ) : ZMod H) := by
  have hmul : χ (u : ZMod H) * χ ((u⁻¹ : (ZMod H)ˣ) : ZMod H) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hne : χ (u : ZMod H) ≠ 0 := by
    intro h0; have := dirichlet_unit_norm_one χ u; rw [h0, norm_zero] at this; norm_num at this
  exact mul_left_cancel₀ hne ((dirichlet_unit_mul_star χ u).trans hmul.symm)

private lemma card_dirichlet_eq_totient (H : ℕ) [NeZero H] :
    (Fintype.card (DirichletCharacter ℂ H) : ℝ) = (Nat.totient H : ℝ) := by
  have hsum := DirichletCharacter.sum_characters_eq (R := ℂ) (n := H) (1 : (ZMod H)ˣ)
  simp only [Units.val_one, map_one, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hnat : Fintype.card (DirichletCharacter ℂ H) = Nat.totient H := Nat.cast_injective hsum
  exact_mod_cast hnat

private lemma sum_dirichlet_unit_mul_star_eq {H : ℕ} [NeZero H] (u v : (ZMod H)ˣ) :
    (∑ χ : DirichletCharacter ℂ H, χ (u : ZMod H) * star (χ (v : ZMod H))) =
      if u = v then (Nat.totient H : ℂ) else 0 := by
  have hterm : ∀ χ : DirichletCharacter ℂ H,
      χ (u : ZMod H) * star (χ (v : ZMod H)) =
        χ ((u : ZMod H) * ((v⁻¹ : (ZMod H)ˣ) : ZMod H)) := by
    intro χ
    rw [dirichlet_unit_star_eq_inv χ v, ← map_mul]
  simp_rw [hterm]
  have hsum := DirichletCharacter.sum_characters_eq (R := ℂ) (n := H)
    ((u : ZMod H) * ((v⁻¹ : (ZMod H)ˣ) : ZMod H))
  have hiff : ((u : ZMod H) * ((v⁻¹ : (ZMod H)ˣ) : ZMod H) = 1) ↔ u = v := by
    rw [← Units.val_mul, ← Units.val_one, Units.val_inj, mul_inv_eq_one]
  rw [hsum]
  simp only [hiff]

private lemma sum_dirichlet_mul_star_eq {H : ℕ} [NeZero H] (x y : ℕ)
    (hx : Nat.Coprime x H) (hy : Nat.Coprime y H) :
    (∑ χ : DirichletCharacter ℂ H, χ (x : ZMod H) * star (χ (y : ZMod H))) =
      if ((x : ZMod H) = (y : ZMod H)) then (Nat.totient H : ℂ) else 0 := by
  let ux : (ZMod H)ˣ := ZMod.unitOfCoprime x hx
  let uy : (ZMod H)ˣ := ZMod.unitOfCoprime y hy
  have hux : ((ux : ZMod H)) = (x : ZMod H) := ZMod.coe_unitOfCoprime x hx
  have huy : ((uy : ZMod H)) = (y : ZMod H) := ZMod.coe_unitOfCoprime y hy
  have heq : (ux = uy) ↔ ((x : ZMod H) = (y : ZMod H)) := by
    rw [Units.ext_iff, hux, huy]
  have hsum := sum_dirichlet_unit_mul_star_eq ux uy
  rw [hux, huy] at hsum
  simpa only [heq] using hsum

private lemma dirichlet_parseval_units {H : ℕ} [NeZero H] (a : (ZMod H)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ H, ‖∑ g : (ZMod H)ˣ, a g * χ (g : ZMod H)‖ ^ 2) =
      (Nat.totient H : ℝ) * ∑ g : (ZMod H)ˣ, ‖a g‖ ^ 2 := by
  have hC : ((∑ χ : DirichletCharacter ℂ H,
        ‖∑ g : (ZMod H)ˣ, a g * χ (g : ZMod H)‖ ^ 2 : ℝ) : ℂ) =
      (((Nat.totient H : ℝ) * ∑ g : (ZMod H)ˣ, ‖a g‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hexp : ∀ χ : DirichletCharacter ℂ H,
        ((‖∑ g : (ZMod H)ˣ, a g * χ (g : ZMod H)‖ : ℂ) ^ 2) =
          ∑ g : (ZMod H)ˣ, ∑ h : (ZMod H)ˣ,
            a g * star (a h) * (χ (g : ZMod H) * star (χ (h : ZMod H))) := by
      intro χ
      rw [← Complex.ofReal_pow, complex_norm_sq_eq_mul_star, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [star_mul']; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ g : (ZMod H)ˣ,
        (∑ χ : DirichletCharacter ℂ H, ∑ h : (ZMod H)ˣ,
            a g * star (a h) * (χ (g : ZMod H) * star (χ (h : ZMod H)))) =
          (Nat.totient H : ℂ) * ((‖a g‖ ^ 2 : ℝ) : ℂ) := by
      intro g
      rw [Finset.sum_comm]
      have hinner : ∀ h : (ZMod H)ˣ,
          (∑ χ : DirichletCharacter ℂ H,
              a g * star (a h) * (χ (g : ZMod H) * star (χ (h : ZMod H)))) =
            a g * star (a h) * (if g = h then (Nat.totient H : ℂ) else 0) := by
        intro h
        rw [← Finset.mul_sum, sum_dirichlet_unit_mul_star_eq]
      simp_rw [hinner]
      rw [Finset.sum_eq_single g]
      · simp only [↓reduceIte]
        rw [← complex_norm_sq_eq_mul_star, mul_comm]
      · intro h _ hne; simp only [hne.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ g) hnot
    simp_rw [hswap, ← Finset.mul_sum, Complex.ofReal_pow]
  exact Complex.ofReal_injective hC

private lemma dirichlet_neg_one_mul_coprime {H : ℕ} [NeZero H] (x y : ℕ)
    (hx : Nat.Coprime x H) (hy : Nat.Coprime y H) :
    (∑ χ : DirichletCharacter ℂ H,
        χ (-1 : ZMod H) * (χ (x : ZMod H) * star (χ (y : ZMod H)))) =
      if ((x + y : ℕ) : ZMod H) = 0 then (Nat.totient H : ℂ) else 0 := by
  let ux : (ZMod H)ˣ := ZMod.unitOfCoprime x hx
  let uy : (ZMod H)ˣ := ZMod.unitOfCoprime y hy
  have hux : ((ux : ZMod H)) = (x : ZMod H) := ZMod.coe_unitOfCoprime x hx
  have huy : ((uy : ZMod H)) = (y : ZMod H) := ZMod.coe_unitOfCoprime y hy
  have hneg : ∀ χ : DirichletCharacter ℂ H,
      χ (-1 : ZMod H) * (χ (x : ZMod H) * star (χ (y : ZMod H))) =
        χ (((-ux : (ZMod H)ˣ) : ZMod H)) * star (χ (uy : ZMod H)) := by
    intro χ
    rw [Units.val_neg, hux, huy, ← mul_assoc, ← map_mul, neg_one_mul]
  simp_rw [hneg]
  rw [sum_dirichlet_unit_mul_star_eq (-ux) uy]
  have hiff : (-ux = uy) ↔ ((x + y : ℕ) : ZMod H) = 0 := by
    rw [Units.ext_iff, Units.val_neg, hux, huy, Nat.cast_add, neg_eq_iff_add_eq_zero, add_comm]
  by_cases h : ((x + y : ℕ) : ZMod H) = 0
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · have hne : -ux ≠ uy := fun hc => h (hiff.mp hc)
    simp only [h, hne, ↓reduceIte]

/-! ## Part I: Exact Mod-`H` Compression Identity & Crack 1 ↔ Crack 2 Unification -/

/-- **Theorem 1.1a (No Wrap-Around on `I = [1, H / Y_hi)`)**:
For positive integers `p₁, p₂ ≤ Y_hi` and `u, q` satisfying `Y_hi * u < H` and `Y_hi * q < H`,
we have `0 < p₁ * u + p₂ * q < 2 * H`, so `p₁ * u + p₂ * q ≡ 0 (mod H)` holds if and only if
the exact integer equation `p₁ * u + p₂ * q = H` holds. -/
theorem mod_eq_exact_sum_of_lt_two_mul {p₁ p₂ u q H Y_hi : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hu : 0 < u) (hq : 0 < q)
    (hp₁_le : p₁ ≤ Y_hi) (hp₂_le : p₂ ≤ Y_hi)
    (hu_lt : Y_hi * u < H) (hq_lt : Y_hi * q < H) :
    ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 ↔ p₁ * u + p₂ * q = H := by
  rw [ZMod.natCast_eq_zero_iff]
  have hpos : 0 < p₁ * u + p₂ * q := by positivity
  have hlt1 : p₁ * u < H := lt_of_le_of_lt (Nat.mul_le_mul_right u hp₁_le) hu_lt
  have hlt2 : p₂ * q < H := lt_of_le_of_lt (Nat.mul_le_mul_right q hp₂_le) hq_lt
  have hlt : p₁ * u + p₂ * q < 2 * H := by omega
  constructor
  · rintro ⟨k, hk⟩
    have hk1 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
    have hk2 : k < 2 := by nlinarith
    have hkeq : k = 1 := by omega
    rw [hkeq, mul_one] at hk
    exact hk
  · intro heq; rw [heq]

/-- **Theorem 1.1b (Diagonal Vanishing)**:
If `¬ p ∣ H`, then no pair `(u, q)` satisfies `p * u + p * q = H`. -/
theorem prime_diag_impossible_of_not_dvd {p u q H : ℕ} (hndvd : ¬ p ∣ H) :
    p * u + p * q ≠ H := by
  intro heq
  apply hndvd
  exact ⟨u + q, by linarith⟩

/-- **Theorem 1.1 (Exact Mod-`H` Compression Identity `T_{Y,Y} = P_I M^{mod H} P_I = P_I M_off^{mod H} P_I`)**:
On the compressed interval `I ⊂ [1, H / Y_hi)` with prime set `P_Y ⊂ [1, Y_hi]` coprime to `H`,
the exact integer dilation kernel `p₁ u + p₂ q = H` agrees entrywise identically with both the
full and off-diagonal (`p₁ ≠ p₂`) multiplicative Cayley kernels modulo `H`. -/
theorem exact_compression_identity_on_interval {H Y_hi : ℕ}
    (P_Y I : Finset ℕ)
    (hP : ∀ p ∈ P_Y, 0 < p ∧ p ≤ Y_hi ∧ ¬ p ∣ H)
    (hI : ∀ u ∈ I, 0 < u ∧ Y_hi * u < H)
    {u q : ℕ} (hu : u ∈ I) (hq : q ∈ I) (w : ℂ) :
    (∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y, if p₁ * u + p₂ * q = H then w else 0) =
      (∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
        if ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then w else 0) ∧
    (∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y, if p₁ * u + p₂ * q = H then w else 0) =
      (∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
        if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then w else 0) := by
  obtain ⟨hu_pos, hu_lt⟩ := hI u hu
  obtain ⟨hq_pos, hq_lt⟩ := hI q hq
  constructor
  · refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
    obtain ⟨hp₁_pos, hp₁_le, _⟩ := hP p₁ hp₁
    obtain ⟨hp₂_pos, hp₂_le, _⟩ := hP p₂ hp₂
    have hiff := mod_eq_exact_sum_of_lt_two_mul hp₁_pos hp₂_pos hu_pos hq_pos
      hp₁_le hp₂_le hu_lt hq_lt
    simp_rw [hiff]
  · refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
    obtain ⟨hp₁_pos, hp₁_le, hp₁_ndvd⟩ := hP p₁ hp₁
    obtain ⟨hp₂_pos, hp₂_le, _⟩ := hP p₂ hp₂
    have hiff := mod_eq_exact_sum_of_lt_two_mul hp₁_pos hp₂_pos hu_pos hq_pos
      hp₁_le hp₂_le hu_lt hq_lt
    simp_rw [hiff]
    by_cases h : p₁ * u + p₂ * q = H
    · have hne : p₁ ≠ p₂ := by
        intro heq; subst heq; exact prime_diag_impossible_of_not_dvd hp₁_ndvd h
      simp only [h, and_true, ↓reduceIte]
      split_ifs
      rfl
    · simp only [h, and_false, ↓reduceIte]

/-- **Theorem 1.2a (Off-Diagonal Multiplicative Cayley Character Unification)**:
For any coprime sets `P_Y, I` and any complex weight `f : ℕ → ℂ`, the weighted character sum
with off-diagonal Cayley eigenvalues `χ(-1) (‖P̂(χ)‖² - |P_Y|)` equals `φ(H)` times the
off-diagonal mod-`H` bilinear form over `p₁ ≠ p₂ ∈ P_Y`, `u, q ∈ I`. -/
theorem cayley_offdiag_dirichlet_unification {H : ℕ} [NeZero H]
    (P_Y I : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Coprime p H)
    (hI : ∀ u ∈ I, Nat.Coprime u H)
    (f : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ H,
        χ (-1 : ZMod H) *
          ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - (P_Y.card : ℝ) : ℝ) : ℂ)) *
            ((‖∑ u ∈ I, f u * χ (u : ZMod H)‖ ^ 2 : ℝ) : ℂ))) =
      (Nat.totient H : ℂ) *
        ∑ u ∈ I, ∑ q ∈ I, f u * star (f q) *
          ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
            if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (1 : ℂ) else 0 := by
  have hP_exp : ∀ χ : DirichletCharacter ℂ H,
      (((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - (P_Y.card : ℝ) : ℝ) : ℂ)) =
        ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
          if p₁ ≠ p₂ then χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H)) else 0 := by
    intro χ
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, complex_norm_sq_eq_mul_star, star_sum,
      Finset.sum_mul]
    have hdiag : (∑ p₁ ∈ P_Y, χ (p₁ : ZMod H) * star (χ (p₁ : ZMod H))) = (P_Y.card : ℂ) := by
      have h1 : ∀ p ∈ P_Y, χ (p : ZMod H) * star (χ (p : ZMod H)) = 1 := fun p hp => by
        rw [← ZMod.coe_unitOfCoprime p (hP p hp)]
        exact dirichlet_unit_mul_star χ (ZMod.unitOfCoprime p (hP p hp))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hdiag]
    have hsplit : ∀ p₁ ∈ P_Y,
        χ (p₁ : ZMod H) * ∑ p₂ ∈ P_Y, star (χ (p₂ : ZMod H)) =
          (∑ p₂ ∈ P_Y, if p₁ ≠ p₂ then χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H)) else 0) +
            χ (p₁ : ZMod H) * star (χ (p₁ : ZMod H)) := by
      intro p₁ hp₁
      rw [Finset.mul_sum]
      have := Finset.sum_filter_add_sum_filter_not P_Y (fun p₂ => p₁ ≠ p₂)
        (fun p₂ => χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H)))
      rw [← this, Finset.sum_filter]
      congr 1
      have hflt : P_Y.filter (fun p₂ => ¬ p₁ ≠ p₂) = {p₁} := by
        ext p₂; simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
        exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hp₁, h.symm⟩⟩
      rw [hflt, Finset.sum_singleton]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_sub_cancel_right]
  have hf_exp : ∀ χ : DirichletCharacter ℂ H,
      ((‖∑ u ∈ I, f u * χ (u : ZMod H)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ I, ∑ q ∈ I, f u * star (f q) * (χ (u : ZMod H) * star (χ (q : ZMod H))) := by
    intro χ
    rw [complex_norm_sq_eq_mul_star, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul']; ring
  simp_rw [hP_exp, hf_exp]
  have hstep1 : ∀ χ : DirichletCharacter ℂ H,
      χ (-1 : ZMod H) *
        ((∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
            if p₁ ≠ p₂ then χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H)) else 0) *
         (∑ u ∈ I, ∑ q ∈ I, f u * star (f q) * (χ (u : ZMod H) * star (χ (q : ZMod H))))) =
      ∑ u ∈ I, ∑ q ∈ I, ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
        f u * star (f q) *
          if p₁ ≠ p₂ then
            χ (-1 : ZMod H) * (χ ((p₁ * u : ℕ) : ZMod H) * star (χ ((p₂ * q : ℕ) : ZMod H)))
          else 0 := by
    intro χ
    rw [mul_comm (∑ p₁ ∈ P_Y, _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    split_ifs
    · push_cast; rw [map_mul, map_mul, star_mul']; ring
    · ring
  simp_rw [hstep1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  have hinner_u :
      (∑ p₁ ∈ P_Y, ∑ χ : DirichletCharacter ℂ H, ∑ p₂ ∈ P_Y,
          f u * star (f q) *
            if p₁ ≠ p₂ then
              χ (-1 : ZMod H) * (χ ((p₁ * u : ℕ) : ZMod H) * star (χ ((p₂ * q : ℕ) : ZMod H)))
            else 0) =
      f u * star (f q) *
        ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
          (Nat.totient H : ℂ) *
            if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (1 : ℂ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [← Finset.mul_sum]
    congr 1
    by_cases heq : p₁ = p₂
    · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, false_and, Finset.sum_const_zero, mul_zero]
    · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, true_and]
      rw [dirichlet_neg_one_mul_coprime (p₁ * u) (p₂ * q)
        ((hP p₁ hp₁).mul_left (hI u hu)) ((hP p₂ hp₂).mul_left (hI q hq))]
      split_ifs <;> ring
  rw [hinner_u]
  congr 1
  refine Finset.sum_congr rfl fun p₁ _ => (Finset.mul_sum _ _ _).symm

/-- **Theorem 1.2b (Exact Crack 1 ↔ Crack 2 Quadratic-Form Unification on `I = [1, H / Y_hi)`)**:
Combining Theorem 1.1 and Theorem 1.2a: for any real function `f : ℕ → ℝ` (e.g., Liouville `λ`),
the compressed two-sided prime-dilation quadratic form `⟨f_I, T_{Y,Y} f_I⟩` is identically equal
to the `χ(-1)`-signed Dirichlet character sum with eigenvalues `(‖P̂(χ)‖² - |P_Y|) / V²`. -/
theorem compressed_quadratic_form_dirichlet_unification {H Y_hi : ℕ} [NeZero H]
    (P_Y I : Finset ℕ)
    (hP : ∀ p ∈ P_Y, 0 < p ∧ p ≤ Y_hi ∧ ¬ p ∣ H ∧ Nat.Coprime p H)
    (hI : ∀ u ∈ I, 0 < u ∧ Y_hi * u < H ∧ Nat.Coprime u H)
    (f : ℕ → ℝ) (V : ℝ) :
    ((Nat.totient H : ℂ)⁻¹) *
      (∑ χ : DirichletCharacter ℂ H,
        χ (-1 : ZMod H) *
          ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - (P_Y.card : ℝ)) / V ^ 2 : ℝ) : ℂ)) *
            ((‖∑ u ∈ I, (f u : ℂ) * χ (u : ZMod H)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ u ∈ I, ∑ q ∈ I, ((f u * f q : ℝ) : ℂ) *
        ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
          if p₁ * u + p₂ * q = H then (((1 / V ^ 2 : ℝ) : ℂ)) else 0 := by
  have hphi_ne : (Nat.totient H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne H))).ne'
  have hunif := cayley_offdiag_dirichlet_unification P_Y I
    (fun p hp => (hP p hp).2.2.2) (fun u hu => (hI u hu).2.2) (fun u => (f u : ℂ))
  have hlhs :
      (∑ χ : DirichletCharacter ℂ H,
        χ (-1 : ZMod H) *
          ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - (P_Y.card : ℝ)) / V ^ 2 : ℝ) : ℂ)) *
            ((‖∑ u ∈ I, (f u : ℂ) * χ (u : ZMod H)‖ ^ 2 : ℝ) : ℂ)) =
      (((1 / V ^ 2 : ℝ) : ℂ)) *
        ∑ χ : DirichletCharacter ℂ H,
          χ (-1 : ZMod H) *
            ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - (P_Y.card : ℝ) : ℝ) : ℂ)) *
              ((‖∑ u ∈ I, (f u : ℂ) * χ (u : ZMod H)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [hlhs, hunif]
  have hcancel :
      (Nat.totient H : ℂ)⁻¹ * ((((1 / V ^ 2 : ℝ) : ℂ)) * ((Nat.totient H : ℂ) *
        ∑ u ∈ I, ∑ q ∈ I, (f u : ℂ) * star (f q : ℂ) *
          ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
            if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (1 : ℂ) else 0)) =
      ∑ u ∈ I, ∑ q ∈ I, ((f u * f q : ℝ) : ℂ) *
        ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
          if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (((1 / V ^ 2 : ℝ) : ℂ)) else 0 := by
    have hrot : (Nat.totient H : ℂ)⁻¹ * ((((1 / V ^ 2 : ℝ) : ℂ)) * ((Nat.totient H : ℂ) *
        ∑ u ∈ I, ∑ q ∈ I, (f u : ℂ) * star (f q : ℂ) *
          ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
            if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (1 : ℂ) else 0)) =
        (((1 / V ^ 2 : ℝ) : ℂ)) *
          ∑ u ∈ I, ∑ q ∈ I, (f u : ℂ) * star (f q : ℂ) *
            ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
              if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (1 : ℂ) else 0 := by
      have h1 : (Nat.totient H : ℂ)⁻¹ * (Nat.totient H : ℂ) = 1 := inv_mul_cancel₀ hphi_ne
      linear_combination ((((1 / V ^ 2 : ℝ) : ℂ)) *
        ∑ u ∈ I, ∑ q ∈ I, (f u : ℂ) * star (f q : ℂ) *
          ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
            if p₁ ≠ p₂ ∧ ((p₁ * u + p₂ * q : ℕ) : ZMod H) = 0 then (1 : ℂ) else 0) * h1
    rw [hrot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    split_ifs <;> ring
  rw [hcancel]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun q hq => ?_
  congr 1
  exact (exact_compression_identity_on_interval P_Y I
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩)
    (fun x hx => ⟨(hI x hx).1, (hI x hx).2.1⟩) hu hq (((1 / V ^ 2 : ℝ) : ℂ))).2.symm

/-! ## Part II: Prime-Ratio vs. Triangle-Ratio Disjointness & Exact Cayley Dual Parseval Wall -/

/-- **Theorem 2.1 (Exact Distinctness of Off-Diagonal Prime Ratios mod `H`)**:
Whenever `4 * Y ^ 2 ≤ H` and `P_Y` consists of primes in `(Y, 2 * Y)` coprime to `H`,
the ratio map `(p₁, p₂) ↦ -(p₁ * p₂⁻¹)` into `ZMod H` is injective on `P_Y.offDiag`. -/
theorem prime_ratio_injOn_offDiag {H Y : ℕ} [NeZero H]
    (h4Y : 4 * Y ^ 2 ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H) :
    Set.InjOn
      (fun pq : ℕ × ℕ => -((pq.1 : ZMod H) * (pq.2 : ZMod H)⁻¹))
      (P_Y.offDiag : Set (ℕ × ℕ)) := by
  intro ⟨p₁, p₂⟩ h12 ⟨p₃, p₄⟩ h34 heq
  rcases Finset.mem_offDiag.mp (Finset.mem_coe.mp h12) with ⟨hp₁, hp₂, hne12⟩
  rcases Finset.mem_offDiag.mp (Finset.mem_coe.mp h34) with ⟨hp₃, hp₄, _⟩
  obtain ⟨hpr₁, _, hlt₁, hcop₁⟩ := hP p₁ hp₁
  obtain ⟨hpr₂, _, hlt₂, hcop₂⟩ := hP p₂ hp₂
  obtain ⟨hpr₃, _, hlt₃, hcop₃⟩ := hP p₃ hp₃
  obtain ⟨hpr₄, _, hlt₄, hcop₄⟩ := hP p₄ hp₄
  have heq' : (p₁ : ZMod H) * (p₂ : ZMod H)⁻¹ = (p₃ : ZMod H) * (p₄ : ZMod H)⁻¹ := neg_inj.mp heq
  have hu2 : (p₂ : ZMod H) * (p₂ : ZMod H)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p₂ H).mpr hcop₂)
  have hu4 : (p₄ : ZMod H) * (p₄ : ZMod H)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p₄ H).mpr hcop₄)
  have hmod : ((p₁ * p₄ : ℕ) : ZMod H) = ((p₂ * p₃ : ℕ) : ZMod H) := by
    push_cast
    calc (p₁ : ZMod H) * (p₄ : ZMod H)
        = (p₁ : ZMod H) * ((p₂ : ZMod H) * (p₂ : ZMod H)⁻¹) * (p₄ : ZMod H) := by rw [hu2, mul_one]
      _ = ((p₁ : ZMod H) * (p₂ : ZMod H)⁻¹) * (p₂ : ZMod H) * (p₄ : ZMod H) := by ring
      _ = ((p₃ : ZMod H) * (p₄ : ZMod H)⁻¹) * (p₂ : ZMod H) * (p₄ : ZMod H) := by rw [heq']
      _ = (p₂ : ZMod H) * (p₃ : ZMod H) * ((p₄ : ZMod H) * (p₄ : ZMod H)⁻¹) := by ring
      _ = (p₂ : ZMod H) * (p₃ : ZMod H) := by rw [hu4, mul_one]
  have h14_lt : p₁ * p₄ < H := lt_of_lt_of_le (by nlinarith) h4Y
  have h23_lt : p₂ * p₃ < H := lt_of_lt_of_le (by nlinarith) h4Y
  have heq_nat : p₁ * p₄ = p₂ * p₃ := by
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt h14_lt, ZMod.val_natCast_of_lt h23_lt] at hval
    exact hval
  have h1_dvd : p₁ ∣ p₃ := by
    have hd : p₁ ∣ p₂ * p₃ := ⟨p₄, heq_nat.symm⟩
    exact (hpr₁.dvd_mul.mp hd).resolve_left (fun h => hne12 ((Nat.prime_dvd_prime_iff_eq hpr₁ hpr₂).mp h))
  have hp13 : p₁ = p₃ := (Nat.prime_dvd_prime_iff_eq hpr₁ hpr₃).mp h1_dvd
  subst hp13
  rw [mul_comm p₂ p₁] at heq_nat
  have hp24 : p₂ = p₄ := (Nat.mul_left_cancel hpr₁.pos heq_nat).symm
  exact Prod.ext rfl hp24

/-- **Theorem 2.2 (Exact Prime-Ratio vs. Triangle-Ratio Disjointness)**:
Whenever `4 * Y ^ 2 ≤ H`, no off-diagonal prime ratio `-(p₁ * p₂⁻¹)` (`p₁ ≠ p₂ ∈ (Y, 2 * Y)`)
can collide modulo `H` with ANY triangle ratio `-(r₁ * r₂⁻¹)` satisfying `1 ≤ r₁, 1 ≤ r₂, r₁ + r₂ ≤ 2 * Y`. -/
theorem prime_ratio_disjoint_triangle {H Y p₁ p₂ r₁ r₂ : ℕ} [NeZero H]
    (h4Y : 4 * Y ^ 2 ≤ H)
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂)
    (hp₁_lo : Y < p₁) (hp₁_hi : p₁ < 2 * Y) (hp₂_lo : Y < p₂) (hp₂_hi : p₂ < 2 * Y)
    (hcop₂ : Nat.Coprime p₂ H) (hcopr₂ : Nat.Coprime r₂ H)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hsum : r₁ + r₂ ≤ 2 * Y) :
    -((p₁ : ZMod H) * (p₂ : ZMod H)⁻¹) ≠ -((r₁ : ZMod H) * (r₂ : ZMod H)⁻¹) := by
  intro heq
  have heq' : (p₁ : ZMod H) * (p₂ : ZMod H)⁻¹ = (r₁ : ZMod H) * (r₂ : ZMod H)⁻¹ := neg_inj.mp heq
  have hu2 : (p₂ : ZMod H) * (p₂ : ZMod H)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p₂ H).mpr hcop₂)
  have hur2 : (r₂ : ZMod H) * (r₂ : ZMod H)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime r₂ H).mpr hcopr₂)
  have hmod : ((p₁ * r₂ : ℕ) : ZMod H) = ((p₂ * r₁ : ℕ) : ZMod H) := by
    push_cast
    calc (p₁ : ZMod H) * (r₂ : ZMod H)
        = (p₁ : ZMod H) * ((p₂ : ZMod H) * (p₂ : ZMod H)⁻¹) * (r₂ : ZMod H) := by rw [hu2, mul_one]
      _ = ((p₁ : ZMod H) * (p₂ : ZMod H)⁻¹) * (p₂ : ZMod H) * (r₂ : ZMod H) := by ring
      _ = ((r₁ : ZMod H) * (r₂ : ZMod H)⁻¹) * (p₂ : ZMod H) * (r₂ : ZMod H) := by rw [heq']
      _ = (p₂ : ZMod H) * (r₁ : ZMod H) * ((r₂ : ZMod H) * (r₂ : ZMod H)⁻¹) := by ring
      _ = (p₂ : ZMod H) * (r₁ : ZMod H) := by rw [hur2, mul_one]
  have hr₁_lt : r₁ < 2 * Y := by omega
  have hr₂_lt : r₂ < 2 * Y := by omega
  have h1_lt : p₁ * r₂ < H := lt_of_lt_of_le (by nlinarith) h4Y
  have h2_lt : p₂ * r₁ < H := lt_of_lt_of_le (by nlinarith) h4Y
  have heq_nat : p₁ * r₂ = p₂ * r₁ := by
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h2_lt] at hval
    exact hval
  have hd1 : p₁ ∣ r₁ := by
    have hd : p₁ ∣ p₂ * r₁ := ⟨r₂, heq_nat.symm⟩
    exact (hp₁.dvd_mul.mp hd).resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h))
  have hd2 : p₂ ∣ r₂ := by
    have hd : p₂ ∣ p₁ * r₂ := ⟨r₁, heq_nat⟩
    exact (hp₂.dvd_mul.mp hd).resolve_left (fun h => hne.symm ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp h))
  have hge1 : p₁ ≤ r₁ := Nat.le_of_dvd (by omega) hd1
  have hge2 : p₂ ≤ r₂ := Nat.le_of_dvd (by omega) hd2
  omega

/-- **Theorem 2.3 (Triangle Cayley Duals Vanish Identically on `I × I`)**:
If `1 ≤ r₁, 1 ≤ r₂, r₁ + r₂ ≤ 2 * Y` and `u, q ∈ [1, H / (2 * Y))`, then
`0 < r₁ * u + r₂ * q < H`, hence `r₁ * u + r₂ * q ≢ 0 (mod H)`. -/
theorem triangle_cayley_vanishes_on_interval {H Y r₁ r₂ u q : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hsum : r₁ + r₂ ≤ 2 * Y)
    (hu : 1 ≤ u) (hq : 1 ≤ q) (hu_lt : 2 * Y * u < H) (hq_lt : 2 * Y * q < H) :
    ((r₁ * u + r₂ * q : ℕ) : ZMod H) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  have hY : 0 < Y := by omega
  have hpos : 0 < r₁ * u + r₂ * q := by positivity
  have hmul : 2 * Y * (r₁ * u + r₂ * q) < 2 * Y * H := by
    have h1 : r₁ * (2 * Y * u) < r₁ * H := Nat.mul_lt_mul_of_pos_left hu_lt (by omega)
    have h2 : r₂ * (2 * Y * q) < r₂ * H := Nat.mul_lt_mul_of_pos_left hq_lt (by omega)
    have h3 : (r₁ + r₂) * H ≤ 2 * Y * H := Nat.mul_le_mul_right H hsum
    linarith
  have hlt : r₁ * u + r₂ * q < H := Nat.lt_of_mul_lt_mul_left hmul
  exact Nat.not_dvd_of_pos_of_lt hpos hlt

/-- **Theorem 2.4 (Exact Cayley Dual-Certificate Impossibility / Parseval Wall)**:
Let `4 * Y ^ 2 ≤ H` and `P_Y` be a set of primes in `(Y, 2 * Y)` coprime to `H` with `V > 0`.
Let `b : (ZMod H)ˣ → ℂ` be ANY group kernel vanishing on the negated prime-ratio set
`{-u(p₁) u(p₂)⁻¹ : p₁ ≠ p₂ ∈ P_Y}` (automatic by Theorem 2.2 for any triangle-supported dual).
Then:
1. `∑_χ ‖d(χ) - z(χ)‖² ≥ φ(H) * (P(P - 1) / V⁴) * (1 - P(P - 1) / φ(H))²`, and
2. if `z(1) = 0`, then
   `∑_{χ ≠ 1} ‖d(χ) - z(χ)‖² ≥ φ(H) * (P(P - 1) / V⁴) - (P(P - 1))² / V⁴`. -/
theorem cayley_dual_parseval_wall {H Y : ℕ} [NeZero H]
    (h4Y : 4 * Y ^ 2 ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H)
    {V : ℝ} (hV : 0 < V)
    (b : (ZMod H)ˣ → ℂ)
    (hdisj : ∀ (p₁ : ℕ) (hp₁ : p₁ ∈ P_Y) (p₂ : ℕ) (hp₂ : p₂ ∈ P_Y), p₁ ≠ p₂ →
      b (-(ZMod.unitOfCoprime p₁ (hP p₁ hp₁).2.2.2 *
        (ZMod.unitOfCoprime p₂ (hP p₂ hp₂).2.2.2)⁻¹)) = 0) :
    let P : ℝ := (P_Y.card : ℝ)
    let φ : ℝ := (Nat.totient H : ℝ)
    let d : DirichletCharacter ℂ H → ℂ := fun χ =>
      if χ = 1 then 0
      else χ (-1 : ZMod H) *
        ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) / V ^ 2 : ℝ) : ℂ))
    let z : DirichletCharacter ℂ H → ℂ := fun χ =>
      ∑ g : (ZMod H)ˣ, b g * χ (g : ZMod H)
    (∑ χ : DirichletCharacter ℂ H, ‖d χ - z χ‖ ^ 2) ≥
      φ * (P * (P - 1) / V ^ 4) * (1 - P * (P - 1) / φ) ^ 2 ∧
    (z 1 = 0 →
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ ≠ 1),
          ‖d χ - z χ‖ ^ 2) ≥
        φ * (P * (P - 1) / V ^ 4) - (P * (P - 1)) ^ 2 / V ^ 4) := by
  classical
  intro P φ d z
  have hφ_pos : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne H)))
  have hV_ne : V ≠ 0 := hV.ne'
  let ratio : ℕ × ℕ → (ZMod H)ˣ := fun pq =>
    if h : pq.1 ∈ P_Y ∧ pq.2 ∈ P_Y then
      -(ZMod.unitOfCoprime pq.1 (hP pq.1 h.1).2.2.2 *
        (ZMod.unitOfCoprime pq.2 (hP pq.2 h.2).2.2.2)⁻¹)
    else 1
  let R_P : Finset (ZMod H)ˣ := P_Y.offDiag.image ratio
  have hinj_ratio : Set.InjOn ratio (P_Y.offDiag : Set (ℕ × ℕ)) := by
    intro pq₁ h1 pq₂ h2 heq
    have h1' := Finset.mem_offDiag.mp (Finset.mem_coe.mp h1)
    have h2' := Finset.mem_offDiag.mp (Finset.mem_coe.mp h2)
    have hval := congrArg Units.val heq
    dsimp only [ratio] at hval
    simp only [h1'.1, h1'.2.1, h2'.1, h2'.2.1, and_self, ↓reduceDIte,
      Units.val_neg, Units.val_mul, ZMod.coe_unitOfCoprime] at hval
    have hinv : ∀ p (hp : p ∈ P_Y),
        (((ZMod.unitOfCoprime p (hP p hp).2.2.2)⁻¹ : (ZMod H)ˣ) : ZMod H) = (p : ZMod H)⁻¹ := by
      intro p hp
      let u := ZMod.unitOfCoprime p (hP p hp).2.2.2
      have hu : (u : ZMod H) = (p : ZMod H) := ZMod.coe_unitOfCoprime p (hP p hp).2.2.2
      have h1u : (p : ZMod H) * ((u⁻¹ : (ZMod H)ˣ) : ZMod H) = 1 := by
        rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have h2u : (p : ZMod H) * (p : ZMod H)⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime p H).mpr (hP p hp).2.2.2)
      have hisu : IsUnit (p : ZMod H) := (ZMod.isUnit_iff_coprime p H).mpr (hP p hp).2.2.2
      exact hisu.mul_left_cancel (h1u.trans h2u.symm)
    rw [hinv pq₁.2 h1'.2.1, hinv pq₂.2 h2'.2.1] at hval
    exact prime_ratio_injOn_offDiag h4Y P_Y hP h1 h2 hval
  have hRP_card : (R_P.card : ℝ) = P * (P - 1) := by
    rw [Finset.card_image_of_injOn hinj_ratio, Finset.offDiag_card]
    dsimp only [P]
    have hle : P_Y.card ≤ P_Y.card * P_Y.card := Nat.le_mul_self P_Y.card
    rw [Nat.cast_sub hle, Nat.cast_mul]; ring
  have hb_zero_on_RP : ∀ g ∈ R_P, b g = 0 := by
    intro g hg
    obtain ⟨⟨p₁, p₂⟩, hmem, rfl⟩ := Finset.mem_image.mp hg
    rcases Finset.mem_offDiag.mp hmem with ⟨hp₁, hp₂, hne⟩
    dsimp only [ratio]
    simp only [hp₁, hp₂, and_self, ↓reduceDIte]
    exact hdisj p₁ hp₁ p₂ hp₂ hne
  let a_raw : (ZMod H)ˣ → ℂ := fun g => if g ∈ R_P then (((1 / V ^ 2 : ℝ) : ℂ)) else 0
  have ha_raw_hat : ∀ χ : DirichletCharacter ℂ H,
      (∑ g : (ZMod H)ˣ, a_raw g * χ (g : ZMod H)) =
        χ (-1 : ZMod H) *
          ((((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) / V ^ 2 : ℝ) : ℂ)) := by
    intro χ
    have hite : ∀ g : (ZMod H)ˣ,
        a_raw g * χ (g : ZMod H) =
          if g ∈ R_P then (((1 / V ^ 2 : ℝ) : ℂ)) * χ (g : ZMod H) else 0 := fun g => by
      dsimp only [a_raw]; split_ifs <;> simp
    simp_rw [hite]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_image (by intro x hx y hy hxy; exact hinj_ratio hx hy hxy)]
    have hterm : ∀ pq ∈ P_Y.offDiag,
        (((1 / V ^ 2 : ℝ) : ℂ)) * χ ((ratio pq : (ZMod H)ˣ) : ZMod H) =
          (((1 / V ^ 2 : ℝ) : ℂ)) * (χ (-1 : ZMod H) * (χ (pq.1 : ZMod H) * star (χ (pq.2 : ZMod H)))) := by
      intro ⟨p₁, p₂⟩ hmem
      rcases Finset.mem_offDiag.mp hmem with ⟨hp₁, hp₂, _⟩
      dsimp only [ratio]
      simp only [hp₁, hp₂, and_self, ↓reduceDIte]
      rw [Units.val_neg, Units.val_mul, neg_eq_neg_one_mul, map_mul, map_mul,
        ZMod.coe_unitOfCoprime, ← dirichlet_unit_star_eq_inv χ (ZMod.unitOfCoprime p₂ (hP p₂ hp₂).2.2.2),
        ZMod.coe_unitOfCoprime]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
    have hoff : (∑ pq ∈ P_Y.offDiag, χ (pq.1 : ZMod H) * star (χ (pq.2 : ZMod H))) =
        (((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, complex_norm_sq_eq_mul_star, star_sum, Finset.sum_mul]
      have hdiag : (∑ p ∈ P_Y, χ (p : ZMod H) * star (χ (p : ZMod H))) = (P : ℂ) := by
        have h1 : ∀ p ∈ P_Y, χ (p : ZMod H) * star (χ (p : ZMod H)) = 1 := fun p hp => by
          rw [← ZMod.coe_unitOfCoprime p (hP p hp).2.2.2]
          exact dirichlet_unit_mul_star χ (ZMod.unitOfCoprime p (hP p hp).2.2.2)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Complex.ofReal_natCast P_Y.card |>.symm
      have hall : (∑ p₁ ∈ P_Y, χ (p₁ : ZMod H) * ∑ p₂ ∈ P_Y, star (χ (p₂ : ZMod H))) =
          (∑ pq ∈ P_Y.offDiag, χ (pq.1 : ZMod H) * star (χ (pq.2 : ZMod H))) +
            (∑ p ∈ P_Y, χ (p : ZMod H) * star (χ (p : ZMod H))) := by
        have hprod_sum : (∑ p₁ ∈ P_Y, χ (p₁ : ZMod H) * ∑ p₂ ∈ P_Y, star (χ (p₂ : ZMod H))) =
            ∑ pq ∈ P_Y ×ˢ P_Y, χ (pq.1 : ZMod H) * star (χ (pq.2 : ZMod H)) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun p₁ _ => Finset.mul_sum _ _ _
        rw [hprod_sum, ← Finset.sum_filter_add_sum_filter_not (P_Y ×ˢ P_Y)
          (fun pq : ℕ × ℕ => pq.1 ≠ pq.2)]
        congr 1
        · congr 1; ext ⟨p₁, p₂⟩; simp [Finset.mem_offDiag, and_assoc]
        · have hdiag_set : (P_Y ×ˢ P_Y).filter (fun pq : ℕ × ℕ => ¬ pq.1 ≠ pq.2) =
              P_Y.image (fun p => (p, p)) := by
            ext ⟨p₁, p₂⟩
            simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
            exact ⟨fun ⟨⟨h1, _⟩, heq⟩ => ⟨p₁, h1, rfl, heq⟩,
              fun ⟨p, hp, h1, h2⟩ => ⟨⟨h1 ▸ hp, h2 ▸ hp⟩, h1.symm.trans h2⟩⟩
          rw [hdiag_set, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      rw [hall, hdiag, add_sub_cancel_right]
    rw [hoff, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    ring
  have h1_val : (∑ g : (ZMod H)ˣ, a_raw g * (1 : DirichletCharacter ℂ H) (g : ZMod H)) =
      (((P * (P - 1) / V ^ 2 : ℝ) : ℂ)) := by
    have h1g : ∀ g : (ZMod H)ˣ, a_raw g * (1 : DirichletCharacter ℂ H) (g : ZMod H) =
        if g ∈ R_P then (((1 / V ^ 2 : ℝ) : ℂ)) else 0 := fun g => by
      rw [MulChar.one_apply g.isUnit, mul_one]
    simp_rw [h1g, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast, hRP_card, ← Complex.ofReal_mul]
    congr 1; ring
  let c0 : ℝ := P * (P - 1) / (V ^ 2 * φ)
  let a_D : (ZMod H)ˣ → ℂ := fun g => a_raw g - (c0 : ℂ)
  have hconst_hat : ∀ χ : DirichletCharacter ℂ H,
      (∑ g : (ZMod H)ˣ, (c0 : ℂ) * χ (g : ZMod H)) =
        if χ = 1 then (((P * (P - 1) / V ^ 2 : ℝ) : ℂ)) else 0 := by
    intro χ
    rw [← Finset.mul_sum]
    by_cases hχ : χ = 1
    · subst hχ
      have h1g : ∀ g : (ZMod H)ˣ, (1 : DirichletCharacter ℂ H) (g : ZMod H) = 1 :=
        fun g => MulChar.one_apply g.isUnit
      simp_rw [h1g]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
      simp only [↓reduceIte]
      dsimp only [c0, φ]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      have htot_ne : (Nat.totient H : ℝ) ≠ 0 := hφ_pos.ne'
      congr 1; field_simp [hV_ne, htot_ne]
    · simp only [hχ, ↓reduceIte]
      have hsum0 : (∑ g : (ZMod H)ˣ, χ (g : ZMod H)) = 0 := by
        have htot : (∑ x : ZMod H, χ x) = 0 := MulChar.sum_eq_zero_of_ne_one hχ
        have hpart : (∑ x : ZMod H, χ x) = ∑ g : (ZMod H)ˣ, χ (g : ZMod H) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod H))
            (fun x : ZMod H => IsUnit x)]
          have hnon : (∑ x ∈ (Finset.univ : Finset (ZMod H)).filter (fun x : ZMod H => ¬ IsUnit x),
              χ x) = 0 :=
            Finset.sum_eq_zero fun x hx => MulChar.map_nonunit χ (Finset.mem_filter.mp hx).2
          rw [hnon, add_zero]
          symm
          refine Finset.sum_bij (fun (g : (ZMod H)ˣ) _ => (g : ZMod H)) ?_ ?_ ?_ ?_
          · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.isUnit⟩
          · intro g₁ _ g₂ _ h; exact Units.ext h
          · intro x hx
            obtain ⟨g, rfl⟩ := (Finset.mem_filter.mp hx).2
            exact ⟨g, Finset.mem_univ g, rfl⟩
          · intro _ _; rfl
        rw [← hpart, htot]
      rw [hsum0, mul_zero]
  have ha_D_hat : ∀ χ : DirichletCharacter ℂ H,
      (∑ g : (ZMod H)ˣ, (a_D g - b g) * χ (g : ZMod H)) = d χ - z χ := by
    intro χ
    have hsplit : (∑ g : (ZMod H)ˣ, (a_D g - b g) * χ (g : ZMod H)) =
        (∑ g : (ZMod H)ˣ, a_raw g * χ (g : ZMod H)) -
        (∑ g : (ZMod H)ˣ, (c0 : ℂ) * χ (g : ZMod H)) - z χ := by
      dsimp only [a_D, z]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hconst_hat]
    by_cases hχ : χ = 1
    · subst hχ
      dsimp only [d]
      simp only [↓reduceIte, h1_val, sub_self]
    · dsimp only [d]
      simp only [hχ, ↓reduceIte, sub_zero, ha_raw_hat]
  have hpart1 : (∑ χ : DirichletCharacter ℂ H, ‖d χ - z χ‖ ^ 2) ≥
      φ * (P * (P - 1) / V ^ 4) * (1 - P * (P - 1) / φ) ^ 2 := by
    have hpar := dirichlet_parseval_units (fun g => a_D g - b g)
    simp_rw [ha_D_hat] at hpar
    rw [hpar]
    have hsub : (∑ g ∈ R_P, ‖a_D g - b g‖ ^ 2) ≤ ∑ g : (ZMod H)ˣ, ‖a_D g - b g‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have honRP : ∀ g ∈ R_P, ‖a_D g - b g‖ ^ 2 = (1 / V ^ 4) * (1 - P * (P - 1) / φ) ^ 2 := by
      intro g hg
      rw [hb_zero_on_RP g hg, sub_zero]
      dsimp only [a_D, a_raw, c0]
      simp only [hg, ↓reduceIte]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp [hV_ne, hφ_pos.ne']
    rw [Finset.sum_congr rfl honRP, Finset.sum_const, nsmul_eq_mul, hRP_card] at hsub
    calc (Nat.totient H : ℝ) * ∑ g : (ZMod H)ˣ, ‖a_D g - b g‖ ^ 2
        ≥ φ * (P * (P - 1) * (1 / V ^ 4 * (1 - P * (P - 1) / φ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsub hφ_pos.le
      _ = φ * (P * (P - 1) / V ^ 4) * (1 - P * (P - 1) / φ) ^ 2 := by ring
  have hpart2 : z 1 = 0 →
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ ≠ 1),
          ‖d χ - z χ‖ ^ 2) ≥
        φ * (P * (P - 1) / V ^ 4) - (P * (P - 1)) ^ 2 / V ^ 4 := by
    intro hz1
    have hpar := dirichlet_parseval_units (fun g => a_raw g - b g)
    have hhat_raw : ∀ χ : DirichletCharacter ℂ H,
        (∑ g : (ZMod H)ˣ, (a_raw g - b g) * χ (g : ZMod H)) =
          if χ = 1 then (((P * (P - 1) / V ^ 2 : ℝ) : ℂ)) else d χ - z χ := by
      intro χ
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      by_cases hχ : χ = 1
      · subst hχ
        change (∑ g : (ZMod H)ˣ, a_raw g * (1 : DirichletCharacter ℂ H) (g : ZMod H)) - z 1 = _
        rw [h1_val, hz1, sub_zero]
        simp only [↓reduceIte]
      · dsimp only [d, z]
        simp only [hχ, ↓reduceIte, ha_raw_hat]
    simp_rw [hhat_raw] at hpar
    have hsplit : (∑ χ : DirichletCharacter ℂ H,
          ‖if χ = 1 then (((P * (P - 1) / V ^ 2 : ℝ) : ℂ)) else d χ - z χ‖ ^ 2) =
        (P * (P - 1)) ^ 2 / V ^ 4 +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ ≠ 1), ‖d χ - z χ‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun χ : DirichletCharacter ℂ H => χ = 1)]
      have hflt1 : Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ = 1) = {1} := by
        ext χ; simp
      rw [hflt1, Finset.sum_singleton]
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun χ hχ => ?_
        have hne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
        simp only [hne, ↓reduceIte]
    rw [hsplit] at hpar
    have hsub : (∑ g ∈ R_P, ‖a_raw g - b g‖ ^ 2) ≤ ∑ g : (ZMod H)ˣ, ‖a_raw g - b g‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
    have honRP : ∀ g ∈ R_P, ‖a_raw g - b g‖ ^ 2 = 1 / V ^ 4 := by
      intro g hg
      rw [hb_zero_on_RP g hg, sub_zero]
      dsimp only [a_raw]
      simp only [hg, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
        ← pow_mul]
    rw [Finset.sum_congr rfl honRP, Finset.sum_const, nsmul_eq_mul, hRP_card] at hsub
    have hge : φ * (P * (P - 1) / V ^ 4) ≤
        (Nat.totient H : ℝ) * ∑ g : (ZMod H)ˣ, ‖a_raw g - b g‖ ^ 2 := by
      calc φ * (P * (P - 1) / V ^ 4)
          = φ * (P * (P - 1) * (1 / V ^ 4)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsub hφ_pos.le
    linarith
  exact ⟨hpart1, hpart2⟩

/-! ## Part III: Exact UPF 4th-Moment Polynomial, Off-Diagonal PSD Split Wall & Fourier `ℓ¹` Obstruction -/

/-- **Theorem 3.1 (Unique Prime Factorization for `Fin m` Products)**:
Two `m`-fold products of prime numbers are equal if and only if they determine the exact same
multiset of primes. -/
theorem prime_prod_eq_iff_multiset_eq {m : ℕ} (p q : Fin m → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (hq : ∀ i, Nat.Prime (q i)) :
    (∏ i : Fin m, p i) = (∏ i : Fin m, q i) ↔
      Finset.univ.val.map p = Finset.univ.val.map q := by
  constructor
  · intro heq
    obtain ⟨l₁, hl₁⟩ := Quotient.exists_rep (Finset.univ.val.map p)
    obtain ⟨l₂, hl₂⟩ := Quotient.exists_rep (Finset.univ.val.map q)
    change (l₁ : Multiset ℕ) = Finset.univ.val.map p at hl₁
    change (l₂ : Multiset ℕ) = Finset.univ.val.map q at hl₂
    have hprod1 : l₁.prod = ∏ i : Fin m, p i := by
      rw [← Multiset.prod_coe, hl₁]; rfl
    have hprod2 : l₂.prod = ∏ i : Fin m, q i := by
      rw [← Multiset.prod_coe, hl₂]; rfl
    have hp1 : ∀ x ∈ l₁, Nat.Prime x := by
      intro x hx
      have hx' : x ∈ Finset.univ.val.map p := hl₁ ▸ Multiset.mem_coe.mpr hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx'
      exact hp i
    have hq2 : ∀ x ∈ l₂, Nat.Prime x := by
      intro x hx
      have hx' : x ∈ Finset.univ.val.map q := hl₂ ▸ Multiset.mem_coe.mpr hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx'
      exact hq i
    have hperm1 : l₁.Perm (∏ i : Fin m, p i).primeFactorsList :=
      Nat.primeFactorsList_unique hprod1 hp1
    have hperm2 : l₂.Perm (∏ i : Fin m, q i).primeFactorsList :=
      Nat.primeFactorsList_unique hprod2 hq2
    rw [← heq] at hperm2
    have hperm : l₁.Perm l₂ := hperm1.trans hperm2.symm
    rw [← hl₁, ← hl₂]
    exact Multiset.coe_eq_coe.mpr hperm
  · intro hm
    change (Finset.univ.val.map p).prod = (Finset.univ.val.map q).prod
    rw [hm]

/-- Cardinality of `m`-tuple prime product collisions `∏ i, p i = ∏ i, q i` on a Finset `S`. -/
def primeCollisionCard (m : ℕ) (S : Finset ℕ) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin m => S)) ×ˢ (Fintype.piFinset (fun _ : Fin m => S))).filter
    (fun pq => (∏ i : Fin m, pq.1 i) = (∏ i : Fin m, pq.2 i)) |>.card

private lemma primeCollisionCard_zero (S : Finset ℕ) : primeCollisionCard 0 S = 1 := by
  classical
  unfold primeCollisionCard
  have hcard :
      ((Fintype.piFinset (fun _ : Fin 0 => S)) ×ˢ (Fintype.piFinset (fun _ : Fin 0 => S))).filter
        (fun pq => (∏ i : Fin 0, pq.1 i) = (∏ i : Fin 0, pq.2 i)) =
      {(Fin.elim0, Fin.elim0)} := by
    ext ⟨f, g⟩
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_singleton,
      Prod.mk.injEq, Finset.univ_eq_empty, Finset.prod_empty, and_true]
    constructor
    · intro _; exact ⟨funext (fun i => i.elim0), funext (fun i => i.elim0)⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  rw [hcard, Finset.card_singleton]

private lemma primeCollisionCard_empty (m : ℕ) (hm : 1 ≤ m) : primeCollisionCard m ∅ = 0 := by
  classical
  unfold primeCollisionCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨f, _⟩ hmem
  have hf := (Finset.mem_product.mp hmem).1
  have h0 := Fintype.mem_piFinset.mp hf ⟨0, by omega⟩
  exact (Finset.notMem_empty _ h0).elim

private lemma primeCollisionCard_insert {m : ℕ} (p : ℕ) (s : Finset ℕ) (hp : p ∉ s)
    (hp_pr : Nat.Prime p) (hs_pr : ∀ q ∈ s, Nat.Prime q) :
    primeCollisionCard m (insert p s) =
      ∑ r ∈ Finset.range (m + 1), (Nat.choose m r) ^ 2 * primeCollisionCard (m - r) s := by
  classical
  let T := ((Fintype.piFinset (fun _ : Fin m => insert p s)) ×ˢ
      (Fintype.piFinset (fun _ : Fin m => insert p s))).filter
    (fun pq => (∏ i : Fin m, pq.1 i) = (∏ i : Fin m, pq.2 i))
  change T.card = _
  have hmem_count : ∀ pq ∈ T,
      (Finset.univ.filter (fun i : Fin m => pq.1 i = p)).card =
      (Finset.univ.filter (fun i : Fin m => pq.2 i = p)).card := by
    intro ⟨f, g⟩ hfg
    rcases Finset.mem_filter.mp hfg with ⟨hprod, heq⟩
    rcases Finset.mem_product.mp hprod with ⟨hf, hg⟩
    have hf_pr : ∀ i, Nat.Prime (f i) := fun i => by
      rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp hf i) with rfl | hmem
      · exact hp_pr
      · exact hs_pr _ hmem
    have hg_pr : ∀ i, Nat.Prime (g i) := fun i => by
      rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp hg i) with rfl | hmem
      · exact hp_pr
      · exact hs_pr _ hmem
    have hm := (prime_prod_eq_iff_multiset_eq f g hf_pr hg_pr).mp heq
    have hc := congrArg (Multiset.count p) hm
    simp only [Multiset.count_map] at hc
    have h1 : (Finset.univ.filter (fun i : Fin m => f i = p)).card =
        (Multiset.filter (fun a : Fin m => p = f a) Finset.univ.val).card := by
      rw [Finset.card_def, Finset.filter_val]
      congr 1; refine Multiset.filter_congr fun a _ => eq_comm
    have h2 : (Finset.univ.filter (fun i : Fin m => g i = p)).card =
        (Multiset.filter (fun a : Fin m => p = g a) Finset.univ.val).card := by
      rw [Finset.card_def, Finset.filter_val]
      congr 1; refine Multiset.filter_congr fun a _ => eq_comm
    exact h1.trans (hc.trans h2.symm)
  have hpart_r : T.card =
      ∑ r ∈ Finset.range (m + 1),
        (T.filter (fun pq => (Finset.univ.filter (fun i : Fin m => pq.1 i = p)).card = r)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext pq
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro h
        exact ⟨(Finset.univ.filter (fun i : Fin m => pq.1 i = p)).card,
          Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)), h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart_r]
  refine Finset.sum_congr rfl fun r hr => ?_
  let Tr := T.filter (fun pq => (Finset.univ.filter (fun i : Fin m => pq.1 i = p)).card = r)
  let ABset := (Finset.univ : Finset (Fin m)).powersetCard r ×ˢ
               (Finset.univ : Finset (Fin m)).powersetCard r
  have hpart_AB : Tr.card =
      ∑ ab ∈ ABset,
        (Tr.filter (fun pq =>
          Finset.univ.filter (fun i : Fin m => pq.1 i = p) = ab.1 ∧
          Finset.univ.filter (fun i : Fin m => pq.2 i = p) = ab.2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext pq
      simp only [Finset.mem_biUnion, Finset.mem_filter, ABset, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · intro h
        have hTr := Finset.mem_filter.mp h
        refine ⟨(Finset.univ.filter (fun i => pq.1 i = p), Finset.univ.filter (fun i => pq.2 i = p)),
          ⟨hTr.2, (hmem_count pq hTr.1).symm.trans hTr.2⟩, h, rfl, rfl⟩
      · rintro ⟨_, _, h, _, _⟩; exact h
    · intro ab₁ _ ab₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq h1 h2
      obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp h2
      exact hne (Prod.ext (h1a.symm.trans h2a) (h1b.symm.trans h2b))
  rw [hpart_AB]
  have hfiber : ∀ ab ∈ ABset,
      (Tr.filter (fun pq =>
        Finset.univ.filter (fun i : Fin m => pq.1 i = p) = ab.1 ∧
        Finset.univ.filter (fun i : Fin m => pq.2 i = p) = ab.2)).card =
      primeCollisionCard (m - r) s := by
    intro ⟨A, B⟩ hab
    rcases Finset.mem_product.mp hab with ⟨hA, hB⟩
    have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hBc : B.card = r := (Finset.mem_powersetCard.mp hB).2
    have hAc_compl : (Aᶜ : Finset (Fin m)).card = m - r := by
      rw [Finset.card_compl, Fintype.card_fin, hAc]
    have hBc_compl : (Bᶜ : Finset (Fin m)).card = m - r := by
      rw [Finset.card_compl, Fintype.card_fin, hBc]
    let eA : Fin (m - r) ≃ {i : Fin m // i ∈ Aᶜ} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc_compl])).symm
    let eB : Fin (m - r) ≃ {i : Fin m // i ∈ Bᶜ} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBc_compl])).symm
    refine Finset.card_bij
      (fun pq _ => (fun j : Fin (m - r) => pq.1 (eA j).1, fun j : Fin (m - r) => pq.2 (eB j).1))
      ?_ ?_ ?_
    · intro ⟨f, g⟩ hfg
      rcases Finset.mem_filter.mp hfg with ⟨hTr, hAeq, hBeq⟩
      dsimp only at hAeq hBeq
      rcases Finset.mem_filter.mp hTr with ⟨hT, _⟩
      rcases Finset.mem_filter.mp hT with ⟨hprod, heq⟩
      rcases Finset.mem_product.mp hprod with ⟨hf, hg⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun j => ?_
        have hmem := Fintype.mem_piFinset.mp hf (eA j).1
        have hnotA : (eA j).1 ∉ A := Finset.mem_compl.mp (eA j).2
        have hnep : f (eA j).1 ≠ p := by
          intro hc
          have hmemA : (eA j).1 ∈ Finset.univ.filter (fun i : Fin m => f i = p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          rw [hAeq] at hmemA
          exact hnotA hmemA
        exact (Finset.mem_insert.mp hmem).resolve_left hnep
      · refine Fintype.mem_piFinset.mpr fun j => ?_
        have hmem := Fintype.mem_piFinset.mp hg (eB j).1
        have hnotB : (eB j).1 ∉ B := Finset.mem_compl.mp (eB j).2
        have hnep : g (eB j).1 ≠ p := by
          intro hc
          have hmemB : (eB j).1 ∈ Finset.univ.filter (fun i : Fin m => g i = p) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
          rw [hBeq] at hmemB
          exact hnotB hmemB
        exact (Finset.mem_insert.mp hmem).resolve_left hnep
      · have hf_split : (∏ i : Fin m, f i) = p ^ r * ∏ j : Fin (m - r), f (eA j).1 := by
          rw [← Finset.prod_mul_prod_compl A f]
          congr 1
          · have : ∀ i ∈ A, f i = p := fun i hi => by
              rw [← hAeq] at hi; exact (Finset.mem_filter.mp hi).2
            rw [Finset.prod_congr rfl this, Finset.prod_const, hAc]
          · rw [← Finset.prod_coe_sort (Aᶜ)]
            exact (Equiv.prod_comp eA (fun x : {i : Fin m // i ∈ Aᶜ} => f x.1)).symm
        have hg_split : (∏ i : Fin m, g i) = p ^ r * ∏ j : Fin (m - r), g (eB j).1 := by
          rw [← Finset.prod_mul_prod_compl B g]
          congr 1
          · have : ∀ i ∈ B, g i = p := fun i hi => by
              rw [← hBeq] at hi; exact (Finset.mem_filter.mp hi).2
            rw [Finset.prod_congr rfl this, Finset.prod_const, hBc]
          · rw [← Finset.prod_coe_sort (Bᶜ)]
            exact (Equiv.prod_comp eB (fun x : {i : Fin m // i ∈ Bᶜ} => g x.1)).symm
        rw [hf_split, hg_split] at heq
        exact Nat.mul_left_cancel (pow_pos hp_pr.pos r) heq
    · intro ⟨f₁, g₁⟩ h1 ⟨f₂, g₂⟩ h2 hmap
      rcases Finset.mem_filter.mp h1 with ⟨_, hA1, hB1⟩
      rcases Finset.mem_filter.mp h2 with ⟨_, hA2, hB2⟩
      dsimp only at hA1 hB1 hA2 hB2
      obtain ⟨hf_eq, hg_eq⟩ := Prod.mk.inj hmap
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · by_cases hi : i ∈ A
        · have h1i : f₁ i = p := by
            have hi' : i ∈ Finset.univ.filter (fun i : Fin m => f₁ i = p) := hA1.symm ▸ hi
            exact (Finset.mem_filter.mp hi').2
          have h2i : f₂ i = p := by
            have hi' : i ∈ Finset.univ.filter (fun i : Fin m => f₂ i = p) := hA2.symm ▸ hi
            exact (Finset.mem_filter.mp hi').2
          exact h1i.trans h2i.symm
        · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
          have := congrFun hf_eq (eA.symm ⟨i, hic⟩)
          simpa only [Equiv.apply_symm_apply] using this
      · by_cases hi : i ∈ B
        · have h1i : g₁ i = p := by
            have hi' : i ∈ Finset.univ.filter (fun i : Fin m => g₁ i = p) := hB1.symm ▸ hi
            exact (Finset.mem_filter.mp hi').2
          have h2i : g₂ i = p := by
            have hi' : i ∈ Finset.univ.filter (fun i : Fin m => g₂ i = p) := hB2.symm ▸ hi
            exact (Finset.mem_filter.mp hi').2
          exact h1i.trans h2i.symm
        · have hic : i ∈ Bᶜ := Finset.mem_compl.mpr hi
          have := congrFun hg_eq (eB.symm ⟨i, hic⟩)
          simpa only [Equiv.apply_symm_apply] using this
    · intro ⟨u, v⟩ huv
      rcases Finset.mem_filter.mp huv with ⟨hprod, heq⟩
      rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
      let f : Fin m → ℕ := fun i => if hi : i ∈ A then p else u (eA.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      let g : Fin m → ℕ := fun i => if hi : i ∈ B then p else v (eB.symm ⟨i, Finset.mem_compl.mpr hi⟩)
      have hfA : Finset.univ.filter (fun i : Fin m => f i = p) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp only [hi, ↓reduceDIte, iff_false]
          intro hc
          exact hp (hc ▸ Fintype.mem_piFinset.mp hu _)
      have hgB : Finset.univ.filter (fun i : Fin m => g i = p) = B := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        by_cases hi : i ∈ B
        · simp [hi]
        · simp only [hi, ↓reduceDIte, iff_false]
          intro hc
          exact hp (hc ▸ Fintype.mem_piFinset.mp hv _)
      have hprod_eq : (∏ i : Fin m, f i) = (∏ i : Fin m, g i) := by
        have hf_s : (∏ i : Fin m, f i) = p ^ r * ∏ j : Fin (m - r), u j := by
          rw [← Finset.prod_mul_prod_compl A f]
          congr 1
          · have hfp : ∀ i ∈ A, f i = p := fun i hi => by simp [f, hi]
            rw [Finset.prod_congr rfl hfp, Finset.prod_const, hAc]
          · rw [← Finset.prod_coe_sort (Aᶜ), ← Equiv.prod_comp eA]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hnot : (eA j).1 ∉ A := Finset.mem_compl.mp (eA j).2
            simp only [f, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        have hg_s : (∏ i : Fin m, g i) = p ^ r * ∏ j : Fin (m - r), v j := by
          rw [← Finset.prod_mul_prod_compl B g]
          congr 1
          · have hgp : ∀ i ∈ B, g i = p := fun i hi => by simp [g, hi]
            rw [Finset.prod_congr rfl hgp, Finset.prod_const, hBc]
          · rw [← Finset.prod_coe_sort (Bᶜ), ← Equiv.prod_comp eB]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hnot : (eB j).1 ∉ B := Finset.mem_compl.mp (eB j).2
            simp only [g, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [hf_s, hg_s, heq]
      refine ⟨(f, g), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hprod_eq⟩, hfA.symm ▸ hAc⟩, hfA, hgB⟩
        · refine Fintype.mem_piFinset.mpr fun i => ?_
          dsimp only [f]; split_ifs
          · exact Finset.mem_insert_self p s
          · exact Finset.mem_insert_of_mem (Fintype.mem_piFinset.mp hu _)
        · refine Fintype.mem_piFinset.mpr fun i => ?_
          dsimp only [g]; split_ifs
          · exact Finset.mem_insert_self p s
          · exact Finset.mem_insert_of_mem (Fintype.mem_piFinset.mp hv _)
      · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
        · have hnot : (eA j).1 ∉ A := Finset.mem_compl.mp (eA j).2
          simp only [f, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        · have hnot : (eB j).1 ∉ B := Finset.mem_compl.mp (eB j).2
          simp only [g, hnot, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  congr 1
  dsimp only [ABset]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq]

/-- **Theorem 3.2 (Exact UPF Prime-Tuple Collision Polynomials for `m = 1, 2, 3, 4`)**:
For any finite set `P_Y` of primes with `P = (P_Y.card : ℝ)`:
- `C₁ = P`,
- `C₂ = 2 P² - P`,
- `C₃ = 6 P³ - 9 P² + 4 P`,
- `C₄ = 24 P⁴ - 72 P³ + 82 P² - 33 P`. -/
theorem upf_moment_card_exact_1_2_3_4 (P_Y : Finset ℕ) (hP : ∀ p ∈ P_Y, Nat.Prime p) :
    let P : ℝ := (P_Y.card : ℝ)
    (primeCollisionCard 1 P_Y : ℝ) = P ∧
    (primeCollisionCard 2 P_Y : ℝ) = 2 * P ^ 2 - P ∧
    (primeCollisionCard 3 P_Y : ℝ) = 6 * P ^ 3 - 9 * P ^ 2 + 4 * P ∧
    (primeCollisionCard 4 P_Y : ℝ) = 24 * P ^ 4 - 72 * P ^ 3 + 82 * P ^ 2 - 33 * P := by
  induction P_Y using Finset.induction_on with
  | empty =>
    simp [primeCollisionCard_empty]
  | @insert p s hp ih =>
    have hp_pr : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨h1, h2, h3, h4⟩ := ih hs_pr
    have hcard : ((insert p s).card : ℝ) = (s.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    have h0 : (primeCollisionCard 0 s : ℝ) = 1 := by simp [primeCollisionCard_zero]
    have hc1 := congrArg (Nat.cast (R := ℝ)) (primeCollisionCard_insert (m := 1) p s hp hp_pr hs_pr)
    have hc2 := congrArg (Nat.cast (R := ℝ)) (primeCollisionCard_insert (m := 2) p s hp hp_pr hs_pr)
    have hc3 := congrArg (Nat.cast (R := ℝ)) (primeCollisionCard_insert (m := 3) p s hp hp_pr hs_pr)
    have hc4 := congrArg (Nat.cast (R := ℝ)) (primeCollisionCard_insert (m := 4) p s hp hp_pr hs_pr)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, Nat.cast_one] at hc1 hc2 hc3 hc4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1, hcard, h1, h0]; ring
    · rw [hc2, hcard, h2, h1, h0]; ring
    · rw [hc3, hcard, h3, h2, h1, h0]; ring
    · rw [hc4, hcard, h4, h3, h2, h1, h0]; ring

private lemma fin_prod_lt_pow {m B : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ)
    (hlt : ∀ i, f i < B) : (∏ i : Fin m, f i) < B ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, pow_succ]
    by_cases hk : k = 0
    · subst hk
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul]
      exact hlt (Fin.last 0)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have h1 : (∏ i : Fin k, f i.castSucc) < B ^ k :=
        ih hk1 (fun i => f i.castSucc) (fun i => hlt i.castSucc)
      have h2 : f (Fin.last k) < B := hlt (Fin.last k)
      exact Nat.mul_lt_mul'' h1 h2

/-- Helper: exact `2m`-th Dirichlet character moment equals `φ(H)` times the exact collision count
whenever `1 ≤ m` and `(2 * Y)^m ≤ H`. -/
private lemma dirichlet_two_m_moment_eq_collision {H Y m : ℕ} [NeZero H]
    (hm : 1 ≤ m) (hbound : (2 * Y) ^ m ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H) :
    (∑ χ : DirichletCharacter ℂ H, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ (2 * m)) =
      (Nat.totient H : ℝ) * (primeCollisionCard m P_Y : ℝ) := by
  have hC : ((∑ χ : DirichletCharacter ℂ H, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ (2 * m) : ℝ) : ℂ) =
      (((Nat.totient H : ℝ) * (primeCollisionCard m P_Y : ℝ) : ℝ) : ℂ) := by
    push_cast
    have hexp : ∀ χ : DirichletCharacter ℂ H,
        ((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ (2 * m) : ℝ) : ℂ) =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin m => P_Y),
            ∑ g ∈ Fintype.piFinset (fun _ : Fin m => P_Y),
              χ ((∏ i : Fin m, f i : ℕ) : ZMod H) * star (χ ((∏ i : Fin m, g i : ℕ) : ZMod H)) := by
      intro χ
      have hpow : (∑ p ∈ P_Y, χ (p : ZMod H)) ^ m =
          ∑ f ∈ Fintype.piFinset (fun _ : Fin m => P_Y), χ ((∏ i : Fin m, f i : ℕ) : ZMod H) := by
        have hprod_c : (∑ p ∈ P_Y, χ (p : ZMod H)) ^ m =
            ∏ _i : Fin m, ∑ p ∈ P_Y, χ (p : ZMod H) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hprod_c, Finset.prod_univ_sum (t := fun _ : Fin m => P_Y)
          (f := fun _ p => χ (p : ZMod H))]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Nat.cast_prod, map_prod]
      have hnorm : ((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ (2 * m) : ℝ) : ℂ) =
          ((∑ p ∈ P_Y, χ (p : ZMod H)) ^ m) * star ((∑ p ∈ P_Y, χ (p : ZMod H)) ^ m) := by
        rw [pow_mul, Complex.ofReal_pow, complex_norm_sq_eq_mul_star, mul_pow, star_pow]
      rw [hnorm, hpow, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => Finset.mul_sum _ _ _
    simp_rw [Complex.ofReal_pow] at hexp ⊢
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ f ∈ Fintype.piFinset (fun _ : Fin m => P_Y),
        (∑ χ : DirichletCharacter ℂ H, ∑ g ∈ Fintype.piFinset (fun _ : Fin m => P_Y),
          χ ((∏ i : Fin m, f i : ℕ) : ZMod H) * star (χ ((∏ i : Fin m, g i : ℕ) : ZMod H))) =
        (Nat.totient H : ℂ) *
          ∑ g ∈ Fintype.piFinset (fun _ : Fin m => P_Y),
            if (∏ i : Fin m, f i) = (∏ i : Fin m, g i) then (1 : ℂ) else 0 := by
      intro f hf
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hcf : Nat.Coprime (∏ i : Fin m, f i) H :=
        Nat.Coprime.prod_left fun i _ => (hP (f i) (Fintype.mem_piFinset.mp hf i)).2.2.2
      have hcg : Nat.Coprime (∏ i : Fin m, g i) H :=
        Nat.Coprime.prod_left fun i _ => (hP (g i) (Fintype.mem_piFinset.mp hg i)).2.2.2
      rw [sum_dirichlet_mul_star_eq _ _ hcf hcg]
      have hltf : (∏ i : Fin m, f i) < H :=
        lt_of_lt_of_le (fin_prod_lt_pow hm f fun i => (hP (f i) (Fintype.mem_piFinset.mp hf i)).2.2.1) hbound
      have hltg : (∏ i : Fin m, g i) < H :=
        lt_of_lt_of_le (fin_prod_lt_pow hm g fun i => (hP (g i) (Fintype.mem_piFinset.mp hg i)).2.2.1) hbound
      have hiff : (((∏ i : Fin m, f i : ℕ) : ZMod H) = ((∏ i : Fin m, g i : ℕ) : ZMod H)) ↔
          (∏ i : Fin m, f i) = (∏ i : Fin m, g i) := by
        constructor
        · intro hmod
          have hv := congrArg ZMod.val hmod
          rw [ZMod.val_natCast_of_lt hltf, ZMod.val_natCast_of_lt hltg] at hv
          exact hv
        · intro h; rw [h]
      simp_rw [hiff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    unfold primeCollisionCard
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
    simp
  exact Complex.ofReal_injective hC

/-- **Theorem 3.3 (Exact 8th Dirichlet Moment & Centered 4th Moment for `16 Y⁴ ≤ H`)**:
Whenever `16 * Y ^ 4 ≤ H` and `P_Y` consists of primes in `(Y, 2 * Y)` coprime to `H` (`P = |P_Y|`):
- `∑_χ ‖P̂(χ)‖⁸ = φ(H) * (24 P⁴ - 72 P³ + 82 P² - 33 P)`,
- `∑_χ (‖P̂(χ)‖² - P)⁴ = φ(H) * (9 P⁴ - 42 P³ + 66 P² - 33 P) ≤ φ(H) * 9 P⁴` (zero error term!). -/
theorem dirichlet_centered_fourth_moment_exact {H Y : ℕ} [NeZero H]
    (h16Y4 : 16 * Y ^ 4 ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H) :
    let P : ℝ := (P_Y.card : ℝ)
    let φ : ℝ := (Nat.totient H : ℝ)
    (∑ χ : DirichletCharacter ℂ H, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 8) =
      φ * (24 * P ^ 4 - 72 * P ^ 3 + 82 * P ^ 2 - 33 * P) ∧
    (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4) =
      φ * (9 * P ^ 4 - 42 * P ^ 3 + 66 * P ^ 2 - 33 * P) ∧
    (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4) ≤
      φ * (9 * P ^ 4) := by
  intro P φ
  by_cases hY0 : Y = 0
  · subst hY0
    have hPempty : P_Y = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp; have := (hP p hp).2.2.1; omega
    subst hPempty
    simp [P]
  · have hY1 : 1 ≤ 2 * Y := by omega
    have hb4 : (2 * Y) ^ 4 ≤ H := by
      have : (2 * Y) ^ 4 = 16 * Y ^ 4 := by ring
      omega
    have hb3 : (2 * Y) ^ 3 ≤ H := (Nat.pow_le_pow_right hY1 (by omega : 3 ≤ 4)).trans hb4
    have hb2 : (2 * Y) ^ 2 ≤ H := (Nat.pow_le_pow_right hY1 (by omega : 2 ≤ 4)).trans hb4
    have hb1 : (2 * Y) ^ 1 ≤ H := (Nat.pow_le_pow_right hY1 (by omega : 1 ≤ 4)).trans hb4
    have hm1 := dirichlet_two_m_moment_eq_collision (m := 1) (by omega) hb1 P_Y hP
    have hm2 := dirichlet_two_m_moment_eq_collision (m := 2) (by omega) hb2 P_Y hP
    have hm3 := dirichlet_two_m_moment_eq_collision (m := 3) (by omega) hb3 P_Y hP
    have hm4 := dirichlet_two_m_moment_eq_collision (m := 4) (by omega) hb4 P_Y hP
    obtain ⟨hc1, hc2, hc3, hc4⟩ := upf_moment_card_exact_1_2_3_4 P_Y (fun p hp => (hP p hp).1)
    rw [hc1] at hm1; rw [hc2] at hm2; rw [hc3] at hm3; rw [hc4] at hm4
    norm_num at hm1 hm2 hm3 hm4
    have hcard_chi : (Fintype.card (DirichletCharacter ℂ H) : ℝ) = φ := card_dirichlet_eq_totient H
    have h4_eq :
        (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4) =
          φ * (9 * P ^ 4 - 42 * P ^ 3 + 66 * P ^ 2 - 33 * P) := by
      have hexp : ∀ χ : DirichletCharacter ℂ H,
          (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4 =
            (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 8 + 6 * P ^ 2 * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 4 + P ^ 4) -
            (4 * P * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 6 + 4 * P ^ 3 * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) := by
        intro χ; ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_chi, hm1, hm2, hm3, hm4]
      ring
    refine ⟨hm4, h4_eq, ?_⟩
    rw [h4_eq]
    have hφ_nn : 0 ≤ φ := Nat.cast_nonneg _
    have hP_nn : 0 ≤ P := Nat.cast_nonneg _
    have hquad : 0 ≤ 42 * P ^ 2 - 66 * P + 33 := by
      have : 42 * (42 * P ^ 2 - 66 * P + 33) = (42 * P - 33) ^ 2 + 297 := by ring
      nlinarith [sq_nonneg (42 * P - 33)]
    have htail : 9 * P ^ 4 - 42 * P ^ 3 + 66 * P ^ 2 - 33 * P ≤ 9 * P ^ 4 := by
      have : (9 * P ^ 4 - 42 * P ^ 3 + 66 * P ^ 2 - 33 * P) - 9 * P ^ 4 =
          -P * (42 * P ^ 2 - 66 * P + 33) := by ring
      nlinarith [mul_nonneg hP_nn hquad]
    exact mul_le_mul_of_nonneg_left htail hφ_nn

/-- Elementary Hölder inequality `(∑ aᵢ²)³ ≤ (∑ aᵢ)² · (∑ aᵢ⁴)` for nonnegative `aᵢ`, proved
from two applications of Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`). -/
theorem sum_sq_cube_le_sum_sq_mul_sum_pow_four {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i ^ 2) ^ 3 ≤ (∑ i ∈ s, a i) ^ 2 * (∑ i ∈ s, a i ^ 4) := by
  have hcs1 : (∑ i ∈ s, a i ^ 2) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
      (fun i => Real.sqrt (a i) * a i)
    have hL : (∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * a i)) = ∑ i ∈ s, a i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (ha i hi), sq]
    have hR1 : (∑ i ∈ s, Real.sqrt (a i) ^ 2) = ∑ i ∈ s, a i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
    have hR2 : (∑ i ∈ s, (Real.sqrt (a i) * a i) ^ 2) = ∑ i ∈ s, a i ^ 3 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (ha i hi)]; ring
    rw [hL, hR1, hR2] at h
    exact h
  have hcs2 : (∑ i ∈ s, a i ^ 3) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, a i ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i) (fun i => a i ^ 2)
    have hL : (∑ i ∈ s, a i * a i ^ 2) = ∑ i ∈ s, a i ^ 3 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hR2 : (∑ i ∈ s, (a i ^ 2) ^ 2) = ∑ i ∈ s, a i ^ 4 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR2] at h
    exact h
  have hs2 : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : ((∑ i ∈ s, a i ^ 2) ^ 2) ^ 2 ≤
      (∑ i ∈ s, a i) ^ 2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, a i ^ 4)) := by
    calc ((∑ i ∈ s, a i ^ 2) ^ 2) ^ 2
        ≤ ((∑ i ∈ s, a i) * (∑ i ∈ s, a i ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = (∑ i ∈ s, a i) ^ 2 * (∑ i ∈ s, a i ^ 3) ^ 2 := mul_pow _ _ 2
      _ ≤ (∑ i ∈ s, a i) ^ 2 * ((∑ i ∈ s, a i ^ 2) * (∑ i ∈ s, a i ^ 4)) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  by_cases h0 : ∑ i ∈ s, a i ^ 2 = 0
  · rw [h0]; norm_num; positivity
  · have hpos : 0 < ∑ i ∈ s, a i ^ 2 := lt_of_le_of_ne hs2 (Ne.symm h0)
    nlinarith [hsq]

/-- **Theorem 3.4 (Unconditional Off-Diagonal PSD Split Obstruction)**:
Whenever `16 * Y ^ 4 ≤ H`, `P_Y` consists of primes in `(Y, 2 * Y)` coprime to `H` (`P = |P_Y|`),
and `V > 0`, decompose the strictly off-diagonal `χ₀`-orthogonal Cayley eigenvalues
`μ_off_perp(χ) = μ_+(χ) - μ_-(χ)` into their exact positive and negative parts
`μ_±(χ) = max(±μ_off_perp(χ), 0)`. Then unconditionally:
1. `((P(P-1) - P²(P-1)²/φ) / V²)³ ≤ ((1/φ) ∑_χ (μ_+(χ) + μ_-(χ)))² * (9 P⁴ / V²)`,
   forcing `(1/φ) ∑_χ (μ_+(χ) + μ_-(χ)) ≥ (1/3 - o(1)) P / V² ≍ Y log Y`, and
2. `(1/φ) ∑_χ (μ_+(χ) - μ_-(χ)) = -P(P - 1) / (φ V²)`,
   so **both** PSD halves `P_I D_+ P_I` and `P_I D_- P_I` have trace average `≥ (1/6 - o(1)) P / V² ≍ Y log Y`. -/
theorem offdiag_psd_split_holder_wall {H Y : ℕ} [NeZero H]
    (h16Y4 : 16 * Y ^ 4 ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H)
    {V : ℝ} (hV : 0 < V) :
    let P : ℝ := (P_Y.card : ℝ)
    let φ : ℝ := (Nat.totient H : ℝ)
    let μ_off : DirichletCharacter ℂ H → ℝ := fun χ =>
      if χ = 1 then 0
      else (χ (-1 : ZMod H)).re * ((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) / V ^ 2)
    let μ_pos : DirichletCharacter ℂ H → ℝ := fun χ => max (μ_off χ) 0
    let μ_neg : DirichletCharacter ℂ H → ℝ := fun χ => max (-μ_off χ) 0
    ((P * (P - 1) - P ^ 2 * (P - 1) ^ 2 / φ) / V ^ 2) ^ 3 ≤
      ((1 / φ) * ∑ χ : DirichletCharacter ℂ H, (μ_pos χ + μ_neg χ)) ^ 2 * (9 * P ^ 4 / V ^ 2) ∧
    (1 / φ) * (∑ χ : DirichletCharacter ℂ H, (μ_pos χ - μ_neg χ)) =
      -(P * (P - 1)) / (φ * V ^ 2) := by
  intro P φ μ_off μ_pos μ_neg
  by_cases hY0 : Y = 0
  · subst hY0
    have hPempty : P_Y = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp; have := (hP p hp).2.2.1; omega
    subst hPempty
    simp [P, μ_off, μ_pos, μ_neg]
  · have hφ_pos : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne H)))
    have hV_ne : V ≠ 0 := hV.ne'
    have hV2_pos : 0 < V ^ 2 := sq_pos_of_pos hV
    have hY1 : 1 ≤ 2 * Y := by omega
    have hb4 : (2 * Y) ^ 4 ≤ H := by
      have : (2 * Y) ^ 4 = 16 * Y ^ 4 := by ring
      omega
    have hb2 : (2 * Y) ^ 2 ≤ H := (Nat.pow_le_pow_right hY1 (by omega : 2 ≤ 4)).trans hb4
    have hb1 : (2 * Y) ^ 1 ≤ H := (Nat.pow_le_pow_right hY1 (by omega : 1 ≤ 4)).trans hb4
    have hsign_sq : ∀ χ : DirichletCharacter ℂ H, (χ (-1 : ZMod H)).re ^ 2 = 1 := by
      intro χ
      have hsq : χ (-1 : ZMod H) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hsign_abs : ∀ χ : DirichletCharacter ℂ H, |(χ (-1 : ZMod H)).re| = 1 := by
      intro χ
      have := hsign_sq χ
      nlinarith [sq_abs (χ (-1 : ZMod H)).re, abs_nonneg (χ (-1 : ZMod H)).re]
    have hpm_add : ∀ χ, μ_pos χ + μ_neg χ = |μ_off χ| := fun χ => by
      dsimp only [μ_pos, μ_neg]; rcases le_total 0 (μ_off χ) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    have hpm_sub : ∀ χ, μ_pos χ - μ_neg χ = μ_off χ := fun χ => by
      dsimp only [μ_pos, μ_neg]; rcases le_total 0 (μ_off χ) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have h1_sumP : ‖∑ p ∈ P_Y, (1 : DirichletCharacter ℂ H) (p : ZMod H)‖ ^ 2 = P ^ 2 := by
      have h1p : ∀ p ∈ P_Y, (1 : DirichletCharacter ℂ H) (p : ZMod H) = 1 := fun p hp =>
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p H).mpr (hP p hp).2.2.2)
      rw [Finset.sum_congr rfl h1p, Finset.sum_const, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
    have hm1 := dirichlet_two_m_moment_eq_collision (m := 1) (by omega) hb1 P_Y hP
    have hm2 := dirichlet_two_m_moment_eq_collision (m := 2) (by omega) hb2 P_Y hP
    obtain ⟨hc1, hc2, _, _⟩ := upf_moment_card_exact_1_2_3_4 P_Y (fun p hp => (hP p hp).1)
    rw [hc1] at hm1; rw [hc2] at hm2
    norm_num at hm1 hm2
    have hcard_chi : (Fintype.card (DirichletCharacter ℂ H) : ℝ) = φ := card_dirichlet_eq_totient H
    have hL2_all : (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 2) =
        φ * (P * (P - 1)) := by
      have hexp : ∀ χ : DirichletCharacter ℂ H,
          (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 2 =
            (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 4 + P ^ 2) - 2 * P * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 := by
        intro χ; ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_chi, hm1, hm2]
      ring
    have hL2_mu : (∑ χ : DirichletCharacter ℂ H, |μ_off χ| ^ 2) =
        φ * ((P * (P - 1) - P ^ 2 * (P - 1) ^ 2 / φ) / V ^ 4) := by
      have hsplit : (∑ χ : DirichletCharacter ℂ H, |μ_off χ| ^ 2) =
          ((∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 2) -
            (P ^ 2 - P) ^ 2) / V ^ 4 := by
        have hsub1 : (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 2) -
              (P ^ 2 - P) ^ 2 =
            ∑ χ : DirichletCharacter ℂ H,
              if χ = 1 then 0 else (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun χ : DirichletCharacter ℂ H => χ = 1)]
          have hflt1 : Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ = 1) = {1} := by
            ext χ; simp
          rw [hflt1, Finset.sum_singleton, h1_sumP, add_sub_cancel_left]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun χ : DirichletCharacter ℂ H => χ = 1)
            (fun χ => if χ = 1 then 0 else (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 2)]
          rw [hflt1, Finset.sum_singleton]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun χ hχ => ?_
          have hne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
          simp only [hne, ↓reduceIte]
        rw [hsub1, Finset.sum_div]
        refine Finset.sum_congr rfl fun χ _ => ?_
        dsimp only [μ_off]
        by_cases hχ : χ = 1
        · simp [hχ]
        · simp only [hχ, ↓reduceIte, sq_abs, mul_pow, hsign_sq, one_mul, div_pow]
          ring
      rw [hsplit, hL2_all]
      field_simp [hV_ne, hφ_pos.ne']
    have hL4_mu : (∑ χ : DirichletCharacter ℂ H, |μ_off χ| ^ 4) ≤ φ * (9 * P ^ 4 / V ^ 8) := by
      have h4 := (dirichlet_centered_fourth_moment_exact h16Y4 P_Y hP).2.2
      have hpw : ∀ χ : DirichletCharacter ℂ H,
          |μ_off χ| ^ 4 ≤ (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4 / V ^ 8 := by
        intro χ
        dsimp only [μ_off]
        by_cases hχ : χ = 1
        · simp only [hχ, ↓reduceIte, abs_zero, zero_pow (by norm_num : 4 ≠ 0)]
          positivity
        · simp only [hχ, ↓reduceIte, abs_mul, hsign_abs, one_mul, abs_div,
            abs_of_pos hV2_pos, div_pow]
          have h4abs : |‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P| ^ 4 =
              (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          have hV8 : (V ^ 2) ^ 4 = V ^ 8 := by ring
          rw [h4abs, hV8]
      calc (∑ χ : DirichletCharacter ℂ H, |μ_off χ| ^ 4)
          ≤ ∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4 / V ^ 8 :=
            Finset.sum_le_sum fun χ _ => hpw χ
        _ = (∑ χ : DirichletCharacter ℂ H, (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P) ^ 4) / V ^ 8 :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (φ * (9 * P ^ 4)) / V ^ 8 := div_le_div_of_nonneg_right h4 (by positivity)
        _ = φ * (9 * P ^ 4 / V ^ 8) := by ring
    have hpart1 :
        ((P * (P - 1) - P ^ 2 * (P - 1) ^ 2 / φ) / V ^ 2) ^ 3 ≤
          ((1 / φ) * ∑ χ : DirichletCharacter ℂ H, (μ_pos χ + μ_neg χ)) ^ 2 * (9 * P ^ 4 / V ^ 2) := by
      have hhold := sum_sq_cube_le_sum_sq_mul_sum_pow_four Finset.univ (fun χ => |μ_off χ|)
        (fun _ _ => abs_nonneg _)
      have hstep : (∑ χ : DirichletCharacter ℂ H, |μ_off χ| ^ 2) ^ 3 ≤
          (∑ χ : DirichletCharacter ℂ H, |μ_off χ|) ^ 2 * (φ * (9 * P ^ 4 / V ^ 8)) :=
        hhold.trans (mul_le_mul_of_nonneg_left hL4_mu (sq_nonneg _))
      rw [hL2_mu] at hstep
      simp_rw [hpm_add]
      have hV6 : 0 < V ^ 6 := pow_pos hV 6
      have hφ3 : 0 < φ ^ 3 := pow_pos hφ_pos 3
      have hL2 : (φ * ((P * (P - 1) - P ^ 2 * (P - 1) ^ 2 / φ) / V ^ 4)) ^ 3 =
          (φ ^ 3 / V ^ 6) * ((P * (P - 1) - P ^ 2 * (P - 1) ^ 2 / φ) / V ^ 2) ^ 3 := by
        field_simp [hV_ne, hφ_pos.ne']
      have hR2 : (∑ χ : DirichletCharacter ℂ H, |μ_off χ|) ^ 2 * (φ * (9 * P ^ 4 / V ^ 8)) =
          (φ ^ 3 / V ^ 6) *
            (((1 / φ) * ∑ χ : DirichletCharacter ℂ H, |μ_off χ|) ^ 2 * (9 * P ^ 4 / V ^ 2)) := by
        field_simp [hV_ne, hφ_pos.ne']
      rw [hL2, hR2] at hstep
      exact le_of_mul_le_mul_left hstep (div_pos hφ3 hV6)
    have hpart2 :
        (1 / φ) * (∑ χ : DirichletCharacter ℂ H, (μ_pos χ - μ_neg χ)) =
          -(P * (P - 1)) / (φ * V ^ 2) := by
      simp_rw [hpm_sub]
      have h4Y : 4 * Y ≤ H := by
        have hYpos : 1 ≤ Y := by omega
        have hY4 : Y ≤ Y ^ 4 := le_self_pow₀ hYpos (by omega : 4 ≠ 0)
        omega
      have hsum_all_zero :
          (∑ χ : DirichletCharacter ℂ H,
            χ (-1 : ZMod H) * (((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P : ℝ) : ℂ))) = 0 := by
        have hexp : ∀ χ : DirichletCharacter ℂ H,
            χ (-1 : ZMod H) * (((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P : ℝ) : ℂ)) =
              ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
                if p₁ ≠ p₂ then χ (-1 : ZMod H) * (χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H))) else 0 := by
          intro χ
          rw [Complex.ofReal_sub, complex_norm_sq_eq_mul_star, star_sum, Finset.sum_mul]
          have hdiag : (∑ p ∈ P_Y, χ (p : ZMod H) * star (χ (p : ZMod H))) = (P : ℂ) := by
            have h1 : ∀ p ∈ P_Y, χ (p : ZMod H) * star (χ (p : ZMod H)) = 1 := fun p hp => by
              rw [← ZMod.coe_unitOfCoprime p (hP p hp).2.2.2]
              exact dirichlet_unit_mul_star χ (ZMod.unitOfCoprime p (hP p hp).2.2.2)
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact (Complex.ofReal_natCast P_Y.card).symm
          rw [← hdiag]
          have hsub : (∑ p₁ ∈ P_Y, χ (p₁ : ZMod H) * ∑ p₂ ∈ P_Y, star (χ (p₂ : ZMod H))) -
                (∑ p₁ ∈ P_Y, χ (p₁ : ZMod H) * star (χ (p₁ : ZMod H))) =
              ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
                if p₁ ≠ p₂ then χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H)) else 0 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
            rw [Finset.mul_sum]
            have := Finset.sum_filter_add_sum_filter_not P_Y (fun p₂ => p₁ ≠ p₂)
              (fun p₂ => χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H)))
            rw [← this, Finset.sum_filter]
            have hflt : P_Y.filter (fun p₂ => ¬ p₁ ≠ p₂) = {p₁} := by
              ext p₂; simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
              exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hp₁, h.symm⟩⟩
            rw [hflt, Finset.sum_singleton, add_sub_cancel_right]
          rw [hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          split_ifs <;> ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
        by_cases heq : p₁ = p₂
        · simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero]
        · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
          rw [dirichlet_neg_one_mul_coprime p₁ p₂ (hP p₁ hp₁).2.2.2 (hP p₂ hp₂).2.2.2]
          have hlt : p₁ + p₂ < H := lt_of_lt_of_le (by linarith [(hP p₁ hp₁).2.2.1, (hP p₂ hp₂).2.2.1]) h4Y
          have hpos : 0 < p₁ + p₂ := Nat.add_pos_left (hP p₁ hp₁).1.pos p₂
          have hne0 : ((p₁ + p₂ : ℕ) : ZMod H) ≠ 0 := by
            rw [ne_eq, ZMod.natCast_eq_zero_iff]
            exact Nat.not_dvd_of_pos_of_lt hpos hlt
          simp only [hne0, ↓reduceIte]
      have hre0 := congrArg Complex.re hsum_all_zero
      simp only [Complex.re_sum, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hre0
      have hsum_mu : (∑ χ : DirichletCharacter ℂ H, μ_off χ) = -(P * (P - 1)) / V ^ 2 := by
        have hsplit : (∑ χ : DirichletCharacter ℂ H,
              (χ (-1 : ZMod H)).re * (‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 - P)) =
            (P ^ 2 - P) + V ^ 2 * ∑ χ : DirichletCharacter ℂ H, μ_off χ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun χ : DirichletCharacter ℂ H => χ = 1)]
          have hflt1 : Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ = 1) = {1} := by
            ext χ; simp
          rw [hflt1, Finset.sum_singleton]
          have h1neg : ((1 : DirichletCharacter ℂ H) (-1 : ZMod H)).re = 1 := by
            have : (1 : DirichletCharacter ℂ H) (-1 : ZMod H) = 1 :=
              MulChar.one_apply (isUnit_one.neg)
            simp [this]
          rw [h1neg, one_mul, h1_sumP]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun χ : DirichletCharacter ℂ H => χ = 1) μ_off, hflt1, Finset.sum_singleton]
          simp only [μ_off, ↓reduceIte, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ hχ => ?_
          have hne : χ ≠ 1 := (Finset.mem_filter.mp hχ).2
          simp only [hne, ↓reduceIte]
          field_simp [hV_ne]
        rw [hsplit] at hre0
        have hmul : V ^ 2 * ∑ χ : DirichletCharacter ℂ H, μ_off χ = -(P * (P - 1)) := by linarith
        exact (eq_div_iff hV2_pos.ne').mpr (by linarith)
      rw [hsum_mu]
      ring
    exact ⟨hpart1, hpart2⟩

/-- **Theorem 3.5 (Exact Full Even-vs-Odd PSD Trace Identity)**:
Whenever `4 * Y ≤ H` and `P_Y` consists of primes in `(Y, 2 * Y)` coprime to `H` (`P = |P_Y|`,
`V > 0`), both the even-character PSD operator `M_even` and the odd-character PSD operator `M_odd`
have exact trace average `P / (2 V²)` (strictly `≍ (1/2) Y log Y ≫ Y`). -/
theorem full_even_odd_psd_trace_exact {H Y : ℕ} [NeZero H]
    (h4Y : 4 * Y ≤ H) (P_Y : Finset ℕ)
    (hP : ∀ p ∈ P_Y, Nat.Prime p ∧ Y < p ∧ p < 2 * Y ∧ Nat.Coprime p H)
    {V : ℝ} (hV : 0 < V) :
    let P : ℝ := (P_Y.card : ℝ)
    let φ : ℝ := (Nat.totient H : ℝ)
    (1 / φ) * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ (-1 : ZMod H) = 1),
        ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 / V ^ 2) = P / (2 * V ^ 2) ∧
    (1 / φ) * (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ (-1 : ZMod H) = -1),
        ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 / V ^ 2) = P / (2 * V ^ 2) := by
  intro P φ
  have hφ_pos : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne H)))
  have h2Y : (2 * Y) ^ 1 ≤ H := by rw [pow_one]; omega
  have hsum_plus : (∑ χ : DirichletCharacter ℂ H, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) = φ * P := by
    have hm1 := dirichlet_two_m_moment_eq_collision (m := 1) (by omega) h2Y P_Y hP
    obtain ⟨hc1, _, _, _⟩ := upf_moment_card_exact_1_2_3_4 P_Y (fun p hp => (hP p hp).1)
    rw [hc1] at hm1; norm_num at hm1; exact hm1
  have hsum_minus : (∑ χ : DirichletCharacter ℂ H,
      (χ (-1 : ZMod H)).re * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) = 0 := by
    have hC : (∑ χ : DirichletCharacter ℂ H,
        χ (-1 : ZMod H) * ((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      have hexp : ∀ χ : DirichletCharacter ℂ H,
          χ (-1 : ZMod H) * ((‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 : ℝ) : ℂ) =
            ∑ p₁ ∈ P_Y, ∑ p₂ ∈ P_Y,
              χ (-1 : ZMod H) * (χ (p₁ : ZMod H) * star (χ (p₂ : ZMod H))) := by
        intro χ
        rw [complex_norm_sq_eq_mul_star, star_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p₁ hp₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
      rw [dirichlet_neg_one_mul_coprime p₁ p₂ (hP p₁ hp₁).2.2.2 (hP p₂ hp₂).2.2.2]
      have hlt : p₁ + p₂ < H := lt_of_lt_of_le (by linarith [(hP p₁ hp₁).2.2.1, (hP p₂ hp₂).2.2.1]) h4Y
      have hpos : 0 < p₁ + p₂ := Nat.add_pos_left (hP p₁ hp₁).1.pos p₂
      have hne0 : ((p₁ + p₂ : ℕ) : ZMod H) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hpos hlt
      simp only [hne0, ↓reduceIte]
    have hre := congrArg Complex.re hC
    simpa only [Complex.re_sum, Complex.zero_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using hre
  have hpart : ∀ χ : DirichletCharacter ℂ H, χ (-1 : ZMod H) = 1 ∨ χ (-1 : ZMod H) = -1 := by
    intro χ
    have hsq : χ (-1 : ZMod H) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    exact sq_eq_one_iff.mp hsq
  let E := Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ (-1 : ZMod H) = 1)
  let O := Finset.univ.filter (fun χ : DirichletCharacter ℂ H => χ (-1 : ZMod H) = -1)
  have hEO_eq : O = Finset.univ.filter (fun χ : DirichletCharacter ℂ H => ¬ χ (-1 : ZMod H) = 1) := by
    ext χ; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hpart χ with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hadd : (∑ χ ∈ E, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) +
      (∑ χ ∈ O, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) = φ * P := by
    rw [hEO_eq, Finset.sum_filter_add_sum_filter_not, hsum_plus]
  have hsub : (∑ χ ∈ E, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) -
      (∑ χ ∈ O, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun χ : DirichletCharacter ℂ H => χ (-1 : ZMod H) = 1)
      (fun χ => (χ (-1 : ZMod H)).re * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2)
    rw [hsum_minus, ← hEO_eq] at h1
    have hE : (∑ χ ∈ E, (χ (-1 : ZMod H)).re * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) =
        ∑ χ ∈ E, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [(Finset.mem_filter.mp hχ).2]; simp
    have hO : (∑ χ ∈ O, (χ (-1 : ZMod H)).re * ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) =
        -(∑ χ ∈ O, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun χ hχ => ?_
      rw [(Finset.mem_filter.mp hχ).2]; simp
    rw [hE, hO] at h1
    linarith
  have hE_val : (∑ χ ∈ E, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) = φ * P / 2 := by linarith
  have hO_val : (∑ χ ∈ O, ‖∑ p ∈ P_Y, χ (p : ZMod H)‖ ^ 2) = φ * P / 2 := by linarith
  constructor
  · rw [← Finset.sum_div, hE_val]; field_simp [hφ_pos.ne', hV.ne']
  · rw [← Finset.sum_div, hO_val]; field_simp [hφ_pos.ne', hV.ne']

/-- **Theorem 3.6 (Multiplicative Fourier `ℓ¹` Obstruction for Indefinite Smooth Majorants)**:
For ANY function `g : (ZMod H)ˣ → ℂ` and ANY unit `x ∈ (ZMod H)ˣ`, Fourier inversion gives
`‖g x‖ ≤ ∑_χ ‖ĝ(χ)‖`, where `ĝ(χ) = φ(H)⁻¹ ∑_y g(y) star(χ(y))`. Hence any majorant `g` with
`‖g x‖ ≥ 1` at even a single point `x ∈ I` satisfies `‖ĝ‖₁ ≥ 1`, blocking any character-basis
Schur-test compression gain on `M_g D M_g`. -/
theorem dirichlet_fourier_l1_ge_pointwise {H : ℕ} [NeZero H]
    (g : (ZMod H)ˣ → ℂ) (x : (ZMod H)ˣ) :
    let ghat : DirichletCharacter ℂ H → ℂ := fun χ =>
      ((Nat.totient H : ℂ)⁻¹) * ∑ y : (ZMod H)ˣ, g y * star (χ (y : ZMod H))
    ‖g x‖ ≤ ∑ χ : DirichletCharacter ℂ H, ‖ghat χ‖ := by
  intro ghat
  have hphi_ne : (Nat.totient H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne H))).ne'
  have hinv : g x = ∑ χ : DirichletCharacter ℂ H, ghat χ * χ (x : ZMod H) := by
    dsimp only [ghat]
    have hstep : (∑ χ : DirichletCharacter ℂ H,
        (((Nat.totient H : ℂ)⁻¹) * ∑ y : (ZMod H)ˣ, g y * star (χ (y : ZMod H))) *
          χ (x : ZMod H)) =
        ((Nat.totient H : ℂ)⁻¹) *
          ∑ y : (ZMod H)ˣ, g y * ∑ χ : DirichletCharacter ℂ H,
            χ (x : ZMod H) * star (χ (y : ZMod H)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hstep]
    simp_rw [sum_dirichlet_unit_mul_star_eq x]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have h1 : (Nat.totient H : ℂ)⁻¹ * (Nat.totient H : ℂ) = 1 := inv_mul_cancel₀ hphi_ne
      linear_combination -(g x) * h1
    · intro y _ hne; simp only [hne.symm, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  rw [hinv]
  calc ‖∑ χ : DirichletCharacter ℂ H, ghat χ * χ (x : ZMod H)‖
      ≤ ∑ χ : DirichletCharacter ℂ H, ‖ghat χ * χ (x : ZMod H)‖ := norm_sum_le _ _
    _ = ∑ χ : DirichletCharacter ℂ H, ‖ghat χ‖ := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [norm_mul, dirichlet_unit_norm_one χ x, mul_one]

end GoldbachCircleToolkit.CayleyCompressionObstruction
