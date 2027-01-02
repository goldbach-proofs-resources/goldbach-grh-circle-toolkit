import GoldbachCircleToolkit.ContinuousParsevalTrigKit
import GoldbachCircleToolkit.DyadicExpSumOrbitCountingKit
import GoldbachCircleToolkit.DyadicAlmostInvariantSpectralKit
import GoldbachCircleToolkit.DyadicTotientMomentKit
import Mathlib

set_option maxHeartbeats 800000

/-!
# Unconditional Odd-Modulus Doubling Mixing, Spectral Isoperimetry, and Order-Orbit Bridges

Pure-Mathlib unification fusing four previously isolated toolkit modules:
- `ContinuousParsevalTrigKit` (`eChar` additive characters),
- `DyadicAlmostInvariantSpectralKit` (odd-modulus `sin^2` doubling-orbit defect),
- `DyadicExpSumOrbitCountingKit` (no-exceptional-modulus Gaussian tail counting for `G(L, a/q)`),
- `DyadicTotientMomentKit` (`period d = orderOf (2 : ZMod d)`).

## Main theorems

1. **Exact `ZMod M` Doubling-Invariance Fourier Identity** (`doubling_invariant_dyadic_fourier_identity`):
   For every odd modulus `M ≥ 3`, every `L ≥ 1`, and every doubling-invariant subset
   `S : Finset (ZMod M)` (`∀ x ∈ S, 2 * x ∈ S`), the step-1 adjacency count
   `E = (shiftArc 1 S).card = |{x ∈ S : x + 1 ∈ S}|` satisfies
   `M * E = |S|^2 + ∑_{ξ ≠ 0} ‖zmodDFT S ξ‖^2 * (Re G(L, ξ/M) / L)`,
   with **no** hypothesis on `orderOf (2 : ZMod M)` and **no** primality assumption.

2. **Unconditional Odd-Modulus Spectral Gap & Isoperimetric Boundary Lower Bound**
   (`doubling_invariant_arc_le_log_gap`, `doubling_invariant_boundary_ge`):
   Bridging `dyadicExpSum` to `DyadicAlmostInvariantSpectral.odd_mod_dyadicSinSqAvg_lower`
   yields, for every odd `M ≥ 3` and every doubling-invariant `S : Finset (ZMod M)`,
   `|stepBoundary S| = |{x ∈ S : x + 1 ∉ S}| ≥ |S| * (M - |S|) / (M * (Nat.log 2 M + 1))`.

3. **Unconditional Composite-Modulus Divisor-Stratum Gaussian-Tail Mixing**
   (`divisor_stratum_excess_mass_le`, `odd_mod_doubling_mixing_composite`,
    `odd_prime_doubling_mixing_gaussian`, `odd_prime_small_doubling_arc_le`):
   Partitioning nonzero frequencies `ξ ∈ ZMod M` by reduced denominator `q = M / gcd(ξ.val, M)`
   and applying `DyadicExpSumOrbitCounting.card_large_dyadicExpSum_odd_mod_le` on each odd
   divisor `q ≥ 4 * 2^ℓ` gives an explicit exponential-tail threshold mixing theorem for all
   odd composite moduli `M ≥ 3`.  For any odd prime `p ≥ 8`, `0 < τ ≤ 1`, and doubling-invariant
   `S ⊆ ZMod p` of power-law sparse size `|S| ≤ (τ / 900) * exp ((Nat.log 2 p - 2) * τ^2 / 512)`,
   this proves unconditionally (zero assumption on `ord_p(2)`) that
   `|(shiftArc 1 S)| ≤ |S| * (2 * τ + |S| / p)`.

4. **Multiplicative-Order Orbit Bridge & Exact Polynomial Obstruction**
   (`doublingOrbit_card_eq_period`, `odd_lt_two_pow_period`,
    `a399658_four_order_of_three_order_lower`, `reciprocal_polynomial_factor_degree_le`):
   Connects doubling orbits to `DyadicTotientMoment.period`, establishes the fourth-order
   elimination criterion for consecutive odd multiplicative-order bounds, and proves the
   exact reciprocal-polynomial factor degree obstruction `∑ deg(A_i) ≤ 2 * D` over any field.
-/

public section

open scoped BigOperators
open Finset

namespace GoldbachCircleToolkit
namespace OddModulusDoublingMixing

open ContinuousParseval (eChar eChar_zero eChar_add eChar_neg eChar_int conj_eChar norm_eChar)
open DyadicExpSumOrbitCounting (dyadicExpSum card_large_dyadicExpSum_odd_mod_le)
open DyadicAlmostInvariantSpectral (dyadicExpAvg dyadicSinSqAvg
  re_dyadicExpAvg_eq_one_sub_two_sinSqAvg odd_mod_dyadicSinSqAvg_lower)
open DyadicTotientMoment (period period_pos)

/-! ## Part 1: Exact `ZMod M` Harmonic Analysis and Doubling-Invariance Identity -/

/-- A subset `S ⊆ ZMod M` is doubling-invariant if `x ∈ S → 2 * x ∈ S`. -/
def doublingInvariant {M : ℕ} (S : Finset (ZMod M)) : Prop :=
  ∀ x ∈ S, (2 : ZMod M) * x ∈ S

/-- Directed `a`-shift arcs inside `S`: `{x ∈ S | x + a ∈ S}`. -/
def shiftArc {M : ℕ} (a : ZMod M) (S : Finset (ZMod M)) : Finset (ZMod M) :=
  S.filter (fun x => x + a ∈ S)

/-- Step-1 boundary of `S` in `ZMod M`: `{x ∈ S | x + 1 ∉ S}`. -/
def stepBoundary {M : ℕ} (S : Finset (ZMod M)) : Finset (ZMod M) :=
  S.filter (fun x => x + 1 ∉ S)

theorem card_shiftArc_add_card_stepBoundary {M : ℕ} (S : Finset (ZMod M)) :
    (shiftArc 1 S).card + (stepBoundary S).card = S.card := by
  have h := Finset.sum_filter_add_sum_filter_not S (fun x => x + 1 ∈ S) (fun _ => (1 : ℕ))
  simpa [shiftArc, stepBoundary] using h

/-- Canonical additive character `x ↦ e(x.val / M)` on `ZMod M`. -/
noncomputable def zmodChar (M : ℕ) (x : ZMod M) : ℂ :=
  eChar ((x.val : ℝ) / (M : ℝ))

/-- Unnormalized discrete Fourier transform of `1_S` on `ZMod M`. -/
noncomputable def zmodDFT {M : ℕ} (S : Finset (ZMod M)) (ξ : ZMod M) : ℂ :=
  ∑ x ∈ S, zmodChar M (x * ξ)

/-- Normalized real part of the `L`-term dyadic exponential sum at `ξ / M`. -/
noncomputable def dyadicMultiplier {M : ℕ} (L : ℕ) (ξ : ZMod M) : ℝ :=
  (dyadicExpSum L ((ξ.val : ℝ) / (M : ℝ))).re / (L : ℝ)

theorem zmodChar_zero (M : ℕ) : zmodChar M 0 = 1 := by
  simp [zmodChar, eChar_zero]

theorem norm_zmodChar (M : ℕ) (x : ZMod M) : ‖zmodChar M x‖ = 1 :=
  norm_eChar _

theorem zmodChar_natCast {M : ℕ} [NeZero M] (k : ℕ) :
    zmodChar M (k : ZMod M) = eChar ((k : ℝ) / (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let q : ℕ := k / M
  have hmod : ((k : ZMod M).val : ℕ) + M * q = k := by
    rw [ZMod.val_natCast]
    exact Nat.mod_add_div k M
  have hmodR : (((k : ZMod M).val : ℕ) : ℝ) + (M : ℝ) * (q : ℝ) = (k : ℝ) := by
    exact_mod_cast hmod
  have hdiff : (((k : ZMod M).val : ℕ) : ℝ) / (M : ℝ) =
      (k : ℝ) / (M : ℝ) + ((-(q : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp [hM0]
    linarith [hmodR]
  unfold zmodChar
  rw [hdiff, eChar_add, eChar_int, mul_one]

theorem zmodChar_add {M : ℕ} [NeZero M] (x y : ZMod M) :
    zmodChar M (x + y) = zmodChar M x * zmodChar M y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod M) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, zmodChar_natCast, Nat.cast_add, add_div, eChar_add]
  rfl

theorem zmodChar_neg {M : ℕ} [NeZero M] (x : ZMod M) :
    zmodChar M (-x) = starRingEnd ℂ (zmodChar M x) := by
  have hmul : zmodChar M (-x) * zmodChar M x = 1 := by
    rw [← zmodChar_add, neg_add_cancel, zmodChar_zero]
  have hne : zmodChar M x ≠ 0 := by
    intro h0
    have := norm_zmodChar M x
    rw [h0, norm_zero] at this
    norm_num at this
  have hinv : zmodChar M (-x) = (zmodChar M x)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [hinv]
  unfold zmodChar
  rw [conj_eChar, eChar_neg]

theorem zmodChar_ne_one_of_ne_zero {M : ℕ} [NeZero M] {y : ZMod M} (hy : y ≠ 0) :
    zmodChar M y ≠ 1 := by
  intro h1
  unfold zmodChar eChar at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcast : ((y.val : ℝ) / (M : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc ((y.val : ℝ) / (M : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        = 2 * (Real.pi : ℂ) * Complex.I * (((y.val : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
          push_cast; ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
  have hceq : (((y.val : ℝ) / (M : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
    have := mul_right_cancel₀ h2piI hcast
    simpa using this
  have hreq : (y.val : ℝ) / (M : ℝ) = (k : ℝ) := Complex.ofReal_injective hceq
  have hypos : 0 < y.val := by
    by_contra h0
    have hv0 : y.val = 0 := Nat.eq_zero_of_not_pos h0
    apply hy
    rw [← ZMod.natCast_zmod_val y, hv0, Nat.cast_zero]
  have hylt : y.val < M := ZMod.val_lt y
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hgt0 : (0 : ℝ) < (k : ℝ) := by rw [← hreq]; positivity
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hreq, div_lt_one hMpos]
    exact_mod_cast hylt
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hgt0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hlt1
  omega

theorem zmodChar_sum_orthogonality {M : ℕ} [NeZero M] (y : ZMod M) :
    (∑ ξ : ZMod M, zmodChar M (y * ξ)) = if y = 0 then (M : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [zmodChar_zero, ZMod.card]
  · rw [ite_eq_right hy]
    set S : ℂ := ∑ ξ : ZMod M, zmodChar M (y * ξ)
    have hshift : zmodChar M y * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      calc (∑ ξ : ZMod M, zmodChar M y * zmodChar M (y * ξ))
          = ∑ ξ : ZMod M, zmodChar M (y * (ξ + 1)) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [← zmodChar_add]
            congr 1
            ring
        _ = ∑ ξ : ZMod M, zmodChar M (y * ξ) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)
    have hzero : (zmodChar M y - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : zmodChar M y - 1 ≠ 0 := sub_ne_zero.mpr (zmodChar_ne_one_of_ne_zero hy)
    exact (mul_eq_zero.mp hzero).resolve_left hne

theorem zmodDFT_zero {M : ℕ} (S : Finset (ZMod M)) :
    zmodDFT S 0 = (S.card : ℂ) := by
  simp [zmodDFT, zmodChar_zero]

theorem norm_zmodDFT_le_card {M : ℕ} (S : Finset (ZMod M)) (ξ : ZMod M) :
    ‖zmodDFT S ξ‖ ≤ (S.card : ℝ) := by
  unfold zmodDFT
  calc ‖∑ x ∈ S, zmodChar M (x * ξ)‖
      ≤ ∑ x ∈ S, ‖zmodChar M (x * ξ)‖ := norm_sum_le _ _
    _ = ∑ _x ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_zmodChar _ _
    _ = (S.card : ℝ) := by simp

/-- Exact Fourier autocorrelation identity on `ZMod M` for any shift `a : ZMod M`. -/
theorem zmod_arc_fourier {M : ℕ} [NeZero M] (S : Finset (ZMod M)) (a : ZMod M) :
    ∑ ξ : ZMod M, ‖zmodDFT S ξ‖ ^ 2 * (zmodChar M (a * ξ)).re =
      (M : ℝ) * ((shiftArc a S).card : ℝ) := by
  have hC :
      (∑ ξ : ZMod M, ((‖zmodDFT S ξ‖ ^ 2 : ℝ) : ℂ) * zmodChar M (a * ξ)) =
        (M : ℂ) * ((shiftArc a S).card : ℂ) := by
    have h1 : ∀ ξ : ZMod M,
        ((‖zmodDFT S ξ‖ ^ 2 : ℝ) : ℂ) * zmodChar M (a * ξ) =
          ∑ x ∈ S, ∑ y ∈ S, zmodChar M ((x - y + a) * ξ) := by
      intro ξ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      unfold zmodDFT
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← zmodChar_neg, ← zmodChar_add, ← zmodChar_add]
      congr 1
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    calc (∑ x ∈ S, ∑ ξ : ZMod M, ∑ y ∈ S, zmodChar M ((x - y + a) * ξ))
        = ∑ x ∈ S, ∑ y ∈ S, ∑ ξ : ZMod M, zmodChar M ((x - y + a) * ξ) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ S, (if x - y + a = 0 then (M : ℂ) else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            zmodChar_sum_orthogonality (x - y + a)
      _ = ∑ x ∈ S, if x + a ∈ S then (M : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : ∀ y : ZMod M, (x - y + a = 0) ↔ (y = x + a) := by
            intro y
            constructor
            · intro h; linear_combination -h
            · intro h; subst h; ring
          have hcongr : (∑ y ∈ S, if x - y + a = 0 then (M : ℂ) else 0) =
              ∑ y ∈ S, if y = x + a then (M : ℂ) else 0 :=
            Finset.sum_congr rfl fun y _ => by simp only [hiff y]
          rw [hcongr]
          simp
      _ = (M : ℂ) * ((shiftArc a S).card : ℂ) := by
          unfold shiftArc
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hLHS :
      (∑ ξ : ZMod M, (((‖zmodDFT S ξ‖ ^ 2 : ℝ) : ℂ) * zmodChar M (a * ξ)).re) =
        ∑ ξ : ZMod M, ‖zmodDFT S ξ‖ ^ 2 * (zmodChar M (a * ξ)).re := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hRHS : ((M : ℂ) * ((shiftArc a S).card : ℂ)).re =
      (M : ℝ) * ((shiftArc a S).card : ℝ) := by
    simp [Complex.mul_re]
  linarith

/-- Parseval identity on `ZMod M`. -/
theorem zmod_parseval {M : ℕ} [NeZero M] (S : Finset (ZMod M)) :
    ∑ ξ : ZMod M, ‖zmodDFT S ξ‖ ^ 2 = (M : ℝ) * (S.card : ℝ) := by
  have h := zmod_arc_fourier S 0
  have hshift : shiftArc 0 S = S := by
    ext x
    simp [shiftArc]
  rw [hshift] at h
  simpa [zmodChar_zero] using h

/-- Parseval identity with the zero frequency removed. -/
theorem zmod_parseval_erase_zero {M : ℕ} [NeZero M] (S : Finset (ZMod M)) :
    ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0, ‖zmodDFT S ξ‖ ^ 2 =
      (M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 := by
  have h := Finset.add_sum_erase (Finset.univ : Finset (ZMod M))
    (fun ξ => ‖zmodDFT S ξ‖ ^ 2) (Finset.mem_univ 0)
  rw [zmod_parseval S, zmodDFT_zero, Complex.norm_natCast] at h
  linarith

/-- Doubling-invariant subsets of `ZMod M` (`M` odd) are invariant under `x ↦ 2 * x` in both
directions, hence have identical shift-arc counts at every power `2^k`. -/
theorem shiftArc_card_mul_two_pow {M : ℕ} [NeZero M] (hM : Odd M)
    {S : Finset (ZMod M)} (hinv : doublingInvariant S) (k : ℕ) :
    (shiftArc ((2 : ZMod M) ^ k) S).card = (shiftArc 1 S).card := by
  have hunit : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr hM)
  have hinj : Function.Injective (fun x : ZMod M => (2 : ZMod M) * x) :=
    fun x y h => hunit.mul_left_cancel h
  have himg_eq : S.image (fun x : ZMod M => (2 : ZMod M) * x) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hinv x hx
    · rw [Finset.card_image_of_injective S hinj]
  have hmem_iff : ∀ x : ZMod M, (2 : ZMod M) * x ∈ S ↔ x ∈ S := by
    intro x
    constructor
    · intro h2x
      rw [← himg_eq] at h2x
      rcases Finset.mem_image.mp h2x with ⟨y, hy, hyx⟩
      have : y = x := hinj hyx
      rwa [← this]
    · exact hinv x
  have hstep : ∀ a : ZMod M, (shiftArc ((2 : ZMod M) * a) S).card = (shiftArc a S).card := by
    intro a
    have hbi : (shiftArc a S).image (fun x : ZMod M => (2 : ZMod M) * x) =
        shiftArc ((2 : ZMod M) * a) S := by
      ext y
      simp only [Finset.mem_image, shiftArc, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hx, hxa⟩, rfl⟩
        exact ⟨hinv x hx, by rw [← mul_add]; exact hinv (x + a) hxa⟩
      · rintro ⟨hy, hya⟩
        have hy' : y ∈ S.image (fun x : ZMod M => (2 : ZMod M) * x) := by rwa [himg_eq]
        rcases Finset.mem_image.mp hy' with ⟨x, hx, rfl⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        rw [← hmem_iff (x + a), mul_add]
        exact hya
    rw [← hbi, Finset.card_image_of_injective _ hinj]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', hstep, ih]

theorem dyadicMultiplier_zero {M L : ℕ} (hL : 0 < L) :
    dyadicMultiplier (M := M) L 0 = 1 := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  unfold dyadicMultiplier dyadicExpSum
  simp [eChar_zero, hLne]

theorem dyadicMultiplier_le_one {M L : ℕ} (hL : 0 < L) (ξ : ZMod M) :
    dyadicMultiplier L ξ ≤ 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  unfold dyadicMultiplier
  rw [div_le_one hLpos]
  calc (dyadicExpSum L ((ξ.val : ℝ) / (M : ℝ))).re
      ≤ ‖dyadicExpSum L ((ξ.val : ℝ) / (M : ℝ))‖ := Complex.re_le_norm _
    _ ≤ ∑ u ∈ Finset.range L, ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * ((ξ.val : ℝ) / (M : ℝ)))‖ :=
        norm_sum_le _ _
    _ = (L : ℝ) := by simp [norm_eChar]

/-- **Master Doubling-Invariance Fourier Identity** (arbitrary odd modulus `M`, arbitrary `L ≥ 1`,
zero assumption on `orderOf (2 : ZMod M)`). -/
theorem doubling_invariant_dyadic_fourier_identity {M L : ℕ} [NeZero M]
    (hM : Odd M) (hL : 0 < L) {S : Finset (ZMod M)} (hinv : doublingInvariant S) :
    (M : ℝ) * ((shiftArc 1 S).card : ℝ) =
      (S.card : ℝ) ^ 2 +
        ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          ‖zmodDFT S ξ‖ ^ 2 * dyadicMultiplier L ξ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have havg :
      (L : ℝ) * ((M : ℝ) * ((shiftArc 1 S).card : ℝ)) =
        ∑ ξ : ZMod M, ‖zmodDFT S ξ‖ ^ 2 *
          (dyadicExpSum L ((ξ.val : ℝ) / (M : ℝ))).re := by
    have hsum :
        (∑ u ∈ Finset.range L, (M : ℝ) * ((shiftArc 1 S).card : ℝ)) =
          ∑ u ∈ Finset.range L, ∑ ξ : ZMod M,
            ‖zmodDFT S ξ‖ ^ 2 * (zmodChar M ((2 : ZMod M) ^ (u + 1) * ξ)).re := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← shiftArc_card_mul_two_pow hM hinv (u + 1), ← zmod_arc_fourier S ((2 : ZMod M) ^ (u + 1))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    unfold dyadicExpSum
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hchar : zmodChar M ((2 : ZMod M) ^ (u + 1) * ξ) =
        eChar (((2 ^ (u + 1) : ℕ) : ℝ) * ((ξ.val : ℝ) / (M : ℝ))) := by
      have hcast : ((2 : ZMod M) ^ (u + 1) * ξ) = (((2 ^ (u + 1) * ξ.val : ℕ) : ZMod M)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        push_cast
        rfl
      rw [hcast, zmodChar_natCast, Nat.cast_mul]
      congr 1
      ring
    rw [hchar]
  have hdiv :
      (M : ℝ) * ((shiftArc 1 S).card : ℝ) =
        ∑ ξ : ZMod M, ‖zmodDFT S ξ‖ ^ 2 * dyadicMultiplier L ξ := by
    have h1 := congrArg (fun x : ℝ => x / (L : ℝ)) havg
    rw [mul_div_cancel_left₀ _ hLpos.ne', Finset.sum_div] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold dyadicMultiplier
    ring
  rw [hdiv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M)),
    zmodDFT_zero, Complex.norm_natCast, dyadicMultiplier_zero hL, mul_one]

/-! ## Part 2: Unconditional Odd-Modulus Spectral Gap and Vertex-Boundary Isoperimetry -/

/-- Exact bridge between `dyadicMultiplier` (built on `DyadicExpSumOrbitCounting.dyadicExpSum`)
and `DyadicAlmostInvariantSpectral.dyadicSinSqAvg`. -/
theorem dyadicMultiplier_eq_one_sub_two_sinSqAvg {M L : ℕ} [NeZero M]
    (hL : 0 < L) (ξ : ZMod M) :
    dyadicMultiplier L ξ =
      1 - 2 * dyadicSinSqAvg L (((((2 : ZMod M) * ξ).val : ℕ) : ℝ) / (M : ℝ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set a : ℕ := ((2 : ZMod M) * ξ).val
  have hre_eq : (dyadicExpAvg L ((a : ℝ) / (M : ℝ))).re = dyadicMultiplier L ξ := by
    have hsum_eq :
        (∑ t ∈ Finset.range L,
            Complex.exp (((2 * Real.pi * ((2 : ℝ) ^ t * ((a : ℝ) / (M : ℝ))) : ℝ) : ℂ) * Complex.I)) =
          dyadicExpSum L ((ξ.val : ℝ) / (M : ℝ)) := by
      unfold dyadicExpSum
      refine Finset.sum_congr rfl fun t _ => ?_
      have harg :
          Complex.exp (((2 * Real.pi * ((2 : ℝ) ^ t * ((a : ℝ) / (M : ℝ))) : ℝ) : ℂ) * Complex.I) =
            eChar (((2 ^ t * a : ℕ) : ℝ) / (M : ℝ)) := by
        unfold eChar
        congr 1
        push_cast
        ring
      have h2 : eChar (((2 ^ (t + 1) : ℕ) : ℝ) * ((ξ.val : ℝ) / (M : ℝ))) =
          zmodChar M (((2 ^ (t + 1) * ξ.val : ℕ) : ZMod M)) := by
        rw [zmodChar_natCast, Nat.cast_mul]
        congr 1
        ring
      have h1 : eChar (((2 ^ t * a : ℕ) : ℝ) / (M : ℝ)) =
          zmodChar M (((2 ^ t * a : ℕ) : ZMod M)) := (zmodChar_natCast _).symm
      rw [harg, h1, h2]
      congr 1
      dsimp only [a]
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      push_cast
      rw [pow_succ]
      ring
    unfold dyadicExpAvg dyadicMultiplier
    rw [hsum_eq]
    have hinv : ((L : ℂ)⁻¹) = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hid := re_dyadicExpAvg_eq_one_sub_two_sinSqAvg hL ((a : ℝ) / (M : ℝ))
  linarith

/-- Unconditional pointwise spectral gap at every nonzero frequency `ξ ≠ 0` modulo any odd `M ≥ 3`. -/
theorem dyadicMultiplier_le_one_sub_log_block {M L : ℕ} [NeZero M]
    (hM_odd : Odd M) (hM3 : 3 ≤ M) (hL : 0 < L) {ξ : ZMod M} (hξ : ξ ≠ 0) :
    dyadicMultiplier L ξ ≤
      1 - ((L / (Nat.log 2 M + 1) : ℕ) : ℝ) / (L : ℝ) := by
  have hunit : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr hM_odd)
  set a : ℕ := ((2 : ZMod M) * ξ).val
  have ha_lt : a < M := ZMod.val_lt _
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have hv0 : a = 0 := Nat.eq_zero_of_not_pos h0
    have h2ξ : (2 : ZMod M) * ξ = 0 := by
      rw [← ZMod.natCast_zmod_val ((2 : ZMod M) * ξ), show ((2 : ZMod M) * ξ).val = 0 from hv0,
        Nat.cast_zero]
    have : ξ = 0 := hunit.mul_left_cancel (by simpa using h2ξ)
    exact hξ this
  have hlow := odd_mod_dyadicSinSqAvg_lower hM_odd hM3 ha_pos ha_lt hL
  have hbridge := dyadicMultiplier_eq_one_sub_two_sinSqAvg hL ξ
  have h2low : ((L / (Nat.log 2 M + 1) : ℕ) : ℝ) / (L : ℝ) ≤
      2 * dyadicSinSqAvg L ((a : ℝ) / (M : ℝ)) := by
    have hmul : 2 * (((L / (Nat.log 2 M + 1) : ℕ) : ℝ) / (2 * (L : ℝ))) =
        ((L / (Nat.log 2 M + 1) : ℕ) : ℝ) / (L : ℝ) := by ring
    linarith
  linarith

/-- **Unconditional Odd-Modulus Doubling-Invariant Arc Bound** (for every odd `M ≥ 3`,
zero hypothesis on `orderOf (2 : ZMod M)`):
`|(shiftArc 1 S)| ≤ |S| * (1 - (1 - |S| / M) / (Nat.log 2 M + 1))`. -/
theorem doubling_invariant_arc_le_log_gap {M : ℕ} [NeZero M]
    (hM_odd : Odd M) (hM3 : 3 ≤ M) {S : Finset (ZMod M)} (hinv : doublingInvariant S) :
    ((shiftArc 1 S).card : ℝ) ≤
      (S.card : ℝ) * (1 - (1 - (S.card : ℝ) / (M : ℝ)) / ((Nat.log 2 M + 1 : ℕ) : ℝ)) := by
  let L : ℕ := Nat.log 2 M + 1
  have hL : 0 < L := Nat.succ_pos _
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hid := doubling_invariant_dyadic_fourier_identity hM_odd hL hinv
  have hgap : ∀ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      dyadicMultiplier L ξ ≤ 1 - 1 / (L : ℝ) := by
    intro ξ hξ
    have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
    have h := dyadicMultiplier_le_one_sub_log_block hM_odd hM3 hL hne
    have hdiv1 : L / (Nat.log 2 M + 1) = 1 := Nat.div_self hL
    simpa [L, hdiv1] using h
  have hsum_le :
      (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          ‖zmodDFT S ξ‖ ^ 2 * dyadicMultiplier L ξ) ≤
        ((M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) * (1 - 1 / (L : ℝ)) := by
    calc (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ‖zmodDFT S ξ‖ ^ 2 * dyadicMultiplier L ξ)
        ≤ ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ‖zmodDFT S ξ‖ ^ 2 * (1 - 1 / (L : ℝ)) :=
          Finset.sum_le_sum fun ξ hξ => mul_le_mul_of_nonneg_left (hgap ξ hξ) (sq_nonneg _)
      _ = (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0, ‖zmodDFT S ξ‖ ^ 2) *
            (1 - 1 / (L : ℝ)) := by rw [Finset.sum_mul]
      _ = ((M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) * (1 - 1 / (L : ℝ)) := by
          rw [zmod_parseval_erase_zero S]
  have hM_bound :
      (M : ℝ) * ((shiftArc 1 S).card : ℝ) ≤
        (M : ℝ) * ((S.card : ℝ) * (1 - (1 - (S.card : ℝ) / (M : ℝ)) / (L : ℝ))) := by
    have halg :
        (S.card : ℝ) ^ 2 + ((M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) * (1 - 1 / (L : ℝ)) =
          (M : ℝ) * ((S.card : ℝ) * (1 - (1 - (S.card : ℝ) / (M : ℝ)) / (L : ℝ))) := by
      field_simp [hMpos.ne', hLpos.ne']
      ring
    linarith
  exact le_of_mul_le_mul_left hM_bound hMpos

/-- **Unconditional Odd-Modulus Doubling-Invariant Isoperimetric Boundary Bound**:
every doubling-invariant `S ⊆ ZMod M` (`M ≥ 3` odd) has step-1 boundary
`|(stepBoundary S)| ≥ |S| * (M - |S|) / (M * (Nat.log 2 M + 1))`. -/
theorem doubling_invariant_boundary_ge {M : ℕ} [NeZero M]
    (hM_odd : Odd M) (hM3 : 3 ≤ M) {S : Finset (ZMod M)} (hinv : doublingInvariant S) :
    (S.card : ℝ) * ((M : ℝ) - (S.card : ℝ)) / ((M : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ)) ≤
      ((stepBoundary S).card : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have harc := doubling_invariant_arc_le_log_gap hM_odd hM3 hinv
  have hcard : ((shiftArc 1 S).card : ℝ) + ((stepBoundary S).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_shiftArc_add_card_stepBoundary S
  have hrhs :
      (S.card : ℝ) - (S.card : ℝ) * (1 - (1 - (S.card : ℝ) / (M : ℝ)) / ((Nat.log 2 M + 1 : ℕ) : ℝ)) =
        (S.card : ℝ) * ((M : ℝ) - (S.card : ℝ)) / ((M : ℝ) * ((Nat.log 2 M + 1 : ℕ) : ℝ)) := by
    field_simp [hMpos.ne', hLpos.ne']
    ring
  linarith

/-! ## Part 3: Divisor-Stratum Gaussian-Tail Threshold Mixing for Arbitrary Odd Moduli -/

/-- Corrected threshold mixing inequality for any odd modulus `M`, any `L ≥ 1`,
any doubling-invariant `S ⊆ ZMod M`, and any real threshold `τ`. -/
theorem threshold_mixing_of_doubling_invariant {M L : ℕ} [NeZero M]
    (hM : Odd M) (hL : 0 < L) {S : Finset (ZMod M)} (hinv : doublingInvariant S) (τ : ℝ) :
    (M : ℝ) * ((shiftArc 1 S).card : ℝ) ≤
      τ * ((M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) +
        (S.card : ℝ) ^ 2 *
          (1 + ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            max 0 (dyadicMultiplier L ξ - τ)) := by
  rw [doubling_invariant_dyadic_fourier_identity hM hL hinv]
  have hsum :
      (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          ‖zmodDFT S ξ‖ ^ 2 * dyadicMultiplier L ξ) ≤
        τ * (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0, ‖zmodDFT S ξ‖ ^ 2) +
          (S.card : ℝ) ^ 2 *
            ∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0, max 0 (dyadicMultiplier L ξ - τ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have hsplit : dyadicMultiplier L ξ ≤ τ + max 0 (dyadicMultiplier L ξ - τ) := by
      linarith [le_max_right (0 : ℝ) (dyadicMultiplier L ξ - τ)]
    have hnorm : ‖zmodDFT S ξ‖ ^ 2 ≤ (S.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_zmodDFT_le_card S ξ) 2
    have h1 := mul_le_mul_of_nonneg_left hsplit (sq_nonneg ‖zmodDFT S ξ‖)
    have h2 := mul_le_mul_of_nonneg_right hnorm (le_max_left (0 : ℝ) (dyadicMultiplier L ξ - τ))
    linarith
  rw [zmod_parseval_erase_zero S] at hsum
  linarith

/-- Reduced denominator of `ξ / M`: `q = M / gcd(ξ.val, M)`. -/
def reducedDenom {M : ℕ} (ξ : ZMod M) : ℕ :=
  M / Nat.gcd ξ.val M

private lemma reducedDenom_mem_divisors_erase_one {M : ℕ} [NeZero M]
    {ξ : ZMod M} (hξ : ξ ≠ 0) :
    reducedDenom ξ ∈ M.divisors.erase 1 := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hval_pos : 0 < ξ.val := by
    by_contra h0
    have hv0 : ξ.val = 0 := Nat.eq_zero_of_not_pos h0
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, hv0, Nat.cast_zero]
  have hval_lt : ξ.val < M := ZMod.val_lt ξ
  have hg_dvd : Nat.gcd ξ.val M ∣ M := Nat.gcd_dvd_right _ _
  have hg_pos : 0 < Nat.gcd ξ.val M := Nat.gcd_pos_of_pos_left _ hval_pos
  have hg_lt : Nat.gcd ξ.val M < M :=
    lt_of_le_of_lt (Nat.le_of_dvd hval_pos (Nat.gcd_dvd_left _ _)) hval_lt
  have hq_dvd : reducedDenom ξ ∣ M := Nat.div_dvd_of_dvd hg_dvd
  have hq_ne1 : reducedDenom ξ ≠ 1 := by
    intro h1
    have hmul := Nat.mul_div_cancel' hg_dvd
    change Nat.gcd ξ.val M * reducedDenom ξ = M at hmul
    rw [h1, mul_one] at hmul
    omega
  exact Finset.mem_erase.mpr ⟨hq_ne1, Nat.mem_divisors.mpr ⟨hq_dvd, hMpos.ne'⟩⟩

private lemma fiber_sum_eq_units_sum {M : ℕ} [NeZero M]
    {q : ℕ} [NeZero q] (hq : q ∈ M.divisors.erase 1) (f : ℝ → ℝ) :
    (∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
        f ((ξ.val : ℝ) / (M : ℝ))) =
      ∑ a : (ZMod q)ˣ, f ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) := by
  have hq_ne1 : q ≠ 1 := (Finset.mem_erase.mp hq).1
  have hq_dvd : q ∣ M := (Nat.mem_divisors.mp (Finset.mem_erase.mp hq).2).1
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd hMpos
  have hq_gt1 : 1 < q := by omega
  let d : ℕ := M / q
  have hdq : d * q = M := Nat.div_mul_cancel hq_dvd
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hd0, zero_mul] at hdq
    omega
  let φ : (ZMod q)ˣ → ZMod M := fun a => ((d * (a : ZMod q).val : ℕ) : ZMod M)
  have hφ_val : ∀ a : (ZMod q)ˣ, (φ a).val = d * (a : ZMod q).val := by
    intro a
    have hlt : d * (a : ZMod q).val < M := by
      rw [← hdq]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hd_pos
    exact ZMod.val_natCast_of_lt hlt
  have hφ_cop : ∀ a : (ZMod q)ˣ, Nat.Coprime (a : ZMod q).val q := by
    intro a
    exact (ZMod.isUnit_iff_coprime (a : ZMod q).val q).mp (by simp)
  have hφ_gcd : ∀ a : (ZMod q)ˣ, Nat.gcd (φ a).val M = d := by
    intro a
    rw [hφ_val a, ← hdq, Nat.gcd_mul_left, (hφ_cop a).gcd_eq_one, mul_one]
  symm
  refine Finset.sum_bij (fun (a : (ZMod q)ˣ) _ => φ a) ?_ ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro h0
      have hv0 : (φ a).val = 0 := by rw [h0]; simp
      rw [hφ_val a] at hv0
      have ha0 : (a : ZMod q).val = 0 := (mul_eq_zero.mp hv0).resolve_left hd_pos.ne'
      have hcop1 := hφ_cop a
      rw [ha0, Nat.coprime_zero_left] at hcop1
      omega
    · unfold reducedDenom
      rw [hφ_gcd a, ← hdq, Nat.mul_div_cancel_left q hd_pos]
  · intro a₁ _ a₂ _ heq
    have hv := congrArg ZMod.val heq
    rw [hφ_val a₁, hφ_val a₂] at hv
    have hva : (a₁ : ZMod q).val = (a₂ : ZMod q).val := Nat.eq_of_mul_eq_mul_left hd_pos hv
    exact Units.ext (ZMod.val_injective q hva)
  · intro ξ hξ
    have hξ_ne0 : ξ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hξ).1).1
    have hξ_q : reducedDenom ξ = q := (Finset.mem_filter.mp hξ).2
    have hg_dvd : Nat.gcd ξ.val M ∣ M := Nat.gcd_dvd_right _ _
    have hgcd_eq : Nat.gcd ξ.val M = d := by
      have h1 : Nat.gcd ξ.val M * q = M := by
        rw [← hξ_q]
        exact Nat.mul_div_cancel' hg_dvd
      have h2 : d * q = M := hdq
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    have hd_dvd : d ∣ ξ.val := hgcd_eq ▸ Nat.gcd_dvd_left _ _
    let r : ℕ := ξ.val / d
    have hr_mul : d * r = ξ.val := Nat.mul_div_cancel' hd_dvd
    have hr_lt : r < q := by
      have hlt : d * r < d * q := by rw [hr_mul, hdq]; exact ZMod.val_lt ξ
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hr_cop : Nat.Coprime r q := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : d * Nat.gcd r q = d := by
        rw [← Nat.gcd_mul_left, hr_mul, hdq, hgcd_eq]
      exact Nat.eq_of_mul_eq_mul_left hd_pos (h1.trans (mul_one d).symm)
    let a : (ZMod q)ˣ := ZMod.unitOfCoprime r hr_cop
    refine ⟨a, Finset.mem_univ a, ?_⟩
    have ha_val : (a : ZMod q).val = r := by
      dsimp only [a]
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr_lt]
    apply ZMod.val_injective M
    rw [hφ_val a, ha_val, hr_mul]
  · intro a _
    rw [hφ_val a, ← hdq]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    congr 1
    push_cast
    field_simp [hdR, hqR]

/-- **Unconditional Composite-Modulus Divisor-Stratum Excess Spectral Mass Bound**:
for every odd `M ≥ 3`, every `ℓ ≥ 1`, and every `0 ≤ τ ≤ 1`,
`∑_{ξ ≠ 0} max 0 (dyadicMultiplier (2 * ℓ) ξ - τ)` is bounded explicitly by the small-divisor
totient sum plus `900 * exp (-(ℓ * τ^2) / 512)` times the large-divisor sum. -/
theorem divisor_stratum_excess_mass_le {M ℓ : ℕ} [NeZero M]
    (hM_odd : Odd M) (hℓ : 1 ≤ ℓ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        max 0 (dyadicMultiplier (2 * ℓ) ξ - τ)) ≤
      (1 - τ) *
        ((∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ), (q.totient : ℝ)) +
          900 * (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
            Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512)) := by
  classical
  have h2ℓ_pos : 0 < 2 * ℓ := by omega
  have h2ℓR : (0 : ℝ) < ((2 * ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr h2ℓ_pos
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  let f : ℝ → ℝ := fun x => max 0 ((dyadicExpSum (2 * ℓ) x).re / ((2 * ℓ : ℕ) : ℝ) - τ)
  have hf_le : ∀ x : ℝ, f x ≤ 1 - τ := by
    intro x
    dsimp only [f]
    refine max_le h1τ ?_
    have hre : (dyadicExpSum (2 * ℓ) x).re ≤ ((2 * ℓ : ℕ) : ℝ) := by
      calc (dyadicExpSum (2 * ℓ) x).re
          ≤ ‖dyadicExpSum (2 * ℓ) x‖ := Complex.re_le_norm _
        _ ≤ ∑ u ∈ Finset.range (2 * ℓ), ‖eChar (((2 ^ (u + 1) : ℕ) : ℝ) * x)‖ := norm_sum_le _ _
        _ = ((2 * ℓ : ℕ) : ℝ) := by simp [norm_eChar]
    have hdiv : (dyadicExpSum (2 * ℓ) x).re / ((2 * ℓ : ℕ) : ℝ) ≤ 1 :=
      (div_le_one h2ℓR).mpr hre
    linarith
  have hpart :
      (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0, f ((ξ.val : ℝ) / (M : ℝ))) =
        ∑ q ∈ M.divisors.erase 1,
          ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
            f ((ξ.val : ℝ) / (M : ℝ)) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun ξ hξ =>
      reducedDenom_mem_divisors_erase_one (Finset.mem_erase.mp hξ).1) _
  have hsplit_div :
      (∑ q ∈ M.divisors.erase 1,
          ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
            f ((ξ.val : ℝ) / (M : ℝ))) =
        (∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ),
          ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
            f ((ξ.val : ℝ) / (M : ℝ))) +
        (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q),
          ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
            f ((ξ.val : ℝ) / (M : ℝ))) := by
    have h := (Finset.sum_filter_add_sum_filter_not (M.divisors.erase 1)
      (fun q => q < 4 * 2 ^ ℓ)
      (fun q => ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter
        (fun ξ => reducedDenom ξ = q), f ((ξ.val : ℝ) / (M : ℝ)))).symm
    have hnot : (M.divisors.erase 1).filter (fun q => ¬ q < 4 * 2 ^ ℓ) =
        (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q) := by
      ext q
      simp [not_lt]
    rwa [hnot] at h
  have hsmall :
      (∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ),
          ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
            f ((ξ.val : ℝ) / (M : ℝ))) ≤
        (1 - τ) * ∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ), (q.totient : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_mem : q ∈ M.divisors.erase 1 := (Finset.mem_filter.mp hq).1
    have hq_dvd : q ∣ M := (Nat.mem_divisors.mp (Finset.mem_erase.mp hq_mem).2).1
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd (Nat.pos_of_ne_zero (NeZero.ne M))
    let _ : NeZero q := ⟨hq_pos.ne'⟩
    rw [fiber_sum_eq_units_sum hq_mem f]
    calc (∑ a : (ZMod q)ˣ, f ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))
        ≤ ∑ _a : (ZMod q)ˣ, (1 - τ) := Finset.sum_le_sum fun a _ => hf_le _
      _ = ((Fintype.card (ZMod q)ˣ : ℕ) : ℝ) * (1 - τ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (1 - τ) * (q.totient : ℝ) := by
          rw [ZMod.card_units_eq_totient, mul_comm]
  have hlarge :
      (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q),
          ∑ ξ ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun ξ => reducedDenom ξ = q),
            f ((ξ.val : ℝ) / (M : ℝ))) ≤
        (1 - τ) * (900 *
          (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
            Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512)) := by
    rw [show (1 - τ) * (900 *
        (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
          Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512)) =
        ∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q),
          (1 - τ) * (900 * (q : ℝ) * Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512)) by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_mem : q ∈ M.divisors.erase 1 := (Finset.mem_filter.mp hq).1
    have hq4 : 4 * 2 ^ ℓ ≤ q := (Finset.mem_filter.mp hq).2
    have hq_dvd : q ∣ M := (Nat.mem_divisors.mp (Finset.mem_erase.mp hq_mem).2).1
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd (Nat.pos_of_ne_zero (NeZero.ne M))
    have hq_odd : Odd q := hM_odd.of_dvd_nat hq_dvd
    let _ : NeZero q := ⟨hq_pos.ne'⟩
    rw [fiber_sum_eq_units_sum hq_mem f]
    let R : ℝ := ((2 * ℓ : ℕ) : ℝ) * τ
    let Sbig : Finset (ZMod q)ˣ := (Finset.univ : Finset (ZMod q)ˣ).filter (fun a : (ZMod q)ˣ =>
      R ≤ ‖dyadicExpSum (2 * ℓ) ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + 0)‖)
    have hpt : ∀ a : (ZMod q)ˣ,
        f ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)) ≤ if a ∈ Sbig then 1 - τ else 0 := by
      intro a
      by_cases ha : a ∈ Sbig
      · rw [ite_eq_left ha]
        exact hf_le _
      · rw [ite_eq_right ha]
        dsimp only [f]
        refine max_le le_rfl ?_
        have hnotR : ¬ R ≤ ‖dyadicExpSum (2 * ℓ) ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ) + 0)‖ := by
          intro hR
          exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
        have hlt : (dyadicExpSum (2 * ℓ) ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ))).re < R := by
          have h1 := lt_of_not_ge hnotR
          rw [add_zero] at h1
          exact lt_of_le_of_lt (Complex.re_le_norm _) h1
        have hdiv : (dyadicExpSum (2 * ℓ) ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ))).re /
            ((2 * ℓ : ℕ) : ℝ) ≤ τ := by
          rw [div_le_iff₀ h2ℓR]
          dsimp only [R] at hlt
          linarith
        linarith
    have hcard_le := card_large_dyadicExpSum_odd_mod_le hq_odd hℓ hq4 (L := 2 * ℓ) le_rfl
      (R := R) (mul_nonneg h2ℓR.le hτ0) (by simp; positivity) 0
    have hexp_eq : -R ^ 2 / (2048 * (ℓ : ℝ)) = -((ℓ : ℝ) * τ ^ 2) / 512 := by
      have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [R]
      push_cast
      field_simp [hℓne]
      ring
    rw [hexp_eq] at hcard_le
    calc (∑ a : (ZMod q)ˣ, f ((((a : ZMod q).val : ℕ) : ℝ) / (q : ℝ)))
        ≤ ∑ a : (ZMod q)ˣ, (if a ∈ Sbig then 1 - τ else 0) :=
          Finset.sum_le_sum fun a _ => hpt a
      _ = (Sbig.card : ℝ) * (1 - τ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul]
      _ = (1 - τ) * (Sbig.card : ℝ) := mul_comm _ _
      _ ≤ (1 - τ) * (900 * (q : ℝ) * Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512)) :=
          mul_le_mul_of_nonneg_left hcard_le h1τ
  change (∑ ξ ∈ (Finset.univ : Finset (ZMod M)).erase 0, f ((ξ.val : ℝ) / (M : ℝ))) ≤ _
  rw [hpart, hsplit_div]
  linarith

/-- **Unconditional Composite Odd-Modulus Gaussian-Tail Doubling Mixing Theorem**:
valid for every odd `M ≥ 3`, every `ℓ ≥ 1`, every `0 ≤ τ ≤ 1`, and every doubling-invariant
`S : Finset (ZMod M)`, with no assumption on `orderOf (2 : ZMod M)`. -/
theorem odd_mod_doubling_mixing_composite {M ℓ : ℕ} [NeZero M]
    (hM_odd : Odd M) (hℓ : 1 ≤ ℓ) {S : Finset (ZMod M)} (hinv : doublingInvariant S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((shiftArc 1 S).card : ℝ) ≤
      (S.card : ℝ) *
        (τ * (1 - (S.card : ℝ) / (M : ℝ)) +
          ((S.card : ℝ) / (M : ℝ)) *
            (1 + (1 - τ) *
              ((∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ), (q.totient : ℝ)) +
                900 * (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
                  Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512)))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hthr := threshold_mixing_of_doubling_invariant hM_odd (L := 2 * ℓ) (by omega) hinv τ
  have hmass := divisor_stratum_excess_mass_le (M := M) hM_odd hℓ hτ0 hτ1
  have hM_le :
      (M : ℝ) * ((shiftArc 1 S).card : ℝ) ≤
        τ * ((M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) +
          (S.card : ℝ) ^ 2 *
            (1 + (1 - τ) *
              ((∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ), (q.totient : ℝ)) +
                900 * (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
                  Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512))) := by
    refine hthr.trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmass) (sq_nonneg _)
  have halg :
      τ * ((M : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2) +
        (S.card : ℝ) ^ 2 *
          (1 + (1 - τ) *
            ((∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ), (q.totient : ℝ)) +
              900 * (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
                Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512))) =
      (M : ℝ) * ((S.card : ℝ) *
        (τ * (1 - (S.card : ℝ) / (M : ℝ)) +
          ((S.card : ℝ) / (M : ℝ)) *
            (1 + (1 - τ) *
              ((∑ q ∈ (M.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ), (q.totient : ℝ)) +
                900 * (∑ q ∈ (M.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q), (q : ℝ)) *
                  Real.exp (-((ℓ : ℝ) * τ ^ 2) / 512))))) := by
    field_simp [hMpos.ne']
  rw [halg] at hM_le
  exact le_of_mul_le_mul_left hM_le hMpos

/-- **Unconditional Odd-Prime Gaussian-Tail Doubling Mixing Theorem**:
for every prime `p ≥ 8`, every doubling-invariant `S : Finset (ZMod p)`, and every `0 ≤ τ ≤ 1`,
with zero assumption on `orderOf (2 : ZMod p)`. -/
theorem odd_prime_doubling_mixing_gaussian {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp8 : 8 ≤ p) {S : Finset (ZMod p)} (hinv : doublingInvariant S)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ((shiftArc 1 S).card : ℝ) ≤
      (S.card : ℝ) *
        (τ * (1 - (S.card : ℝ) / (p : ℝ)) +
          (S.card : ℝ) / (p : ℝ) +
          900 * (1 - τ) * (S.card : ℝ) *
            Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512)) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hlog3 : 3 ≤ Nat.log 2 p := by
    have : 2 ^ 3 ≤ p := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  let ℓ : ℕ := Nat.log 2 p - 2
  have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; omega
  have hp4 : 4 * 2 ^ ℓ ≤ p := by
    have hpow : 4 * 2 ^ ℓ = 2 ^ Nat.log 2 p := by
      have : Nat.log 2 p = ℓ + 2 := by dsimp [ℓ]; omega
      rw [this, pow_add]
      ring
    rw [hpow]
    exact Nat.pow_log_le_self 2 (by omega)
  have hdiv_erase : p.divisors.erase 1 = {p} := by
    rw [hp.divisors]
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have hp1 : p ≠ 1 := hp.ne_one
    constructor
    · rintro ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨hp1, Or.inr rfl⟩
  have hsmall_empty : (p.divisors.erase 1).filter (fun q => q < 4 * 2 ^ ℓ) = ∅ := by
    rw [hdiv_erase]
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    omega
  have hlarge_single : (p.divisors.erase 1).filter (fun q => 4 * 2 ^ ℓ ≤ q) = {p} := by
    rw [hdiv_erase]
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, hp4⟩
  have hmix := odd_mod_doubling_mixing_composite hp_odd hℓ hinv hτ0 hτ1
  rw [hsmall_empty, hlarge_single] at hmix
  simp only [Finset.sum_empty, zero_add, Finset.sum_singleton] at hmix
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  refine hmix.trans_eq ?_
  dsimp only [ℓ]
  field_simp [hppos.ne']
  ring

/-- **Power-Law Small-Orbit Additive Non-Clustering Theorem**:
for any odd prime `p ≥ 8`, any `0 < τ ≤ 1`, and any doubling-invariant `S : Finset (ZMod p)`
of size `|S| ≤ (τ / 900) * exp ((Nat.log 2 p - 2) * τ^2 / 512)`,
`|(shiftArc 1 S)| ≤ |S| * (2 * τ + |S| / p)` unconditionally (zero assumption on `ord_p(2)`). -/
theorem odd_prime_small_doubling_arc_le {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp8 : 8 ≤ p) {S : Finset (ZMod p)} (hinv : doublingInvariant S)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hsparse : (S.card : ℝ) ≤
      (τ / 900) * Real.exp (((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2 / 512)) :
    ((shiftArc 1 S).card : ℝ) ≤
      (S.card : ℝ) * (2 * τ + (S.card : ℝ) / (p : ℝ)) := by
  have hmix := odd_prime_doubling_mixing_gaussian hp hp8 hinv hτ0.le hτ1
  have htail :
      900 * (1 - τ) * (S.card : ℝ) *
          Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512) ≤ τ := by
    have h1 : 900 * (S.card : ℝ) *
        Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512) ≤ τ := by
      have hexp_pos : 0 ≤ Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512) :=
        (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsparse (by norm_num : (0 : ℝ) ≤ 900)) hexp_pos
      have hcancel :
          900 * ((τ / 900) * Real.exp (((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2 / 512)) *
              Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512) = τ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add]
        have hzero : ((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2 / 512 +
            -(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512 = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one]
        ring
      linarith
    have hnn : 0 ≤ 900 * (S.card : ℝ) *
        Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512) := by positivity
    have h1τ : 1 - τ ≤ 1 := by linarith
    have h2 : (1 - τ) * (900 * (S.card : ℝ) *
        Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512)) ≤
        1 * (900 * (S.card : ℝ) *
          Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512)) :=
      mul_le_mul_of_nonneg_right h1τ hnn
    linarith
  have hfirst : τ * (1 - (S.card : ℝ) / (p : ℝ)) ≤ τ := by
    have hdiv : 0 ≤ (S.card : ℝ) / (p : ℝ) := by positivity
    nlinarith
  have hbracket :
      τ * (1 - (S.card : ℝ) / (p : ℝ)) + (S.card : ℝ) / (p : ℝ) +
        900 * (1 - τ) * (S.card : ℝ) *
          Real.exp (-(((Nat.log 2 p - 2 : ℕ) : ℝ) * τ ^ 2) / 512) ≤
      2 * τ + (S.card : ℝ) / (p : ℝ) := by
    linarith
  exact hmix.trans (mul_le_mul_of_nonneg_left hbracket (Nat.cast_nonneg _))

/-! ## Part 4: Multiplicative-Order Orbit Bridge and Exact Polynomial Obstruction -/

/-- The doubling orbit `{2^k * x | 0 ≤ k < period M}` inside `ZMod M`. -/
noncomputable def doublingOrbit (M : ℕ) (x : ZMod M) : Finset (ZMod M) :=
  (Finset.range (period M)).image (fun k => (2 : ZMod M) ^ k * x)

/-- Every doubling orbit modulo an odd integer `M` is doubling-invariant. -/
theorem doublingOrbit_invariant {M : ℕ} (hM : Odd M) (x : ZMod M) :
    doublingInvariant (doublingOrbit M x) := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  have hk_lt : k < period M := Finset.mem_range.mp hk
  have hr_pos : 0 < period M := period_pos hM
  have hpow : (2 : ZMod M) ^ (period M) = 1 := pow_orderOf_eq_one (2 : ZMod M)
  by_cases hlast : k + 1 < period M
  · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hlast, ?_⟩
    rw [pow_succ', mul_assoc]
  · have heq : k + 1 = period M := by omega
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr_pos, ?_⟩
    calc (2 : ZMod M) ^ 0 * x
        = 1 * x := by simp
      _ = (2 : ZMod M) ^ (period M) * x := by rw [hpow]
      _ = (2 : ZMod M) ^ (k + 1) * x := by rw [heq]
      _ = (2 : ZMod M) * ((2 : ZMod M) ^ k * x) := by rw [pow_succ', mul_assoc]

/-- For odd `M` and any unit `x : ZMod M`, the doubling orbit has exact cardinality `period M`. -/
theorem doublingOrbit_card_eq_period {M : ℕ} [NeZero M] (hM : Odd M)
    {x : ZMod M} (hx : IsUnit x) :
    (doublingOrbit M x).card = period M := by
  have hunit2 : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_iff_coprime 2 M).mpr (Nat.coprime_two_left.mpr hM)
  have hinj : Set.InjOn (fun k : ℕ => (2 : ZMod M) ^ k * x) ↑(Finset.range (period M)) := by
    intro j hj k hk hjk
    have hj_lt : j < period M := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hk_lt : k < period M := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    have hpow : (2 : ZMod M) ^ j = (2 : ZMod M) ^ k := hx.mul_right_cancel hjk
    have hdvd_diff : ∀ {a b : ℕ}, a ≤ b → b < period M →
        (2 : ZMod M) ^ a = (2 : ZMod M) ^ b → a = b := by
      intro a b hab hb heq
      have hsub : (2 : ZMod M) ^ (b - a) = 1 := by
        have hmul : (2 : ZMod M) ^ a * (2 : ZMod M) ^ (b - a) = (2 : ZMod M) ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hab, mul_one, heq]
        exact (hunit2.pow a).mul_left_cancel hmul
      have hdvd : period M ∣ b - a := orderOf_dvd_of_pow_eq_one hsub
      by_contra hne
      have hpos : 0 < b - a := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    rcases le_total j k with hjk' | hkj'
    · exact hdvd_diff hjk' hk_lt hpow
    · exact (hdvd_diff hkj' hj_lt hpow.symm).symm
  unfold doublingOrbit
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- Elementary exponential lower bound on the order of `2`: for every odd `M`,
`M < 2 ^ period M`, and hence `Nat.log 2 M + 1 ≤ period M`. -/
theorem odd_lt_two_pow_period {M : ℕ} (hM : Odd M) :
    M < 2 ^ period M := by
  have hr_pos : 0 < period M := period_pos hM
  have hpow : ((2 ^ period M : ℕ) : ZMod M) = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_orderOf_eq_one (2 : ZMod M)
  have h2ge1 : 1 ≤ 2 ^ period M := Nat.one_le_pow _ _ (by decide)
  have hzero : ((2 ^ period M - 1 : ℕ) : ZMod M) = 0 := by
    rw [Nat.cast_sub h2ge1, hpow, Nat.cast_one, sub_self]
  have hdvd : M ∣ 2 ^ period M - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hpos : 0 < 2 ^ period M - 1 := by
    have : 2 ^ 1 ≤ 2 ^ period M := Nat.pow_le_pow_right (by decide) hr_pos
    omega
  have hle : M ≤ 2 ^ period M - 1 := Nat.le_of_dvd hpos hdvd
  omega

theorem log_add_one_le_period {M : ℕ} (hM : Odd M) :
    Nat.log 2 M + 1 ≤ period M := by
  have hlt := odd_lt_two_pow_period hM
  have hlog : Nat.log 2 M < period M := Nat.log_lt_of_lt_pow hM.pos.ne' hlt
  omega

/-- Fourth-order elimination for the OEIS A399658 four-modulus multiplicative-order bound:
for odd `M ≥ 9`, setting `a = period M`, `b = period (M - 2)`, `c = period (M - 4)`,
`d = period (M - 6)`, the inequality `12 + a + a*b + a*b*c + a*b*c*d ≥ M - 1` holds
automatically whenever `a * b * c * (Nat.log 2 (M - 6) + 1) ≥ M - 13`. -/
theorem a399658_four_order_of_three_order_lower {M : ℕ} (hM : Odd M) (hM9 : 9 ≤ M)
    (h3 : M - 13 ≤ period M * period (M - 2) * period (M - 4) * (Nat.log 2 (M - 6) + 1)) :
    M - 1 ≤ 12 + period M + period M * period (M - 2) +
      period M * period (M - 2) * period (M - 4) +
      period M * period (M - 2) * period (M - 4) * period (M - 6) := by
  have hM6_odd : Odd (M - 6) := by
    rcases hM with ⟨k, rfl⟩
    refine ⟨k - 3, ?_⟩
    omega
  have hd : Nat.log 2 (M - 6) + 1 ≤ period (M - 6) :=
    log_add_one_le_period hM6_odd
  have hprod : period M * period (M - 2) * period (M - 4) * (Nat.log 2 (M - 6) + 1) ≤
      period M * period (M - 2) * period (M - 4) * period (M - 6) :=
    Nat.mul_le_mul_left _ hd
  omega

/-- Antisymmetric reciprocal difference polynomial `X^D * P(X) - X^D * P(1/X)` for `deg P ≤ D`. -/
noncomputable def reciprocalDiffPoly {F : Type*} [CommRing F] (D : ℕ) (P : Polynomial F) :
    Polynomial F :=
  Polynomial.X ^ D * P -
    ∑ k ∈ Finset.range (D + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ (D - k)

/-- Degree bound for the reciprocal difference polynomial: `natDegree ≤ 2 * D` whenever
`P.natDegree ≤ D`. -/
theorem natDegree_reciprocalDiffPoly_le {F : Type*} [CommRing F] {D : ℕ} {P : Polynomial F}
    (hP : P.natDegree ≤ D) :
    (reciprocalDiffPoly D P).natDegree ≤ 2 * D := by
  unfold reciprocalDiffPoly
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have hX : (Polynomial.X ^ D : Polynomial F).natDegree ≤ D := Polynomial.natDegree_X_pow_le D
    omega
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ => ?_
    dsimp only [Function.comp_apply]
    have h1 : (Polynomial.C (P.coeff k) * Polynomial.X ^ (D - k)).natDegree ≤ D - k :=
      Polynomial.natDegree_C_mul_X_pow_le (P.coeff k) (D - k)
    omega

/-- **Exact Reciprocal-Polynomial Factor Degree Obstruction**:
over any field `F`, if `P` has `natDegree ≤ D`, `reciprocalDiffPoly D P ≠ 0`, and
`{A i | i ∈ I}` is a finite family of pairwise coprime polynomials dividing
`reciprocalDiffPoly D P`, then `∑ i ∈ I, (A i).natDegree ≤ 2 * D`. -/
theorem reciprocal_polynomial_factor_degree_le {F : Type*} [Field F] {ι : Type*}
    (I : Finset ι) (A : ι → Polynomial F) {D : ℕ} {P : Polynomial F}
    (hP : P.natDegree ≤ D) (hQ : reciprocalDiffPoly D P ≠ 0)
    (hdvd : ∀ i ∈ I, A i ∣ reciprocalDiffPoly D P)
    (hcop : Set.Pairwise (I : Set ι) (fun i j => IsCoprime (A i) (A j))) :
    ∑ i ∈ I, (A i).natDegree ≤ 2 * D := by
  have hprod_dvd : (∏ i ∈ I, A i) ∣ reciprocalDiffPoly D P :=
    Finset.prod_dvd_of_coprime hcop hdvd
  have hne : ∀ i ∈ I, A i ≠ 0 := by
    intro i hi h0
    have := hdvd i hi
    rw [h0, zero_dvd_iff] at this
    exact hQ this
  have hdeg_prod : (∏ i ∈ I, A i).natDegree = ∑ i ∈ I, (A i).natDegree :=
    Polynomial.natDegree_prod I A hne
  rw [← hdeg_prod]
  exact (Polynomial.natDegree_le_of_dvd hprod_dvd hQ).trans
    (natDegree_reciprocalDiffPoly_le hP)

/-- Four-factor specialization: any four pairwise coprime divisors `A₀, A₁, A₂, A₃` of a
nonzero reciprocal difference polynomial `X^D P(X) - X^D P(1/X)` satisfy
`deg A₀ + deg A₁ + deg A₂ + deg A₃ ≤ 2 * D`. -/
theorem a399658_four_factor_polynomial_degree_le {F : Type*} [Field F]
    {D : ℕ} {P A₀ A₁ A₂ A₃ : Polynomial F}
    (hP : P.natDegree ≤ D) (hQ : reciprocalDiffPoly D P ≠ 0)
    (hd0 : A₀ ∣ reciprocalDiffPoly D P) (hd1 : A₁ ∣ reciprocalDiffPoly D P)
    (hd2 : A₂ ∣ reciprocalDiffPoly D P) (hd3 : A₃ ∣ reciprocalDiffPoly D P)
    (h01 : IsCoprime A₀ A₁) (h02 : IsCoprime A₀ A₂) (h03 : IsCoprime A₀ A₃)
    (h12 : IsCoprime A₁ A₂) (h13 : IsCoprime A₁ A₃) (h23 : IsCoprime A₂ A₃) :
    A₀.natDegree + A₁.natDegree + A₂.natDegree + A₃.natDegree ≤ 2 * D := by
  let A : Fin 4 → Polynomial F := ![A₀, A₁, A₂, A₃]
  have hdvd : ∀ i ∈ (Finset.univ : Finset (Fin 4)), A i ∣ reciprocalDiffPoly D P := by
    intro i _
    fin_cases i <;> simpa [A] using ‹_›
  have hcop : Set.Pairwise ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))
      (fun i j => IsCoprime (A i) (A j)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
    all_goals first | exact h01 | exact h01.symm | exact h02 | exact h02.symm
                    | exact h03 | exact h03.symm | exact h12 | exact h12.symm
                    | exact h13 | exact h13.symm | exact h23 | exact h23.symm
  have h := reciprocal_polynomial_factor_degree_le (Finset.univ : Finset (Fin 4)) A hP hQ hdvd hcop
  simpa [A, Fin.sum_univ_four, add_assoc] using h

end OddModulusDoublingMixing
end GoldbachCircleToolkit
