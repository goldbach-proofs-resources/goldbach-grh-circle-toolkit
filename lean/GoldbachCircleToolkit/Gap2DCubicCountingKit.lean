/-
Copyright (c) 2026 han-gong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 1D Arithmetic-Progression & 2D Generalized Arithmetic
Progression (GAP) Cubic Counting, Doubling Preimage, Power-Saving Equivalence,
and Quantitative Moment-Barrier Toolkit.

Contents:
  - Section 1: Cubic 4th-moment energy corollary (`cubic_fourth_moment_le`)
    directly reusing `GoldbachCircleToolkit.CubicPairSumFiber.cubic_pair_sum_fiber_le`.
  - Section 2: 1D arithmetic-progression cube counting via prime-power root
    bounds and CRT (`ap_cubes_interval_card_le`, `ap_cubes_card_le`,
    `ap_cubes_range_card_le`).
  - Section 3: Exact cubic congruence modulus lifting (`cubic_cong_modulus_lower_bound`)
    and 2D GAP cubic intersection bounds (`gap2D`, `gap2d_cubes_bound`,
    `gap2d_cubes_sqrt_bound`).
  - Section 4: Universal `I_4` doubling cubic preimage bound
    (`doubling_cubic_preimage_bound`), unbalanced 2D GAP cube-difference bound
    (`gap2d_cube_diffs_bound`), and exact equivalence of power-saving past `M^(1/2)`
    for 2D GAP cubes and 2D GAP cube differences (`Gap2DCubicPowerSaving`,
    `Gap2DCubeDiffPowerSaving`, `gap2d_cubes_iff_diffs`).
  - Section 5: Quantitative sharpness and meta-barriers (`meta_barrier_c1_squares_explicit`,
    `meta_barrier_c1_squares`, `meta_barrier_c2_full_interval_lower`).

Depends ONLY on Mathlib, `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit`,
and `GoldbachCircleToolkit.CubicPairSumFiberKit`
(zero external axioms; strictly `[propext, Classical.choice, Quot.sound]`).
-/
import Mathlib
import GoldbachCircleToolkit.ArithmeticDivisorConstantsKit
import GoldbachCircleToolkit.CubicPairSumFiberKit

namespace GoldbachCircleToolkit.Gap2DCubicCounting

open Finset

/-! ## Section 1: Core Definitions, Divisor & Cubic Fourth-Moment Bridges -/

/-- Additive character phase `e(t · φ(n)) = exp(2π i · φ(n) · t)`. -/
noncomputable def phaseExp {α : Type*} (φ : α → ℤ) (t : ℝ) (n : α) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((φ n : ℤ) : ℂ) * (t : ℂ))

/-- Integer polynomial evaluation phase `n ↦ P.eval (n : ℤ)`. -/
def evalPhase (P : Polynomial ℤ) (n : ℕ) : ℤ := P.eval (n : ℤ)

/-- Ordered 4-tuples `(x, y; u, v) ∈ s^4`. -/
def Q4 {α : Type*} (s : Finset α) : Finset ((α × α) × (α × α)) :=
  (s ×ˢ s) ×ˢ (s ×ˢ s)

/-- 4-tuple linear defect `φ(x) + φ(y) - φ(u) - φ(v)`. -/
def ell {α : Type*} (φ : α → ℤ) (q : (α × α) × (α × α)) : ℤ :=
  φ q.1.1 + φ q.1.2 - φ q.2.1 - φ q.2.2

/-- Defect multiplicity `r_4(ℓ) = #{(x, y, u, v) ∈ s^4 : φ(x) + φ(y) - φ(u) - φ(v) = ℓ}`. -/
def rDefect {α : Type*} (φ : α → ℤ) (s : Finset α) (l : ℤ) : ℕ :=
  ((Q4 s).filter fun q => ell φ q = l).card

private abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

private theorem mem_Q4 {α : Type*} {s : Finset α} {q : (α × α) × (α × α)} :
    q ∈ Q4 s ↔ q.1.1 ∈ s ∧ q.1.2 ∈ s ∧ q.2.1 ∈ s ∧ q.2.2 ∈ s := by
  simp [Q4, Finset.mem_product, and_assoc]

/-- Maximum divisor count `max_{1 ≤ m ≤ N} τ(m)`. -/
def maxDivisor (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup fun m => m.divisors.card

private theorem divisors_card_le_maxDivisor {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    m.divisors.card ≤ maxDivisor N := by
  unfold maxDivisor
  exact Finset.le_sup (f := fun k : ℕ => k.divisors.card) (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)

private theorem uniform_maxDivisor (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → (maxDivisor (M ^ 3) : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C, hC, H⟩ := GoldbachCircleToolkit.divisor_card_le_rpow (δ := ε / 3) (by positivity)
  refine ⟨C, hC, fun M hM => ?_⟩
  have hne : (Finset.Icc 1 (M ^ 3)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 3 M hM⟩⟩
  obtain ⟨m, hm, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun t : ℕ => t.divisors.card)
  unfold maxDivisor
  rw [heq]
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmle : m ≤ M ^ 3 := (Finset.mem_Icc.mp hm).2
  have hbd := H m hm1
  have hmono : (m : ℝ) ^ (ε / 3) ≤ ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmle) (by positivity)
  have hpow : (((M ^ 3 : ℕ) : ℝ)) ^ (ε / 3) = (M : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg M)]
    congr 1
    norm_num
    ring
  calc
    (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ (ε / 3) := hbd
    _ ≤ C * (((M ^ 3 : ℕ) : ℝ)) ^ (ε / 3) := mul_le_mul_of_nonneg_left hmono hC.le
    _ = C * (M : ℝ) ^ ε := by rw [hpow]

private theorem divisor_sq_cube_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ D : ℤ, D.natAbs ≤ 1 * M ^ 3 →
      (2 * (D.natAbs.divisors.card : ℝ)) ^ 2 ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C₀, hC₀, hbd⟩ := GoldbachCircleToolkit.divisor_card_pow_le_rpow
    (m := 2) (δ := ε / 3) (by decide) (by positivity)
  refine ⟨4 * C₀, by positivity, fun M hM D hD => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  by_cases hD0 : D.natAbs = 0
  · simp [hD0]
    positivity
  · have hD1 : 1 ≤ D.natAbs := Nat.pos_of_ne_zero hD0
    have hDle : D.natAbs ≤ M ^ 3 := by simpa using hD
    have h1 : (D.natAbs.divisors.card : ℝ) ^ 2 ≤ C₀ * (D.natAbs : ℝ) ^ (ε / 3) := hbd D.natAbs hD1
    have h2 : (D.natAbs : ℝ) ^ (ε / 3) ≤ ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hDle) (by positivity)
    have h3 : ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (M : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
      congr 1
      norm_num
      ring
    have h4 : (2 * (D.natAbs.divisors.card : ℝ)) ^ 2 = 4 * (D.natAbs.divisors.card : ℝ) ^ 2 := by
      ring
    rw [h4]
    calc
      4 * (D.natAbs.divisors.card : ℝ) ^ 2 ≤ 4 * (C₀ * (D.natAbs : ℝ) ^ (ε / 3)) := by gcongr
      _ ≤ 4 * (C₀ * ((M ^ 3 : ℕ) : ℝ) ^ (ε / 3)) := by gcongr
      _ = 4 * C₀ * (M : ℝ) ^ ε := by rw [h3]; ring

/-- Uniform fourth-moment energy bound `E_2(P(S)) = rDefect (evalPhase P) S 0 ≤ K * M^ε * |S|^2`
for any integral cubic `P` and subset `S ⊆ Icc 1 M`, obtained directly by summing
`GoldbachCircleToolkit.CubicPairSumFiber.cubic_pair_sum_fiber_le` over the left pair. -/
theorem cubic_fourth_moment_le (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 2 ≤ M → ∀ S : Finset ℕ, S ⊆ Icc 1 M →
      (rDefect (evalPhase P) S 0 : ℝ) ≤ K * (M : ℝ) ^ ε * (S.card : ℝ) ^ 2 := by
  classical
  obtain ⟨K, hK, Hpair⟩ := GoldbachCircleToolkit.CubicPairSumFiber.cubic_pair_sum_fiber_le P hP ε hε
  refine ⟨K, hK, fun M hM S hS => ?_⟩
  let E0 := (Q4 S).filter fun q => ell (evalPhase P) q = 0
  have hfib := card_eq_sum_card_fiberwise
    (f := fun q : Quad => q.1) (s := E0) (t := S ×ˢ S)
    (fun q hq => (mem_product.mp (mem_filter.mp hq).1).1)
  have hE0 : (rDefect (evalPhase P) S 0 : ℝ) =
      ∑ p ∈ S ×ˢ S, ((E0.filter fun q => q.1 = p).card : ℝ) := by
    change (E0.card : ℝ) = _
    rw [hfib, Nat.cast_sum]
  rw [hE0]
  have hpair_bd : ∀ p ∈ S ×ˢ S,
      ((E0.filter fun q => q.1 = p).card : ℝ) ≤ K * (M : ℝ) ^ ε := by
    intro p hp
    let W : ℤ := P.eval (p.1 : ℤ) + P.eval (p.2 : ℤ)
    let Ffull := (Finset.univ : Finset (↥(Icc 1 M) × ↥(Icc 1 M))).filter
      (fun r => P.eval ((r.1 : ℕ) : ℤ) + P.eval ((r.2 : ℕ) : ℤ) = W)
    have hcard_le : (E0.filter fun q => q.1 = p).card ≤ Ffull.card := by
      refine card_le_card_of_injOn
        (fun q =>
          (if h : q.2.1 ∈ Icc 1 M then (⟨q.2.1, h⟩ : ↥(Icc 1 M)) else ⟨p.1, hS (mem_product.mp hp).1⟩,
           if h : q.2.2 ∈ Icc 1 M then (⟨q.2.2, h⟩ : ↥(Icc 1 M)) else ⟨p.2, hS (mem_product.mp hp).2⟩))
        ?_ ?_
      · intro q hq
        rw [mem_coe] at hq ⊢
        obtain ⟨hqE0, hq1⟩ := mem_filter.mp hq
        obtain ⟨hqQ4, hqell⟩ := mem_filter.mp hqE0
        obtain ⟨_, _, hu, hv⟩ := mem_Q4.mp hqQ4
        have huM : q.2.1 ∈ Icc 1 M := hS hu
        have hvM : q.2.2 ∈ Icc 1 M := hS hv
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [huM, hvM, dite_eq_left]
        dsimp only [ell, evalPhase] at hqell
        dsimp only [W]
        rw [← hq1]
        omega
      · intro a ha b hb hab
        rw [mem_coe] at ha hb
        obtain ⟨haE0, ha1⟩ := mem_filter.mp ha
        obtain ⟨hbE0, hb1⟩ := mem_filter.mp hb
        obtain ⟨_, _, hau, hav⟩ := mem_Q4.mp (mem_filter.mp haE0).1
        obtain ⟨_, _, hbu, hbv⟩ := mem_Q4.mp (mem_filter.mp hbE0).1
        have hauM : a.2.1 ∈ Icc 1 M := hS hau
        have havM : a.2.2 ∈ Icc 1 M := hS hav
        have hbuM : b.2.1 ∈ Icc 1 M := hS hbu
        have hbvM : b.2.2 ∈ Icc 1 M := hS hbv
        simp only [hauM, havM, hbuM, hbvM, dite_eq_left, Prod.mk.injEq, Subtype.mk.injEq] at hab
        exact Prod.ext (ha1.trans hb1.symm) (Prod.ext hab.1 hab.2)
    exact (Nat.cast_le.mpr hcard_le).trans (Hpair M hM W)
  calc
    ∑ p ∈ S ×ˢ S, ((E0.filter fun q => q.1 = p).card : ℝ)
        ≤ ∑ _p ∈ S ×ˢ S, (K * (M : ℝ) ^ ε) := sum_le_sum hpair_bd
    _ = ((S ×ˢ S).card : ℝ) * (K * (M : ℝ) ^ ε) := by rw [sum_const, nsmul_eq_mul]
    _ = K * (M : ℝ) ^ ε * (S.card : ℝ) ^ 2 := by rw [card_product, Nat.cast_mul]; ring

private theorem cubic_leading_ne_zero (P : Polynomial ℤ) (hP : P.natDegree = 3) :
    P.coeff 3 ≠ 0 := by
  rw [← hP, ← Polynomial.leadingCoeff]
  exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hP)

private def cubicHeight (P : Polynomial ℤ) : ℕ :=
  (P.coeff 3).natAbs + (P.coeff 2).natAbs + (P.coeff 1).natAbs + (P.coeff 0).natAbs

private theorem cubic_eval_growth (P : Polynomial ℤ) (h : P.natDegree = 3) (M x : ℕ)
    (hm : 2 ≤ M) (hx : x ≤ M) : (evalPhase P x).natAbs ≤ cubicHeight P * M ^ 3 := by
  unfold evalPhase cubicHeight
  have hev : P.eval (x : ℤ) =
      P.coeff 3 * (x : ℤ) ^ 3 + P.coeff 2 * (x : ℤ) ^ 2 + P.coeff 1 * (x : ℤ) + P.coeff 0 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
    ring
  rw [hev]
  have h1 : 1 ≤ M := by omega
  have h2 : x ^ 2 ≤ M ^ 3 := (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right h1 (by decide))
  have h3 : x ≤ M ^ 3 := hx.trans (by simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 3 by decide))
  simp only [add_mul]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ (Nat.le_mul_of_pos_right _ (by positivity)))
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3)
    · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ h2
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ h3

/-! ### Self-contained Parseval 8th-moment identity (private, used for Meta-Barriers C1/C2) -/

private theorem integral_exp_int_mul (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (1 : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        MeasureTheory.volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have he1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      have h : c * (1 : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by dsimp [c]; ring
      rw [h]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgoal : (∫ t in (0 : ℝ)..1, Complex.exp (c * (t : ℂ))) = 0 := by
      rw [hftc, Complex.ofReal_one, Complex.ofReal_zero, he1, mul_zero, Complex.exp_zero, sub_self]
    exact hgoal

private theorem intervalIntegrable_exp_int (m : ℤ) :
    IntervalIntegrable (fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (t : ℂ)))
      MeasureTheory.volume 0 1 :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1

private theorem integral_sum_exp {β : Type*} (t : Finset β) (m : β → ℤ) :
    ∫ x in (0 : ℝ)..1, ∑ p ∈ t, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m p : ℂ) * (x : ℂ)) =
      ∑ p ∈ t, (if m p = 0 then (1 : ℂ) else 0) := by
  rw [intervalIntegral.integral_finsetSum
    (f := fun p x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m p : ℂ) * (x : ℂ)))
    (h := fun p _ => intervalIntegrable_exp_int (m p))]
  exact Finset.sum_congr rfl fun p _ => integral_exp_int_mul (m p)

private theorem card_defect_eq_sum_sq {α : Type*} (s : Finset α) (φ : α → ℤ) :
    ((Q4 s ×ˢ Q4 s).filter fun p => ell φ (p.1.1, p.2.1) = ell φ (p.2.2, p.1.2)).card =
      ∑ l ∈ (Q4 s).image (ell φ), (rDefect φ s l) ^ 2 := by
  classical
  let F := (Q4 s ×ˢ Q4 s).filter fun p => ell φ (p.1.1, p.2.1) = ell φ (p.2.2, p.1.2)
  let G := (Q4 s ×ˢ Q4 s).filter fun p => ell φ p.1 = ell φ p.2
  have hFG : F.card = G.card := by
    refine Finset.card_bij (fun p _ => ((p.1.1, p.2.1), (p.2.2, p.1.2))) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hpeq⟩ := mem_filter.mp hp
      obtain ⟨h11, h12⟩ := mem_product.mp (mem_product.mp hpP).1
      obtain ⟨h21, h22⟩ := mem_product.mp (mem_product.mp hpP).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h11, h21⟩, mem_product.mpr ⟨h22, h12⟩⟩, hpeq⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.2) (Prod.ext h.1.2 h.2.1)
    · intro q hq
      obtain ⟨hqP, hqeq⟩ := mem_filter.mp hq
      obtain ⟨h11, h12⟩ := mem_product.mp (mem_product.mp hqP).1
      obtain ⟨h21, h22⟩ := mem_product.mp (mem_product.mp hqP).2
      refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h11, h22⟩, mem_product.mpr ⟨h12, h21⟩⟩, hqeq⟩
  rw [hFG]
  have hfib := card_eq_sum_card_fiberwise
    (f := fun p : ((α × α) × (α × α)) × ((α × α) × (α × α)) => ell φ p.1)
    (s := G) (t := (Q4 s).image (ell φ))
    (fun p hp => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1)
  rw [hfib]
  refine Finset.sum_congr rfl fun l _ => ?_
  let Fl := (Q4 s).filter fun q => ell φ q = l
  have heq : G.filter (fun p => ell φ p.1 = l) = Fl ×ˢ Fl := by
    ext ⟨q1, q2⟩
    simp only [G, Fl, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, he⟩, hl⟩
      exact ⟨⟨h1, hl⟩, ⟨h2, he.symm.trans hl⟩⟩
    · rintro ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩
      exact ⟨⟨⟨h1, h2⟩, hl1.trans hl2.symm⟩, hl1⟩
  rw [heq, card_product, sq]
  rfl

private theorem eighth_moment_eq_defect_sq_sum {α : Type*} (s : Finset α) (φ : α → ℤ) :
    ∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, phaseExp φ t n‖ ^ 8 =
      ∑ l ∈ (Q4 s).image (ell φ), (rDefect φ s l : ℝ) ^ 2 := by
  classical
  have hnorm8 (z : ℂ) : ((‖z‖ ^ 8 : ℝ) : ℂ) = z ^ 4 * (starRingEnd ℂ) (z ^ 4) := by
    rw [show (starRingEnd ℂ) (z ^ 4) = ((starRingEnd ℂ) z) ^ 4 by simp, ← mul_pow, Complex.mul_conj']
    push_cast
    ring
  have h4 (t : ℝ) : (∑ n ∈ s, phaseExp φ t n) ^ 4 =
      ∑ q ∈ Q4 s, phaseExp φ t q.1.1 * phaseExp φ t q.1.2 *
        (phaseExp φ t q.2.1 * phaseExp φ t q.2.2) := by
    have hsq : (∑ n ∈ s, phaseExp φ t n) ^ 2 = ∑ p ∈ s ×ˢ s, phaseExp φ t p.1 * phaseExp φ t p.2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    rfl
  have hexp (t : ℝ) : ((‖∑ n ∈ s, phaseExp φ t n‖ ^ 8 : ℝ) : ℂ) =
      ∑ p ∈ Q4 s ×ˢ Q4 s,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((ell φ (p.1.1, p.2.1) - ell φ (p.2.2, p.1.2) : ℤ) : ℂ)) * (t : ℂ)) := by
    rw [hnorm8, h4 t, map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [phaseExp, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_add, map_mul, map_intCast, map_ofNat, Complex.conj_I, Complex.conj_ofReal, ell]
    push_cast
    ring
  have hint_c : (∫ t in (0 : ℝ)..1, ((‖∑ n ∈ s, phaseExp φ t n‖ ^ 8 : ℝ) : ℂ)) =
      (((Q4 s ×ˢ Q4 s).filter fun p => ell φ (p.1.1, p.2.1) = ell φ (p.2.2, p.1.2)).card : ℂ) := by
    have hcongr : (∫ t in (0 : ℝ)..1, ((‖∑ n ∈ s, phaseExp φ t n‖ ^ 8 : ℝ) : ℂ)) =
        ∫ t in (0 : ℝ)..1, ∑ p ∈ Q4 s ×ˢ Q4 s,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((ell φ (p.1.1, p.2.1) - ell φ (p.2.2, p.1.2) : ℤ) : ℂ)) * (t : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => hexp t
    rw [hcongr, integral_sum_exp (Q4 s ×ˢ Q4 s)
      (fun p => ell φ (p.1.1, p.2.1) - ell φ (p.2.2, p.1.2))]
    have hsub : ∑ p ∈ Q4 s ×ˢ Q4 s,
        (if ell φ (p.1.1, p.2.1) - ell φ (p.2.2, p.1.2) = 0 then (1 : ℂ) else 0) =
        ∑ p ∈ Q4 s ×ˢ Q4 s,
          (if ell φ (p.1.1, p.2.1) = ell φ (p.2.2, p.1.2) then (1 : ℂ) else 0) :=
      Finset.sum_congr rfl fun p _ => by simp only [sub_eq_zero]
    rw [hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hreal : ((∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, phaseExp φ t n‖ ^ 8 : ℝ) : ℂ) =
      ((∑ l ∈ (Q4 s).image (ell φ), (rDefect φ s l : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, hint_c, card_defect_eq_sum_sq]
    simp only [Nat.cast_sum, Nat.cast_pow, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  exact Complex.ofReal_injective hreal


private theorem prime_pow_dvd_mul_or {p k : ℕ} (hp : p.Prime) {a b : ℤ}
    (hdvd : ((p ^ k : ℕ) : ℤ) ∣ a * b)
    (hnot : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ((p ^ k : ℕ) : ℤ) ∣ a ∨ ((p ^ k : ℕ) : ℤ) ∣ b := by
  by_cases ha : (p : ℤ) ∣ a
  · left
    have hb : ¬ (p : ℤ) ∣ b := fun hb => hnot ⟨ha, hb⟩
    have hcop_nat : Nat.Coprime (p ^ k) b.natAbs := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro h
      exact hb (Int.natCast_dvd.mpr h)
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) b :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
    exact hcop.dvd_of_dvd_mul_right hdvd
  · right
    have hcop_nat : Nat.Coprime (p ^ k) a.natAbs := by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro h
      exact ha (Int.natCast_dvd.mpr h)
    have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) a :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
    exact hcop.dvd_of_dvd_mul_left hdvd

private theorem cube_roots_unity_zmod_prime_pow_le (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ k)] :
    ((Finset.univ : Finset (ZMod (p ^ k))).filter fun x => x ^ 3 = 1).card ≤ 3 := by
  set S := (Finset.univ : Finset (ZMod (p ^ k))).filter fun x => x ^ 3 = 1
  by_cases hp3 : p = 3
  · subst hp3
    by_cases hk1 : k = 1
    · subst hk1
      calc
        S.card ≤ (Finset.univ : Finset (ZMod (3 ^ 1))).card := card_filter_le _ _
        _ = 3 := by simp [ZMod.card]
    · have hk2 : 2 ≤ k := by omega
      let T : Finset (ZMod (3 ^ k)) :=
        (Finset.range 3).image fun t : ℕ =>
          (1 : ZMod (3 ^ k)) + (t : ZMod (3 ^ k)) * ((3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))
      have hsub : S ⊆ T := by
        intro x hx
        have hx3 : x ^ 3 = 1 := (mem_filter.mp hx).2
        have hdvd_z : ((3 ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) ^ 3 - 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, hx3, sub_self]
        set a : ℤ := (x.val : ℤ) - 1
        have hfac : (x.val : ℤ) ^ 3 - 1 = a * (a ^ 2 + 3 * a + 3) := by
          dsimp [a]; ring
        rw [hfac] at hdvd_z
        have h3dvd_3k : (3 : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) := by
          have : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          exact_mod_cast this
        have h3a3 : (3 : ℤ) ∣ a ^ 3 := by
          have h1 : (3 : ℤ) ∣ a * (a ^ 2 + 3 * a + 3) := h3dvd_3k.trans hdvd_z
          have h2 : a * (a ^ 2 + 3 * a + 3) = a ^ 3 + 3 * (a ^ 2 + a) := by ring
          rw [h2] at h1
          have h3 : (3 : ℤ) ∣ 3 * (a ^ 2 + a) := dvd_mul_right 3 _
          have := dvd_sub h1 h3
          simpa using this
        have h3a : (3 : ℤ) ∣ a := Int.prime_three.dvd_of_dvd_pow h3a3
        obtain ⟨b, hb⟩ := h3a
        have hfac2 : a * (a ^ 2 + 3 * a + 3) = (3 * a) * (3 * b ^ 2 + 3 * b + 1) := by
          rw [hb]; ring
        rw [hfac2] at hdvd_z
        have hndvd : ¬ (3 : ℤ) ∣ (3 * b ^ 2 + 3 * b + 1) := by omega
        have hcop_nat : Nat.Coprime (3 ^ k) (3 * b ^ 2 + 3 * b + 1).natAbs := by
          refine Nat.Coprime.pow_left k ?_
          rw [Nat.prime_three.coprime_iff_not_dvd]
          intro h
          exact hndvd (Int.natCast_dvd.mpr h)
        have hcop : IsCoprime ((3 ^ k : ℕ) : ℤ) (3 * b ^ 2 + 3 * b + 1) :=
          Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
        have h3k_dvd : ((3 ^ k : ℕ) : ℤ) ∣ 3 * a := hcop.dvd_of_dvd_mul_right hdvd_z
        have hpow_eq : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
          have : 3 ^ k = 3 * 3 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
          exact_mod_cast this
        rw [hpow_eq] at h3k_dvd
        have h3km1 : ((3 ^ (k - 1) : ℕ) : ℤ) ∣ a :=
          (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h3k_dvd
        obtain ⟨m, hm⟩ := h3km1
        have hxval : (x.val : ℤ) = 1 + m * ((3 ^ (k - 1) : ℕ) : ℤ) := by
          dsimp [a] at hm
          push_cast at hm ⊢
          linarith
        let t : ℕ := (m % 3).toNat
        have ht3 : t < 3 := by
          have hm1 : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
          have hm2 : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
          omega
        refine mem_image.mpr ⟨t, mem_range.mpr ht3, ?_⟩
        have hdiff : ((3 ^ k : ℕ) : ℤ) ∣
            ((1 + (t : ℤ) * ((3 ^ (k - 1) : ℕ) : ℤ)) - (x.val : ℤ)) := by
          have ht_eq : (t : ℤ) = m % 3 := Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))
          rw [hxval, ht_eq, hpow_eq]
          have hdiv : (3 : ℤ) ∣ (m % 3 - m) := ⟨-(m / 3), by omega⟩
          obtain ⟨q, hq⟩ := hdiv
          refine ⟨q, ?_⟩
          linear_combination ((3 ^ (k - 1) : ℕ) : ℤ) * hq
        have hz : (((1 + (t : ℤ) * ((3 ^ (k - 1) : ℕ) : ℤ)) - (x.val : ℤ) : ℤ) : ZMod (3 ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiff
        simp only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val] at hz
        exact sub_eq_zero.mp hz
      calc
        S.card ≤ T.card := card_le_card hsub
        _ ≤ (Finset.range 3).card := card_image_le
        _ = 3 := card_range 3
  · have hnot3 : ¬ (p : ℤ) ∣ 3 := by
      intro h
      have h' : p ∣ 3 := by exact_mod_cast h
      rcases (Nat.dvd_prime Nat.prime_three).mp h' with h1 | h3
      · exact hp.ne_one h1
      · exact hp3 h3
    set S1 := S.filter fun x => x ^ 2 + x + 1 = 0
    have hS_sub : S ⊆ insert (1 : ZMod (p ^ k)) S1 := by
      intro x hx
      have hx3 : x ^ 3 = 1 := (mem_filter.mp hx).2
      have hdvd_z : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) ^ 3 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hx3, sub_self]
      set a : ℤ := (x.val : ℤ) - 1
      have hfac : (x.val : ℤ) ^ 3 - 1 = a * (a ^ 2 + 3 * a + 3) := by dsimp [a]; ring
      rw [hfac] at hdvd_z
      have hnot : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ (a ^ 2 + 3 * a + 3)) := by
        rintro ⟨h1, h2⟩
        have h3 : (p : ℤ) ∣ ((a ^ 2 + 3 * a + 3) - a * (a + 3)) :=
          dvd_sub h2 (h1.mul_right _)
        have : (a ^ 2 + 3 * a + 3) - a * (a + 3) = 3 := by ring
        rw [this] at h3
        exact hnot3 h3
      rcases prime_pow_dvd_mul_or hp hdvd_z hnot with h1 | h2
      · have hx1 : x = 1 := by
          have hz : ((a : ℤ) : ZMod (p ^ k)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
          dsimp [a] at hz
          push_cast at hz
          rw [ZMod.natCast_zmod_val] at hz
          exact sub_eq_zero.mp hz
        rw [hx1]
        exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_filter.mpr ⟨hx, ?_⟩)
        have h2' : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) ^ 2 + (x.val : ℤ) + 1) := by
          convert h2 using 1
          dsimp [a]; ring
        have hz : (((x.val : ℤ) ^ 2 + (x.val : ℤ) + 1 : ℤ) : ZMod (p ^ k)) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2'
        push_cast at hz
        rwa [ZMod.natCast_zmod_val] at hz
    by_cases hne : S1.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      have hx0_eq : x0 ^ 2 + x0 + 1 = 0 := (mem_filter.mp hx0).2
      have hS1_sub : S1 ⊆ ({x0, -1 - x0} : Finset (ZMod (p ^ k))) := by
        intro x hx
        have hx_eq : x ^ 2 + x + 1 = 0 := (mem_filter.mp hx).2
        have hprod : (x - x0) * (x + x0 + 1) = 0 := by
          linear_combination hx_eq - hx0_eq
        have hdvd_z : ((p ^ k : ℕ) : ℤ) ∣
            (((x.val : ℤ) - (x0.val : ℤ)) * ((x.val : ℤ) + (x0.val : ℤ) + 1)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact hprod
        have hx0_dvd : (p : ℤ) ∣ ((x0.val : ℤ) ^ 2 + (x0.val : ℤ) + 1) := by
          have hd : ((p ^ k : ℕ) : ℤ) ∣ ((x0.val : ℤ) ^ 2 + (x0.val : ℤ) + 1) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [ZMod.natCast_zmod_val]
            exact hx0_eq
          have hp_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self p (by omega)
          exact hp_pk.trans hd
        have hnot : ¬ ((p : ℤ) ∣ ((x.val : ℤ) - (x0.val : ℤ)) ∧
            (p : ℤ) ∣ ((x.val : ℤ) + (x0.val : ℤ) + 1)) := by
          rintro ⟨h1, h2⟩
          have hlin : (p : ℤ) ∣ (2 * (x0.val : ℤ) + 1) := by
            have := dvd_sub h2 h1
            convert this using 1; ring
          have hsq : (p : ℤ) ∣ (2 * (x0.val : ℤ) + 1) ^ 2 := by
            rw [sq]; exact hlin.mul_right _
          have h3 : (p : ℤ) ∣
              (4 * ((x0.val : ℤ) ^ 2 + (x0.val : ℤ) + 1) - (2 * (x0.val : ℤ) + 1) ^ 2) :=
            dvd_sub (hx0_dvd.mul_left 4) hsq
          have : 4 * ((x0.val : ℤ) ^ 2 + (x0.val : ℤ) + 1) - (2 * (x0.val : ℤ) + 1) ^ 2 = 3 := by
            ring
          rw [this] at h3
          exact hnot3 h3
        rcases prime_pow_dvd_mul_or hp hdvd_z hnot with h1 | h2
        · have hz : (((x.val : ℤ) - (x0.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
          push_cast at hz
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
          have : x = x0 := sub_eq_zero.mp hz
          simp [this]
        · have hz : (((x.val : ℤ) + (x0.val : ℤ) + 1 : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
          push_cast at hz
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
          have : x = -1 - x0 := by linear_combination hz
          simp [this]
      have hsub3 : S ⊆ ({1, x0, -1 - x0} : Finset (ZMod (p ^ k))) :=
        hS_sub.trans (insert_subset_insert 1 hS1_sub)
      calc
        S.card ≤ ({1, x0, -1 - x0} : Finset (ZMod (p ^ k))).card := card_le_card hsub3
        _ ≤ 3 := by
          calc
            ({1, x0, -1 - x0} : Finset (ZMod (p ^ k))).card
                ≤ ({x0, -1 - x0} : Finset (ZMod (p ^ k))).card + 1 := card_insert_le _ _
            _ ≤ ({-1 - x0} : Finset (ZMod (p ^ k))).card + 1 + 1 := by
                gcongr; exact card_insert_le _ _
            _ = 3 := by simp
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne] at hS_sub
      calc
        S.card ≤ ({1} : Finset (ZMod (p ^ k))).card := card_le_card hS_sub
        _ ≤ 3 := by norm_num

private theorem cube_roots_unit_zmod_prime_pow_le (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ k)] (c0 : ZMod (p ^ k)) (hc0 : IsUnit c0) :
    ((Finset.univ : Finset (ZMod (p ^ k))).filter fun x => x ^ 3 = c0).card ≤ 3 := by
  set S := (Finset.univ : Finset (ZMod (p ^ k))).filter fun x => x ^ 3 = c0
  set U := (Finset.univ : Finset (ZMod (p ^ k))).filter fun y => y ^ 3 = 1
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0_eq : x0 ^ 3 = c0 := (mem_filter.mp hx0).2
    have hx0_unit : IsUnit x0 :=
      isUnit_of_mul_isUnit_left (by rw [show x0 * x0 ^ 2 = x0 ^ 3 by ring, hx0_eq]; exact hc0)
    obtain ⟨u0, hu0⟩ := hx0_unit
    let f : ZMod (p ^ k) → ZMod (p ^ k) := fun x => x * ((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
    have hmaps : Set.MapsTo f ↑S ↑U := by
      intro x hx
      have hx_eq : x ^ 3 = c0 := (mem_filter.mp hx).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      dsimp [f]
      rw [mul_pow, hx_eq, ← hx0_eq, ← hu0, ← mul_pow]
      have hmul : (u0 : ZMod (p ^ k)) * ((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
        exact_mod_cast Units.mul_inv u0
      rw [hmul, one_pow]
    have hinj : Set.InjOn f ↑S := by
      intro x _ y _ hxy
      dsimp [f] at hxy
      have h1 := congrArg (fun z => z * (u0 : ZMod (p ^ k))) hxy
      have hmul : ((u0⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * (u0 : ZMod (p ^ k)) = 1 := by
        exact_mod_cast Units.inv_mul u0
      rw [mul_assoc, mul_assoc, hmul, mul_one, mul_one] at h1
      exact h1
    exact (card_le_card_of_injOn f hmaps hinj).trans (cube_roots_unity_zmod_prime_pow_le p k hp hk)
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

private theorem factorization_eq_of_cube_sub_dvd {p e : ℕ} (hp : p.Prime) {n c : ℤ}
    (hc_ndvd : ¬ ((p ^ e : ℕ) : ℤ) ∣ c) (hdvd : ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - c) :
    3 * n.natAbs.factorization p = c.natAbs.factorization p ∧ n ≠ 0 ∧ c ≠ 0 := by
  have hc0 : c ≠ 0 := by
    intro h; subst h; exact hc_ndvd (dvd_zero _)
  have hn0 : n ≠ 0 := by
    intro h; subst h
    have : ((p ^ e : ℕ) : ℤ) ∣ -c := by simpa using hdvd
    exact hc_ndvd (dvd_neg.mp this)
  have hna0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
  have hca0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc0
  set v := c.natAbs.factorization p
  set u := n.natAbs.factorization p
  have hve : v < e := by
    by_contra hge
    have hle : e ≤ v := not_lt.mp hge
    have h1 : p ^ e ∣ c.natAbs := (hp.pow_dvd_iff_le_factorization hca0).mpr hle
    exact hc_ndvd (Int.natCast_dvd.mpr h1)
  have h3u_eq : 3 * u = v := by
    rcases lt_trichotomy (3 * u) v with hlt | heq | hgt
    · exfalso
      have h1 : p ^ (3 * u + 1) ∣ c.natAbs :=
        (hp.pow_dvd_iff_le_factorization hca0).mpr (by omega)
      have h2 : ((p ^ (3 * u + 1) : ℕ) : ℤ) ∣ c := Int.natCast_dvd.mpr h1
      have h3 : ((p ^ (3 * u + 1) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (show 3 * u + 1 ≤ e by omega)
      have h4 : ((p ^ (3 * u + 1) : ℕ) : ℤ) ∣ n ^ 3 := by
        have := dvd_add (h3.trans hdvd) h2
        simpa using this
      have h5 : p ^ (3 * u + 1) ∣ n.natAbs ^ 3 := by
        have := Int.natCast_dvd.mp h4
        rwa [Int.natAbs_pow] at this
      have h6 : 3 * u + 1 ≤ (n.natAbs ^ 3).factorization p :=
        (hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hna0)).mp h5
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h6
      omega
    · exact heq
    · exfalso
      have h1 : p ^ (v + 1) ∣ n.natAbs ^ 3 := by
        refine (hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hna0)).mpr ?_
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        omega
      have h2 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ n ^ 3 := by
        rw [Int.natCast_dvd, Int.natAbs_pow]
        exact h1
      have h3 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (show v + 1 ≤ e by omega)
      have h4 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ c := by
        have := dvd_sub h2 (h3.trans hdvd)
        simpa using this
      have h5 : p ^ (v + 1) ∣ c.natAbs := Int.natCast_dvd.mp h4
      have h6 : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization hca0).mp h5
      omega
  exact ⟨h3u_eq, hn0, hc0⟩

open scoped Classical in
private theorem prime_pow_cube_residue_bound (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (c : ℤ) :
    ∃ e1 : ℕ, 1 ≤ e1 ∧ e1 ≤ e ∧ e ≤ 3 * e1 ∧
      ((Finset.range (p ^ e1)).filter fun r : ℕ =>
        ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧ ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - c).card ≤ 3 := by
  by_cases hc_dvd : ((p ^ e : ℕ) : ℤ) ∣ c
  · refine ⟨(e + 2) / 3, by omega, by omega, by omega, ?_⟩
    set e1 := (e + 2) / 3
    have hsub : ((Finset.range (p ^ e1)).filter fun r : ℕ =>
        ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧ ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - c) ⊆ {0} := by
      intro r hr
      obtain ⟨_, n, hmod, hdvd⟩ := mem_filter.mp hr
      have hn3 : ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 := by
        have := dvd_add hdvd hc_dvd
        simpa using this
      have hpe1_n : ((p ^ e1 : ℕ) : ℤ) ∣ n := by
        by_cases hn0 : n = 0
        · subst hn0; exact dvd_zero _
        · have hna0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
          have h1 : p ^ e ∣ n.natAbs ^ 3 := by
            have := Int.natCast_dvd.mp hn3
            rwa [Int.natAbs_pow] at this
          have h2 : e ≤ (n.natAbs ^ 3).factorization p :=
            (hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hna0)).mp h1
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2
          have h3 : p ^ e1 ∣ n.natAbs :=
            (hp.pow_dvd_iff_le_factorization hna0).mpr (by omega)
          exact Int.natCast_dvd.mpr h3
      have hr0 : (r : ℤ) = 0 := by rw [← hmod]; exact Int.emod_eq_zero_of_dvd hpe1_n
      have : r = 0 := by exact_mod_cast hr0
      simp [this]
    calc
      _ ≤ ({0} : Finset ℕ).card := card_le_card hsub
      _ ≤ 3 := by norm_num
  · have hc0 : c ≠ 0 := fun h => hc_dvd (h ▸ dvd_zero _)
    have hca0 : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc0
    set v := c.natAbs.factorization p
    have hve : v < e := by
      by_contra hge
      exact hc_dvd (Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hca0).mpr (not_lt.mp hge)))
    by_cases h3v : 3 ∣ v
    · set u := v / 3
      have hvu : v = 3 * u := by omega
      set k := e - 3 * u
      have hk1 : 1 ≤ k := by omega
      set e1 := k + u
      refine ⟨e1, by omega, by omega, by omega, ?_⟩
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have hpu_c : ((p ^ (3 * u) : ℕ) : ℤ) ∣ c := by
        rw [← hvu]
        exact Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hca0).mpr le_rfl)
      obtain ⟨c0, hc0_eq⟩ := hpu_c
      have hc0_ndvd : ¬ (p : ℤ) ∣ c0 := by
        intro hp_c0
        obtain ⟨c1, hc1⟩ := hp_c0
        have h1 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ c := by
          refine ⟨c1, ?_⟩
          rw [hc0_eq, hc1, hvu, pow_succ]
          push_cast; ring
        have h2 : p ^ (v + 1) ∣ c.natAbs := Int.natCast_dvd.mp h1
        have h3 : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization hca0).mp h2
        omega
      have hc0_unit : IsUnit (c0 : ZMod (p ^ k)) := by
        have hcop_nat : Nat.Coprime c0.natAbs (p ^ k) := by
          refine Nat.Coprime.pow_right k ?_
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro h; exact hc0_ndvd (Int.natCast_dvd.mpr h)
        have hcop : IsCoprime c0 ((p ^ k : ℕ) : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
        obtain ⟨a, b, hab⟩ := hcop
        have hz : ((a * c0 + b * ((p ^ k : ℕ) : ℤ) : ℤ) : ZMod (p ^ k)) = 1 := by
          rw [hab]; simp
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero] at hz
        exact ⟨⟨(c0 : ZMod (p ^ k)), (a : ZMod (p ^ k)), by rwa [mul_comm], hz⟩, rfl⟩
      let U := (Finset.univ : Finset (ZMod (p ^ k))).filter fun x => x ^ 3 = (c0 : ZMod (p ^ k))
      let φ : ZMod (p ^ k) → ℕ := fun x => (p ^ u * x.val) % (p ^ e1)
      have hsub : ((Finset.range (p ^ e1)).filter fun r : ℕ =>
          ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧ ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - c) ⊆
          U.image φ := by
        intro r hr
        obtain ⟨_, n, hmod, hdvd⟩ := mem_filter.mp hr
        obtain ⟨h3n, hn0, _⟩ := factorization_eq_of_cube_sub_dvd hp hc_dvd hdvd
        have hna0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
        have hnu : n.natAbs.factorization p = u := by omega
        have hpu_n : ((p ^ u : ℕ) : ℤ) ∣ n :=
          Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hna0).mpr (by omega))
        obtain ⟨m, hm⟩ := hpu_n
        have hpk_m : ((p ^ k : ℕ) : ℤ) ∣ m ^ 3 - c0 := by
          have heq_e : ((p ^ e : ℕ) : ℤ) = ((p ^ (3 * u) : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            have : p ^ e = p ^ (3 * u) * p ^ k := by rw [← pow_add]; congr 1; omega
            exact_mod_cast this
          have hfac : n ^ 3 - c = ((p ^ (3 * u) : ℕ) : ℤ) * (m ^ 3 - c0) := by
            rw [hm, hc0_eq]
            have : ((p ^ u : ℕ) : ℤ) ^ 3 = ((p ^ (3 * u) : ℕ) : ℤ) := by
              rw [← Nat.cast_pow, ← pow_mul, mul_comm]
            linear_combination m ^ 3 * this
          rw [heq_e, hfac] at hdvd
          have hpos : ((p ^ (3 * u) : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast pow_ne_zero (3 * u) hp.ne_zero
          exact (mul_dvd_mul_iff_left hpos).mp hdvd
        let x : ZMod (p ^ k) := (m : ZMod (p ^ k))
        have hxU : x ∈ U := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : ((m ^ 3 - c0 : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_m
          push_cast at hz
          exact sub_eq_zero.mp hz
        refine mem_image.mpr ⟨x, hxU, ?_⟩
        have hdiff_m : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - m) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact sub_self _
        have hdiff_n : ((p ^ e1 : ℕ) : ℤ) ∣ (((p ^ u * x.val : ℕ) : ℤ) - n) := by
          have heq1 : ((p ^ e1 : ℕ) : ℤ) = ((p ^ u : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            have : p ^ e1 = p ^ u * p ^ k := by rw [← pow_add]; congr 1; omega
            exact_mod_cast this
          rw [heq1, hm]
          have hrew : ((p ^ u * x.val : ℕ) : ℤ) - ((p ^ u : ℕ) : ℤ) * m =
              ((p ^ u : ℕ) : ℤ) * ((x.val : ℤ) - m) := by push_cast; ring
          rw [hrew]
          exact mul_dvd_mul_left _ hdiff_m
        have hmod_eq : (((p ^ u * x.val : ℕ) : ℤ)) % ((p ^ e1 : ℕ) : ℤ) =
            n % ((p ^ e1 : ℕ) : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff_n)
        rw [hmod] at hmod_eq
        dsimp [φ]
        exact_mod_cast hmod_eq
      calc
        _ ≤ (U.image φ).card := card_le_card hsub
        _ ≤ U.card := card_image_le
        _ ≤ 3 := cube_roots_unit_zmod_prime_pow_le p k hp hk1 (c0 : ZMod (p ^ k)) hc0_unit
    · refine ⟨(e + 2) / 3, by omega, by omega, by omega, ?_⟩
      have hempty : ((Finset.range (p ^ ((e + 2) / 3))).filter fun r : ℕ =>
          ∃ n : ℤ, n % ((p ^ ((e + 2) / 3) : ℕ) : ℤ) = (r : ℤ) ∧
            ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - c) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨_, n, _, hdvd⟩ := mem_filter.mp hr
        obtain ⟨h3n, _, _⟩ := factorization_eq_of_cube_sub_dvd hp hc_dvd hdvd
        exact h3v ⟨n.natAbs.factorization p, h3n.symm⟩
      rw [hempty, card_empty]
      norm_num

private theorem nat_prod_dvd_of_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {m : ℕ}
    (hcop : Set.Pairwise (↑s) fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has]
    have ha : f a ∣ m := hdvd a (mem_insert_self a s)
    have hs : (∏ i ∈ s, f i) ∣ m :=
      ih (hcop.mono (fun x hx => mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hx))))
        (fun i hi => hdvd i (mem_insert_of_mem hi))
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (mem_coe.mpr (mem_insert_self a s)) (mem_coe.mpr (mem_insert_of_mem hi))
          (fun h => has (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd ha hs

open scoped Classical in
private theorem crt_cube_residue_bound (q : ℕ) (hq : 1 ≤ q) (c : ℤ) :
    ∃ q1 : ℕ, 1 ≤ q1 ∧ q1 ∣ q ∧ q ≤ q1 ^ 3 ∧
      ((Finset.range q1).filter fun r : ℕ =>
        ∃ n : ℕ, n % q1 = r ∧ (q : ℤ) ∣ (n : ℤ) ^ 3 - c).card ≤ 3 ^ q.primeFactors.card := by
  have hex : ∀ p : ℕ, ∃ e1 : ℕ,
      (p ∈ q.primeFactors →
        1 ≤ e1 ∧ e1 ≤ q.factorization p ∧ q.factorization p ≤ 3 * e1 ∧
        ((Finset.range (p ^ e1)).filter fun r : ℕ =>
          ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧
            ((p ^ q.factorization p : ℕ) : ℤ) ∣ n ^ 3 - c).card ≤ 3) := by
    intro p
    by_cases hp : p ∈ q.primeFactors
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have he : 1 ≤ q.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
      obtain ⟨e1, h1, h2, h3, h4⟩ := prime_pow_cube_residue_bound p (q.factorization p) hprime he c
      exact ⟨e1, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  choose e1 he1 using hex
  let q1 : ℕ := ∏ p ∈ q.primeFactors, p ^ e1 p
  have hq_prod : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
  have hq1_pos : 1 ≤ q1 := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hq1_dvd : q1 ∣ q := by
    rw [← hq_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      Nat.pow_dvd_pow p (he1 p hp).2.1
  have hq_le_q13 : q ≤ q1 ^ 3 := by
    rw [← hq_prod, ← Finset.prod_pow]
    refine Finset.prod_le_prod fun p hp => ?_
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (he1 p hp).2.2.1
  let Rp : ℕ → Finset ℕ := fun p =>
    (Finset.range (p ^ e1 p)).filter fun r : ℕ =>
      ∃ n : ℤ, n % ((p ^ e1 p : ℕ) : ℤ) = (r : ℤ) ∧
        ((p ^ q.factorization p : ℕ) : ℤ) ∣ n ^ 3 - c
  let Rall := (Finset.range q1).filter fun r : ℕ =>
    ∃ n : ℕ, n % q1 = r ∧ (q : ℤ) ∣ (n : ℤ) ^ 3 - c
  let ψ : ℕ → ∀ p ∈ q.primeFactors, ℕ := fun r p _ => r % (p ^ e1 p)
  have hmaps : Set.MapsTo ψ ↑Rall ↑(q.primeFactors.pi Rp) := by
    intro r hr
    obtain ⟨_, n, hmod, hdvd⟩ := mem_filter.mp (mem_coe.mp hr)
    refine mem_coe.mpr (mem_pi.mpr fun p hp => ?_)
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpe1_pos : 0 < p ^ e1 p := pow_pos hprime.pos _
    have hpe1_dvd_q1 : p ^ e1 p ∣ q1 := Finset.dvd_prod_of_mem (fun x => x ^ e1 x) hp
    have hpe_dvd_q : p ^ q.factorization p ∣ q := by
      conv_rhs => rw [← hq_prod]
      exact Finset.dvd_prod_of_mem (fun x => x ^ q.factorization x) hp
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpe1_pos), (n : ℤ), ?_, ?_⟩
    · have h1 : r % (p ^ e1 p) = n % (p ^ e1 p) := by
        rw [← hmod, Nat.mod_mod_of_dvd _ hpe1_dvd_q1]
      dsimp [ψ]
      norm_cast
      exact h1.symm
    · exact (Int.ofNat_dvd.mpr hpe_dvd_q).trans hdvd
  have hinj : Set.InjOn ψ ↑Rall := by
    intro r1 hr1 r2 hr2 hEq
    have hr1_lt : r1 < q1 := mem_range.mp (mem_filter.mp (mem_coe.mp hr1)).1
    have hr2_lt : r2 < q1 := mem_range.mp (mem_filter.mp (mem_coe.mp hr2)).1
    have hmod_eq : ∀ p ∈ q.primeFactors, r1 % (p ^ e1 p) = r2 % (p ^ e1 p) := by
      intro p hp
      have := congrFun (congrFun hEq p) hp
      simpa [ψ] using this
    have hcop : Set.Pairwise (↑q.primeFactors) fun p1 p2 => Nat.Coprime (p1 ^ e1 p1) (p2 ^ e1 p2) := by
      intro p1 hp1 p2 hp2 hne
      have hp1' := Nat.prime_of_mem_primeFactors (mem_coe.mp hp1)
      have hp2' := Nat.prime_of_mem_primeFactors (mem_coe.mp hp2)
      exact ((Nat.coprime_primes hp1' hp2').mpr hne).pow _ _
    rcases le_total r1 r2 with hle | hle
    · have hdvd_all : ∀ p ∈ q.primeFactors, p ^ e1 p ∣ (r2 - r1) := by
        intro p hp
        have h2 : r1 ≡ r2 [MOD p ^ e1 p] := hmod_eq p hp
        exact (Nat.modEq_iff_dvd' hle).mp h2
      have hq1_sub : q1 ∣ (r2 - r1) := nat_prod_dvd_of_coprime hcop hdvd_all
      have hzero : r2 - r1 = 0 := Nat.eq_zero_of_dvd_of_lt hq1_sub (by omega)
      omega
    · have hdvd_all : ∀ p ∈ q.primeFactors, p ^ e1 p ∣ (r1 - r2) := by
        intro p hp
        have h2 : r2 ≡ r1 [MOD p ^ e1 p] := (hmod_eq p hp).symm
        exact (Nat.modEq_iff_dvd' hle).mp h2
      have hq1_sub : q1 ∣ (r1 - r2) := nat_prod_dvd_of_coprime hcop hdvd_all
      have hzero : r1 - r2 = 0 := Nat.eq_zero_of_dvd_of_lt hq1_sub (by omega)
      omega
  refine ⟨q1, hq1_pos, hq1_dvd, hq_le_q13, ?_⟩
  calc
    Rall.card ≤ (q.primeFactors.pi Rp).card := card_le_card_of_injOn ψ hmaps hinj
    _ = ∏ p ∈ q.primeFactors, (Rp p).card := card_pi _ _
    _ ≤ ∏ _p ∈ q.primeFactors, 3 :=
        Finset.prod_le_prod fun p hp => (he1 p hp).2.2.2
    _ = 3 ^ q.primeFactors.card := by rw [prod_const]

private theorem three_pow_omega_le_divisors_sq (q : ℕ) (hq : 1 ≤ q) :
    3 ^ q.primeFactors.card ≤ q.divisors.card ^ 2 := by
  have h2 : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
    rw [Nat.card_divisors (by omega), ← prod_const]
    refine Finset.prod_le_prod fun p hp => ?_
    have he : 1 ≤ q.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    omega
  calc
    3 ^ q.primeFactors.card ≤ 4 ^ q.primeFactors.card := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ q.primeFactors.card) ^ 2 := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    _ ≤ q.divisors.card ^ 2 := Nat.pow_le_pow_left h2 2

/-- Exact 1D AP cube exclusion lemma (interval-congruence form, valid for all `1 ≤ q ≤ M^3`):
the number of integers `n ∈ [1, M]` whose cube lies in `[c, c + q*M]` and satisfies `n^3 ≡ c (mod q)`
is at most `C * M^(1/3 + ε)`. -/
theorem ap_cubes_interval_card_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ q : ℕ, 1 ≤ q → q ≤ M ^ 3 → ∀ c : ℤ,
      (((Icc 1 M).filter fun n : ℕ =>
        c ≤ (n : ℤ) ^ 3 ∧ (n : ℤ) ^ 3 ≤ c + (q : ℤ) * (M : ℤ) ∧
        (q : ℤ) ∣ (n : ℤ) ^ 3 - c).card : ℝ) ≤
        C * (M : ℝ) ^ (1 / 3 + ε) := by
  classical
  obtain ⟨D, hD, HD⟩ := divisor_sq_cube_uniform ε hε
  refine ⟨2 * D, by positivity, ?_⟩
  intro M hM q hq1 hqM3 c
  set S : Finset ℕ := (Icc 1 M).filter fun n : ℕ =>
    c ≤ (n : ℤ) ^ 3 ∧ (n : ℤ) ^ 3 ≤ c + (q : ℤ) * (M : ℤ) ∧ (q : ℤ) ∣ (n : ℤ) ^ 3 - c
  by_cases hne : S.Nonempty
  · let n0 := S.min' hne
    let n1 := S.max' hne
    have hn0_mem : n0 ∈ S := min'_mem S hne
    have hn1_mem : n1 ∈ S := max'_mem S hne
    have hn0_le_n1 : n0 ≤ n1 := min'_le S n1 hn1_mem
    have hc_le : c ≤ (n0 : ℤ) ^ 3 := (mem_filter.mp hn0_mem).2.1
    have hle_cM : (n1 : ℤ) ^ 3 ≤ c + (q : ℤ) * (M : ℤ) := (mem_filter.mp hn1_mem).2.2.1
    have hdiff_cube : (n1 - n0) ^ 3 ≤ q * M := by
      have h1 : ((n1 - n0 : ℕ) : ℤ) ^ 3 ≤ (n1 : ℤ) ^ 3 - (n0 : ℤ) ^ 3 := by
        have hcast : ((n1 - n0 : ℕ) : ℤ) = (n1 : ℤ) - (n0 : ℤ) := Nat.cast_sub hn0_le_n1
        rw [hcast]
        have hnn : (0 : ℤ) ≤ 3 * (n0 : ℤ) * (n1 : ℤ) * ((n1 : ℤ) - (n0 : ℤ)) := by
          have hsub0 : (0 : ℤ) ≤ (n1 : ℤ) - (n0 : ℤ) := by
            rw [← hcast]; exact Int.natCast_nonneg _
          positivity
        linarith [show (n1 : ℤ) ^ 3 - (n0 : ℤ) ^ 3 - ((n1 : ℤ) - (n0 : ℤ)) ^ 3 =
          3 * (n0 : ℤ) * (n1 : ℤ) * ((n1 : ℤ) - (n0 : ℤ)) by ring]
      have h2 : ((n1 - n0 : ℕ) : ℤ) ^ 3 ≤ ((q * M : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast h2
    obtain ⟨q1, hq1_pos, _, hq_le_q13, hR_card⟩ := crt_cube_residue_bound q hq1 c
    let Rall := (Finset.range q1).filter fun r =>
      ∃ n : ℕ, n % q1 = r ∧ (q : ℤ) ∣ (n : ℤ) ^ 3 - c
    have hmap_S : ∀ n ∈ S, n % q1 ∈ Rall := by
      intro n hn
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (by omega)), n, rfl, (mem_filter.mp hn).2.2.2⟩
    have hfib := card_eq_sum_card_fiberwise (f := fun n => n % q1) (s := S) (t := Rall) hmap_S
    have hfiber_le : ∀ r ∈ Rall, (S.filter fun n => n % q1 = r).card ≤ (n1 - n0) / q1 + 1 := by
      intro r _
      let F := S.filter fun n => n % q1 = r
      let g : ℕ → ℕ := fun n => (n - n0) / q1
      have hmaps_g : Set.MapsTo g ↑F ↑(Finset.range ((n1 - n0) / q1 + 1)) := by
        intro n hn
        have hnS : n ∈ S := (mem_filter.mp (mem_coe.mp hn)).1
        have hn_le : n ≤ n1 := le_max' S n hnS
        have hle_div : (n - n0) / q1 ≤ (n1 - n0) / q1 := Nat.div_le_div_right (by omega)
        exact mem_coe.mpr (mem_range.mpr (by dsimp [g]; omega))
      have hinj_g : Set.InjOn g ↑F := by
        intro a ha b hb hab
        obtain ⟨haS, ha_mod⟩ := mem_filter.mp (mem_coe.mp ha)
        obtain ⟨hbS, hb_mod⟩ := mem_filter.mp (mem_coe.mp hb)
        have ha0 : n0 ≤ a := min'_le S a haS
        have hb0 : n0 ≤ b := min'_le S b hbS
        have hmod_ab : (a - n0) % q1 = (b - n0) % q1 := by
          have ha_eq : a = (a - n0) + n0 := by omega
          have hb_eq : b = (b - n0) + n0 := by omega
          have h1 : a ≡ b [MOD q1] := ha_mod.trans hb_mod.symm
          rw [ha_eq, hb_eq] at h1
          exact Nat.ModEq.add_right_cancel' n0 h1
        have hsub_eq : a - n0 = b - n0 := by
          have hda := Nat.div_add_mod (a - n0) q1
          have hdb := Nat.div_add_mod (b - n0) q1
          dsimp [g] at hab
          rw [← hda, ← hdb, hab, hmod_ab]
        omega
      calc
        F.card ≤ (Finset.range ((n1 - n0) / q1 + 1)).card := card_le_card_of_injOn g hmaps_g hinj_g
        _ = (n1 - n0) / q1 + 1 := card_range _
    have hS_nat : S.card ≤ Rall.card * ((n1 - n0) / q1 + 1) := by
      rw [hfib]
      calc
        ∑ r ∈ Rall, (S.filter fun n => n % q1 = r).card
            ≤ ∑ _r ∈ Rall, ((n1 - n0) / q1 + 1) := sum_le_sum hfiber_le
        _ = Rall.card * ((n1 - n0) / q1 + 1) := by rw [sum_const, smul_eq_mul]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hq1_rpos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_pos
    have hratio_le : ((n1 - n0 : ℕ) : ℝ) / (q1 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
      have hcube_nat : (n1 - n0) ^ 3 ≤ q1 ^ 3 * M :=
        hdiff_cube.trans (Nat.mul_le_mul_right M hq_le_q13)
      have hcube_r : (((n1 - n0 : ℕ) : ℝ) / (q1 : ℝ)) ^ (3 : ℕ) ≤ ((M : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [div_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hMpos.le]
        norm_num
        rw [div_le_iff₀ (pow_pos hq1_rpos 3)]
        have : (((n1 - n0 : ℕ) : ℝ)) ^ 3 ≤ (q1 : ℝ) ^ 3 * (M : ℝ) := by exact_mod_cast hcube_nat
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) hcube_r
    have hdiv_le : (((n1 - n0) / q1 + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (((n1 - n0) / q1 : ℕ) : ℝ) ≤ ((n1 - n0 : ℕ) : ℝ) / (q1 : ℝ) :=
        Nat.cast_div_le
      have h2 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      push_cast
      linarith
    have hR_real : (Rall.card : ℝ) ≤ D * (M : ℝ) ^ ε := by
      have h1 : Rall.card ≤ q.divisors.card ^ 2 :=
        hR_card.trans (three_pow_omega_le_divisors_sq q hq1)
      have h2 : (Rall.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 := by exact_mod_cast h1
      have h3 := HD M hM (q : ℤ) (by simpa using hqM3)
      have h4 : (q.divisors.card : ℝ) ^ 2 ≤ (2 * (q.divisors.card : ℝ)) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) q.divisors.card]
      exact h2.trans (h4.trans (by simpa using h3))
    have hS_real : (S.card : ℝ) ≤ (Rall.card : ℝ) * (((n1 - n0) / q1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hS_nat
    calc
      (S.card : ℝ) ≤ (Rall.card : ℝ) * (((n1 - n0) / q1 + 1 : ℕ) : ℝ) := hS_real
      _ ≤ (D * (M : ℝ) ^ ε) * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) := by gcongr
      _ = 2 * D * ((M : ℝ) ^ (1 / 3 : ℝ) * (M : ℝ) ^ ε) := by ring
      _ = 2 * D * (M : ℝ) ^ (1 / 3 + ε) := by rw [← Real.rpow_add hMpos]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero]
    positivity

/-- Exact 1D AP cube exclusion lemma for `{c + q * t : t ∈ Icc 1 M}` (`1 ≤ q ≤ M^2`). -/
theorem ap_cubes_card_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ q : ℕ, 1 ≤ q → q ≤ M ^ 2 → ∀ c : ℤ,
      (((Icc 1 M).filter fun n : ℕ =>
        (n : ℤ) ^ 3 ∈ (Icc 1 M).image fun t : ℕ => c + (q : ℤ) * (t : ℤ)).card : ℝ) ≤
        C * (M : ℝ) ^ (1 / 3 + ε) := by
  obtain ⟨C, hC, H⟩ := ap_cubes_interval_card_le ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM q hq1 hqM2 c
  have hqM3 : q ≤ M ^ 3 := hqM2.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hsub : ((Icc 1 M).filter fun n : ℕ =>
      (n : ℤ) ^ 3 ∈ (Icc 1 M).image fun t : ℕ => c + (q : ℤ) * (t : ℤ)) ⊆
      ((Icc 1 M).filter fun n : ℕ =>
        c ≤ (n : ℤ) ^ 3 ∧ (n : ℤ) ^ 3 ≤ c + (q : ℤ) * (M : ℤ) ∧ (q : ℤ) ∣ (n : ℤ) ^ 3 - c) := by
    intro n hn
    obtain ⟨hnI, himg⟩ := mem_filter.mp hn
    obtain ⟨t, ht, heq⟩ := mem_image.mp himg
    obtain ⟨_, htM⟩ := mem_Icc.mp ht
    refine mem_filter.mpr ⟨hnI, ?_, ?_, ?_⟩
    · have : (0 : ℤ) ≤ (q : ℤ) * (t : ℤ) := by positivity
      linarith
    · have : (q : ℤ) * (t : ℤ) ≤ (q : ℤ) * (M : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast htM) (by positivity)
      linarith
    · exact ⟨(t : ℤ), by linarith⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (H M hM q hq1 hqM3 c)

/-- Exact 1D AP cube exclusion lemma for `{c + q * t : 0 ≤ t < M}` (`1 ≤ q ≤ M^2`). -/
theorem ap_cubes_range_card_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ q : ℕ, 1 ≤ q → q ≤ M ^ 2 → ∀ c : ℤ,
      (((Icc 1 M).filter fun n : ℕ =>
        ∃ t ∈ Finset.range M, (n : ℤ) ^ 3 = c + (q : ℤ) * (t : ℤ)).card : ℝ) ≤
        C * (M : ℝ) ^ (1 / 3 + ε) := by
  obtain ⟨C, hC, H⟩ := ap_cubes_interval_card_le ε hε
  refine ⟨C, hC, ?_⟩
  intro M hM q hq1 hqM2 c
  have hqM3 : q ≤ M ^ 3 := hqM2.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hsub : ((Icc 1 M).filter fun n : ℕ =>
      ∃ t ∈ Finset.range M, (n : ℤ) ^ 3 = c + (q : ℤ) * (t : ℤ)) ⊆
      ((Icc 1 M).filter fun n : ℕ =>
        c ≤ (n : ℤ) ^ 3 ∧ (n : ℤ) ^ 3 ≤ c + (q : ℤ) * (M : ℤ) ∧ (q : ℤ) ∣ (n : ℤ) ^ 3 - c) := by
    intro n hn
    obtain ⟨hnI, t, ht, heq⟩ := mem_filter.mp hn
    have htM : t ≤ M := le_of_lt (mem_range.mp ht)
    refine mem_filter.mpr ⟨hnI, ?_, ?_, ?_⟩
    · have : (0 : ℤ) ≤ (q : ℤ) * (t : ℤ) := by positivity
      linarith
    · have : (q : ℤ) * (t : ℤ) ≤ (q : ℤ) * (M : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast htM) (by positivity)
      linarith
    · exact ⟨(t : ℤ), by linarith⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (H M hM q hq1 hqM3 c)


/-!
## Section 3: 2D GAP Definition, Exact Cubic Congruence Modulus Bound, and `M^(1/2 + ε)` Bound
-/

/-- 2D generalized arithmetic progression `{c + q1 * t1 + q2 * t2 : |t1| ≤ L1, |t2| ≤ L2}`. -/
def gap2D (c q1 q2 : ℤ) (L1 L2 : ℕ) : Finset ℤ :=
  ((Icc (-(L1 : ℤ)) L1) ×ˢ (Icc (-(L2 : ℤ)) L2)).image fun p => c + q1 * p.1 + q2 * p.2

private theorem int_emod_emod_of_dvd {a b : ℕ} (hab : a ∣ b) (n : ℤ) :
    (n % (b : ℤ)) % (a : ℤ) = n % (a : ℤ) := by
  have hdvd : (a : ℤ) ∣ n % (b : ℤ) - n := by
    have hb : (b : ℤ) ∣ n % (b : ℤ) - n := by
      refine ⟨-(n / (b : ℤ)), ?_⟩
      have hdm := Int.mul_ediv_add_emod n (b : ℤ)
      linarith
    exact (Int.ofNat_dvd.mpr hab).trans hb
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)

open scoped Classical in
private theorem prime_pow_cube_residue_bound_b1 (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (a : ℤ) :
    let v : ℕ := if ((p ^ e : ℕ) : ℤ) ∣ a then e else a.natAbs.factorization p
    ∃ e1 : ℕ, 1 ≤ e1 ∧ e1 ≤ e ∧ 3 * e ≤ 3 * e1 + 2 * v ∧
      ((Finset.range (p ^ e1)).filter fun r : ℕ =>
        ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧ ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - a).card ≤ 3 := by
  dsimp only
  by_cases ha_dvd : ((p ^ e : ℕ) : ℤ) ∣ a
  · simp only [ha_dvd, ↓reduceIte]
    refine ⟨(e + 2) / 3, by omega, by omega, by omega, ?_⟩
    set e1 := (e + 2) / 3
    have hsub : ((Finset.range (p ^ e1)).filter fun r : ℕ =>
        ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧ ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - a) ⊆ {0} := by
      intro r hr
      obtain ⟨_, n, hmod, hdvd⟩ := mem_filter.mp hr
      have hn3 : ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 := by
        have := dvd_add hdvd ha_dvd
        simpa using this
      have hpe1_n : ((p ^ e1 : ℕ) : ℤ) ∣ n := by
        by_cases hn0 : n = 0
        · subst hn0; exact dvd_zero _
        · have hna0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
          have h1 : p ^ e ∣ n.natAbs ^ 3 := by
            have := Int.natCast_dvd.mp hn3
            rwa [Int.natAbs_pow] at this
          have h2 : e ≤ (n.natAbs ^ 3).factorization p :=
            (hp.pow_dvd_iff_le_factorization (pow_ne_zero 3 hna0)).mp h1
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2
          have h3 : p ^ e1 ∣ n.natAbs :=
            (hp.pow_dvd_iff_le_factorization hna0).mpr (by omega)
          exact Int.natCast_dvd.mpr h3
      have hr0 : (r : ℤ) = 0 := by rw [← hmod]; exact Int.emod_eq_zero_of_dvd hpe1_n
      have : r = 0 := by exact_mod_cast hr0
      simp [this]
    calc
      _ ≤ ({0} : Finset ℕ).card := card_le_card hsub
      _ ≤ 3 := by norm_num
  · simp only [ha_dvd, ↓reduceIte]
    have ha0 : a ≠ 0 := fun h => ha_dvd (h ▸ dvd_zero _)
    have haa0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
    set v := a.natAbs.factorization p
    have hve : v < e := by
      by_contra hge
      exact ha_dvd (Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization haa0).mpr (not_lt.mp hge)))
    by_cases h3v : 3 ∣ v
    · set u := v / 3
      have hvu : v = 3 * u := by omega
      set k := e - 3 * u
      have hk1 : 1 ≤ k := by omega
      set e1 := k + u
      refine ⟨e1, by omega, by omega, by omega, ?_⟩
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have hpu_a : ((p ^ (3 * u) : ℕ) : ℤ) ∣ a := by
        rw [← hvu]
        exact Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization haa0).mpr le_rfl)
      obtain ⟨a0, ha0_eq⟩ := hpu_a
      have ha0_ndvd : ¬ (p : ℤ) ∣ a0 := by
        intro hp_a0
        obtain ⟨a1, ha1⟩ := hp_a0
        have h1 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ a := by
          refine ⟨a1, ?_⟩
          rw [ha0_eq, ha1, hvu, pow_succ]
          push_cast; ring
        have h2 : p ^ (v + 1) ∣ a.natAbs := Int.natCast_dvd.mp h1
        have h3 : v + 1 ≤ v := (hp.pow_dvd_iff_le_factorization haa0).mp h2
        omega
      have ha0_unit : IsUnit (a0 : ZMod (p ^ k)) := by
        have hcop_nat : Nat.Coprime a0.natAbs (p ^ k) := by
          refine Nat.Coprime.pow_right k ?_
          rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
          intro h; exact ha0_ndvd (Int.natCast_dvd.mpr h)
        have hcop : IsCoprime a0 ((p ^ k : ℕ) : ℤ) :=
          Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_nat)
        obtain ⟨x, y, hxy⟩ := hcop
        have hz : ((x * a0 + y * ((p ^ k : ℕ) : ℤ) : ℤ) : ZMod (p ^ k)) = 1 := by
          rw [hxy]; simp
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero] at hz
        exact ⟨⟨(a0 : ZMod (p ^ k)), (x : ZMod (p ^ k)), by rwa [mul_comm], hz⟩, rfl⟩
      let U := (Finset.univ : Finset (ZMod (p ^ k))).filter fun x => x ^ 3 = (a0 : ZMod (p ^ k))
      let φ : ZMod (p ^ k) → ℕ := fun x => (p ^ u * x.val) % (p ^ e1)
      have hsub : ((Finset.range (p ^ e1)).filter fun r : ℕ =>
          ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧ ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - a) ⊆
          U.image φ := by
        intro r hr
        obtain ⟨_, n, hmod, hdvd⟩ := mem_filter.mp hr
        obtain ⟨h3n, hn0, _⟩ := factorization_eq_of_cube_sub_dvd hp ha_dvd hdvd
        have hna0 : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
        have hnu : n.natAbs.factorization p = u := by omega
        have hpu_n : ((p ^ u : ℕ) : ℤ) ∣ n :=
          Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hna0).mpr (by omega))
        obtain ⟨m, hm⟩ := hpu_n
        have hpk_m : ((p ^ k : ℕ) : ℤ) ∣ m ^ 3 - a0 := by
          have heq_e : ((p ^ e : ℕ) : ℤ) = ((p ^ (3 * u) : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            have : p ^ e = p ^ (3 * u) * p ^ k := by rw [← pow_add]; congr 1; omega
            exact_mod_cast this
          have hfac : n ^ 3 - a = ((p ^ (3 * u) : ℕ) : ℤ) * (m ^ 3 - a0) := by
            rw [hm, ha0_eq]
            have : ((p ^ u : ℕ) : ℤ) ^ 3 = ((p ^ (3 * u) : ℕ) : ℤ) := by
              rw [← Nat.cast_pow, ← pow_mul, mul_comm]
            linear_combination m ^ 3 * this
          rw [heq_e, hfac] at hdvd
          have hpos : ((p ^ (3 * u) : ℕ) : ℤ) ≠ 0 := by
            exact_mod_cast pow_ne_zero (3 * u) hp.ne_zero
          exact (mul_dvd_mul_iff_left hpos).mp hdvd
        let x : ZMod (p ^ k) := (m : ZMod (p ^ k))
        have hxU : x ∈ U := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hz : ((m ^ 3 - a0 : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_m
          push_cast at hz
          exact sub_eq_zero.mp hz
        refine mem_image.mpr ⟨x, hxU, ?_⟩
        have hdiff_m : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - m) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact sub_self _
        have hdiff_n : ((p ^ e1 : ℕ) : ℤ) ∣ (((p ^ u * x.val : ℕ) : ℤ) - n) := by
          have heq1 : ((p ^ e1 : ℕ) : ℤ) = ((p ^ u : ℕ) : ℤ) * ((p ^ k : ℕ) : ℤ) := by
            have : p ^ e1 = p ^ u * p ^ k := by rw [← pow_add]; congr 1; omega
            exact_mod_cast this
          rw [heq1, hm]
          have hrew : ((p ^ u * x.val : ℕ) : ℤ) - ((p ^ u : ℕ) : ℤ) * m =
              ((p ^ u : ℕ) : ℤ) * ((x.val : ℤ) - m) := by push_cast; ring
          rw [hrew]
          exact mul_dvd_mul_left _ hdiff_m
        have hmod_eq : (((p ^ u * x.val : ℕ) : ℤ)) % ((p ^ e1 : ℕ) : ℤ) =
            n % ((p ^ e1 : ℕ) : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiff_n)
        rw [hmod] at hmod_eq
        dsimp [φ]
        exact_mod_cast hmod_eq
      calc
        _ ≤ (U.image φ).card := card_le_card hsub
        _ ≤ U.card := card_image_le
        _ ≤ 3 := cube_roots_unit_zmod_prime_pow_le p k hp hk1 (a0 : ZMod (p ^ k)) ha0_unit
    · refine ⟨e, he, le_rfl, by omega, ?_⟩
      have hempty : ((Finset.range (p ^ e)).filter fun r : ℕ =>
          ∃ n : ℤ, n % ((p ^ e : ℕ) : ℤ) = (r : ℤ) ∧
            ((p ^ e : ℕ) : ℤ) ∣ n ^ 3 - a) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨_, n, _, hdvd⟩ := mem_filter.mp hr
        obtain ⟨h3n, _, _⟩ := factorization_eq_of_cube_sub_dvd hp ha_dvd hdvd
        exact h3v ⟨n.natAbs.factorization p, h3n.symm⟩
      rw [hempty, card_empty]
      norm_num

open scoped Classical in
/-- **Lemma B.1** (exact cubic congruence modulus lower bound):
for any `q ≥ 1` and `a : ℤ` with `d = gcd(q, |a|)`, there exists `q' ∣ q` (`1 ≤ q'`) satisfying
`q^3 ≤ q'^3 * d^2` (i.e. `q' ≥ q / d^(2/3)`) such that all integer solutions to
`n^3 ≡ a [ZMOD q]` fall into at most `3 ^ ω(q)` residue classes modulo `q'`. -/
theorem cubic_cong_modulus_lower_bound (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    let d := Nat.gcd q a.natAbs
    ∃ q' : ℕ, 1 ≤ q' ∧ q' ∣ q ∧ q ^ 3 ≤ q' ^ 3 * d ^ 2 ∧
      ((Finset.range q').filter fun r : ℕ =>
        ∃ n : ℤ, n % (q' : ℤ) = (r : ℤ) ∧ n ^ 3 ≡ a [ZMOD (q : ℤ)]).card ≤
          3 ^ q.primeFactors.card := by
  dsimp only
  let d := Nat.gcd q a.natAbs
  let vp : ℕ → ℕ := fun p =>
    if ((p ^ q.factorization p : ℕ) : ℤ) ∣ a then q.factorization p else a.natAbs.factorization p
  have hex : ∀ p : ℕ, ∃ e1 : ℕ,
      (p ∈ q.primeFactors →
        1 ≤ e1 ∧ e1 ≤ q.factorization p ∧ 3 * q.factorization p ≤ 3 * e1 + 2 * vp p ∧
        ((Finset.range (p ^ e1)).filter fun r : ℕ =>
          ∃ n : ℤ, n % ((p ^ e1 : ℕ) : ℤ) = (r : ℤ) ∧
            ((p ^ q.factorization p : ℕ) : ℤ) ∣ n ^ 3 - a).card ≤ 3) := by
    intro p
    by_cases hp : p ∈ q.primeFactors
    · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have he : 1 ≤ q.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
      obtain ⟨e1, h1, h2, h3, h4⟩ := prime_pow_cube_residue_bound_b1 p (q.factorization p) hprime he a
      exact ⟨e1, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  choose e1 he1 using hex
  let q' : ℕ := ∏ p ∈ q.primeFactors, p ^ e1 p
  let d' : ℕ := ∏ p ∈ q.primeFactors, p ^ vp p
  have hq_prod : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (show q ≠ 0 by omega)
  have hq'_pos : 1 ≤ q' := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hq'_dvd : q' ∣ q := by
    rw [← hq_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
      Nat.pow_dvd_pow p (he1 p hp).2.1
  have hd'_dvd : d' ∣ d := by
    have hcop_d : Set.Pairwise (↑q.primeFactors) fun p1 p2 => Nat.Coprime (p1 ^ vp p1) (p2 ^ vp p2) := by
      intro p1 hp1 p2 hp2 hne
      have hp1' := Nat.prime_of_mem_primeFactors (mem_coe.mp hp1)
      have hp2' := Nat.prime_of_mem_primeFactors (mem_coe.mp hp2)
      exact ((Nat.coprime_primes hp1' hp2').mpr hne).pow _ _
    refine nat_prod_dvd_of_coprime hcop_d fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpe_dvd_q : p ^ q.factorization p ∣ q := by
      conv_rhs => rw [← hq_prod]
      exact Finset.dvd_prod_of_mem (fun x => x ^ q.factorization x) hp
    dsimp [vp]
    split_ifs with ha_dvd
    · exact Nat.dvd_gcd hpe_dvd_q (Int.natCast_dvd.mp ha_dvd)
    · have ha0 : a ≠ 0 := fun h => ha_dvd (h ▸ dvd_zero _)
      have haa0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha0
      have hv_le : a.natAbs.factorization p ≤ q.factorization p := by
        by_contra hgt
        exact ha_dvd (Int.natCast_dvd.mpr ((hprime.pow_dvd_iff_le_factorization haa0).mpr (by omega)))
      have hpv_q : p ^ a.natAbs.factorization p ∣ q :=
        (Nat.pow_dvd_pow p hv_le).trans hpe_dvd_q
      have hpv_a : p ^ a.natAbs.factorization p ∣ a.natAbs :=
        (hprime.pow_dvd_iff_le_factorization haa0).mpr le_rfl
      exact Nat.dvd_gcd hpv_q hpv_a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd'_le_d : d' ≤ d := Nat.le_of_dvd hd_pos hd'_dvd
  have hq3_le : q ^ 3 ≤ q' ^ 3 * d ^ 2 := by
    have hstep : q ^ 3 ≤ q' ^ 3 * d' ^ 2 := by
      rw [← hq_prod]
      dsimp [q', d']
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun p hp => ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, mul_comm (q.factorization p) 3,
        mul_comm (e1 p) 3, mul_comm (vp p) 2]
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (he1 p hp).2.2.1
    exact hstep.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd'_le_d 2))
  let Rp : ℕ → Finset ℕ := fun p =>
    (Finset.range (p ^ e1 p)).filter fun r : ℕ =>
      ∃ n : ℤ, n % ((p ^ e1 p : ℕ) : ℤ) = (r : ℤ) ∧
        ((p ^ q.factorization p : ℕ) : ℤ) ∣ n ^ 3 - a
  let Rall := (Finset.range q').filter fun r : ℕ =>
    ∃ n : ℤ, n % (q' : ℤ) = (r : ℤ) ∧ n ^ 3 ≡ a [ZMOD (q : ℤ)]
  let ψ : ℕ → ∀ p ∈ q.primeFactors, ℕ := fun r p _ => r % (p ^ e1 p)
  have hmaps : Set.MapsTo ψ ↑Rall ↑(q.primeFactors.pi Rp) := by
    intro r hr
    obtain ⟨_, n, hmod, hcong⟩ := mem_filter.mp (mem_coe.mp hr)
    refine mem_coe.mpr (mem_pi.mpr fun p hp => ?_)
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpe1_pos : 0 < p ^ e1 p := pow_pos hprime.pos _
    have hpe1_dvd_q' : p ^ e1 p ∣ q' := Finset.dvd_prod_of_mem (fun x => x ^ e1 x) hp
    have hpe_dvd_q : p ^ q.factorization p ∣ q := by
      conv_rhs => rw [← hq_prod]
      exact Finset.dvd_prod_of_mem (fun x => x ^ q.factorization x) hp
    have hdvd_q : (q : ℤ) ∣ n ^ 3 - a := Int.modEq_iff_dvd.mp hcong.symm
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpe1_pos), n, ?_, ?_⟩
    · dsimp [ψ]
      have h1 : n % ((p ^ e1 p : ℕ) : ℤ) = (n % (q' : ℤ)) % ((p ^ e1 p : ℕ) : ℤ) :=
        (int_emod_emod_of_dvd hpe1_dvd_q' n).symm
      push_cast at h1 ⊢
      rw [h1, hmod]
    · exact (Int.ofNat_dvd.mpr hpe_dvd_q).trans hdvd_q
  have hinj : Set.InjOn ψ ↑Rall := by
    intro r1 hr1 r2 hr2 hEq
    have hr1_lt : r1 < q' := mem_range.mp (mem_filter.mp (mem_coe.mp hr1)).1
    have hr2_lt : r2 < q' := mem_range.mp (mem_filter.mp (mem_coe.mp hr2)).1
    have hmod_eq : ∀ p ∈ q.primeFactors, r1 % (p ^ e1 p) = r2 % (p ^ e1 p) := by
      intro p hp
      have := congrFun (congrFun hEq p) hp
      simpa [ψ] using this
    have hcop : Set.Pairwise (↑q.primeFactors) fun p1 p2 => Nat.Coprime (p1 ^ e1 p1) (p2 ^ e1 p2) := by
      intro p1 hp1 p2 hp2 hne
      have hp1' := Nat.prime_of_mem_primeFactors (mem_coe.mp hp1)
      have hp2' := Nat.prime_of_mem_primeFactors (mem_coe.mp hp2)
      exact ((Nat.coprime_primes hp1' hp2').mpr hne).pow _ _
    rcases le_total r1 r2 with hle | hle
    · have hdvd_all : ∀ p ∈ q.primeFactors, p ^ e1 p ∣ (r2 - r1) := fun p hp =>
        (Nat.modEq_iff_dvd' hle).mp (hmod_eq p hp)
      have hq'_sub : q' ∣ (r2 - r1) := nat_prod_dvd_of_coprime hcop hdvd_all
      have hzero : r2 - r1 = 0 := Nat.eq_zero_of_dvd_of_lt hq'_sub (by omega)
      omega
    · have hdvd_all : ∀ p ∈ q.primeFactors, p ^ e1 p ∣ (r1 - r2) := fun p hp =>
        (Nat.modEq_iff_dvd' hle).mp (hmod_eq p hp).symm
      have hq'_sub : q' ∣ (r1 - r2) := nat_prod_dvd_of_coprime hcop hdvd_all
      have hzero : r1 - r2 = 0 := Nat.eq_zero_of_dvd_of_lt hq'_sub (by omega)
      omega
  refine ⟨q', hq'_pos, hq'_dvd, hq3_le, ?_⟩
  calc
    Rall.card ≤ (q.primeFactors.pi Rp).card := card_le_card_of_injOn ψ hmaps hinj
    _ = ∏ p ∈ q.primeFactors, (Rp p).card := card_pi _ _
    _ ≤ ∏ _p ∈ q.primeFactors, 3 :=
        Finset.prod_le_prod fun p hp => (he1 p hp).2.2.2
    _ = 3 ^ q.primeFactors.card := by rw [prod_const]

private theorem gap2D_natAbs (c q1 q2 : ℤ) (L1 L2 : ℕ) :
    gap2D c q1 q2 L1 L2 = gap2D c (q1.natAbs : ℤ) (q2.natAbs : ℤ) L1 L2 := by
  have hsign : ∀ q : ℤ, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (∀ t : ℤ, q * t = (q.natAbs : ℤ) * (s * t)) ∧
      (∀ t : ℤ, (q.natAbs : ℤ) * t = q * (s * t)) := by
    intro q
    rcases le_or_gt 0 q with h | h
    · have hq : (q.natAbs : ℤ) = q := by rw [Int.natCast_natAbs, abs_of_nonneg h]
      refine ⟨1, Or.inl rfl, fun t => by rw [hq]; ring, fun t => by rw [hq]; ring⟩
    · have hq : (q.natAbs : ℤ) = -q := by rw [Int.natCast_natAbs, abs_of_neg h]
      refine ⟨-1, Or.inr rfl, fun t => by rw [hq]; ring, fun t => by rw [hq]; ring⟩
  obtain ⟨s1, hs1, h1f, h1b⟩ := hsign q1
  obtain ⟨s2, hs2, h2f, h2b⟩ := hsign q2
  ext z
  simp only [gap2D, mem_image, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨t1, t2⟩, ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, rfl⟩
    refine ⟨(s1 * t1, s2 * t2), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rcases hs1 with rfl | rfl <;> omega
    · rcases hs1 with rfl | rfl <;> omega
    · rcases hs2 with rfl | rfl <;> omega
    · rcases hs2 with rfl | rfl <;> omega
    · dsimp; rw [h1f t1, h2f t2]
  · rintro ⟨⟨t1, t2⟩, ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, rfl⟩
    refine ⟨(s1 * t1, s2 * t2), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rcases hs1 with rfl | rfl <;> omega
    · rcases hs1 with rfl | rfl <;> omega
    · rcases hs2 with rfl | rfl <;> omega
    · rcases hs2 with rfl | rfl <;> omega
    · dsimp; rw [h1b t1, h2b t2]

private theorem gap2D_swap (c q1 q2 : ℤ) (L1 L2 : ℕ) :
    gap2D c q1 q2 L1 L2 = gap2D c q2 q1 L2 L1 := by
  ext z
  simp only [gap2D, mem_image, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨t1, t2⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨(t2, t1), ⟨h2, h1⟩, by ring⟩
  · rintro ⟨⟨t2, t1⟩, ⟨h2, h1⟩, rfl⟩
    exact ⟨(t1, t2), ⟨h1, h2⟩, by ring⟩

private theorem nat_log2_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ C * (M : ℝ) ^ δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 1 / (δ * Real.log 2), by positivity, fun M hM => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hpow_r : ((2 : ℝ) ^ (Nat.log 2 M)) ^ δ ≤ (M : ℝ) ^ δ :=
    Real.rpow_le_rpow (by positivity) hpow hδ.le
  have hexp_eq : ((2 : ℝ) ^ (Nat.log 2 M)) ^ δ = Real.exp (δ * Real.log 2 * (Nat.log 2 M : ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1; ring
  have hlin : δ * Real.log 2 * (Nat.log 2 M : ℝ) ≤ (M : ℝ) ^ δ := by
    have h1 := Real.add_one_le_exp (δ * Real.log 2 * (Nat.log 2 M : ℝ))
    rw [← hexp_eq] at h1
    linarith
  have hlog_le : (Nat.log 2 M : ℝ) ≤ (1 / (δ * Real.log 2)) * (M : ℝ) ^ δ := by
    have hpos : 0 < δ * Real.log 2 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
    linarith
  have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ δ := Real.one_le_rpow hM1 hδ.le
  push_cast
  linarith

private theorem nat_mod_class_interval_card_le (S : Finset ℕ) (n0 n1 q' r : ℕ) (_hq' : 1 ≤ q')
    (hbounds : ∀ n ∈ S, n0 ≤ n ∧ n ≤ n1) :
    (S.filter fun n => n % q' = r).card ≤ (n1 - n0) / q' + 1 := by
  let F := S.filter fun n => n % q' = r
  let g : ℕ → ℕ := fun n => (n - n0) / q'
  have hmaps : Set.MapsTo g ↑F ↑(Finset.range ((n1 - n0) / q' + 1)) := by
    intro n hn
    have hnS : n ∈ S := (mem_filter.mp (mem_coe.mp hn)).1
    have hn_le : n ≤ n1 := (hbounds n hnS).2
    have hle_div : (n - n0) / q' ≤ (n1 - n0) / q' := Nat.div_le_div_right (by omega)
    exact mem_coe.mpr (mem_range.mpr (by dsimp [g]; omega))
  have hinj : Set.InjOn g ↑F := by
    intro a ha b hb hab
    obtain ⟨haS, ha_mod⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hbS, hb_mod⟩ := mem_filter.mp (mem_coe.mp hb)
    have ha0 : n0 ≤ a := (hbounds a haS).1
    have hb0 : n0 ≤ b := (hbounds b hbS).1
    have hmod_ab : (a - n0) % q' = (b - n0) % q' := by
      have ha_eq : a = (a - n0) + n0 := by omega
      have hb_eq : b = (b - n0) + n0 := by omega
      have h1 : a ≡ b [MOD q'] := ha_mod.trans hb_mod.symm
      rw [ha_eq, hb_eq] at h1
      exact Nat.ModEq.add_right_cancel' n0 h1
    have hsub_eq : a - n0 = b - n0 := by
      have hda := Nat.div_add_mod (a - n0) q'
      have hdb := Nat.div_add_mod (b - n0) q'
      dsimp [g] at hab
      rw [← hda, ← hdb, hab, hmod_ab]
    omega
  calc
    F.card ≤ (Finset.range ((n1 - n0) / q' + 1)).card := card_le_card_of_injOn g hmaps hinj
    _ = (n1 - n0) / q' + 1 := card_range _

private theorem int_step_subset_card_le (T : Finset ℤ) (L2 d1 : ℕ) (hd1 : 1 ≤ d1)
    (hT_sub : T ⊆ Icc (-(L2 : ℤ)) L2)
    (hdvd : ∀ t1 ∈ T, ∀ t2 ∈ T, (d1 : ℤ) ∣ t1 - t2) :
    T.card ≤ (2 * L2) / d1 + 1 := by
  by_cases hne : T.Nonempty
  · let t0 := T.min' hne
    have ht0_mem : t0 ∈ T := min'_mem T hne
    have ht0_lo : -(L2 : ℤ) ≤ t0 := (mem_Icc.mp (hT_sub ht0_mem)).1
    let g : ℤ → ℕ := fun t => ((t - t0) / (d1 : ℤ)).toNat
    have hmaps : Set.MapsTo g ↑T ↑(Finset.range ((2 * L2) / d1 + 1)) := by
      intro t ht
      have htT : t ∈ T := mem_coe.mp ht
      have ht_ge : t0 ≤ t := min'_le T t htT
      have ht_hi : t ≤ (L2 : ℤ) := (mem_Icc.mp (hT_sub htT)).2
      have hdiff_nn : 0 ≤ t - t0 := by linarith
      have hdiff_le : t - t0 ≤ ((2 * L2 : ℕ) : ℤ) := by push_cast; linarith
      have hd1_pos : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1
      have hdiv_le : (t - t0) / (d1 : ℤ) ≤ (((2 * L2) / d1 : ℕ) : ℤ) := by
        have h1 : (t - t0) / (d1 : ℤ) ≤ ((2 * L2 : ℕ) : ℤ) / (d1 : ℤ) :=
          Int.ediv_le_ediv hd1_pos hdiff_le
        simpa [Int.natCast_ediv] using h1
      have hdiv_nn : 0 ≤ (t - t0) / (d1 : ℤ) := Int.ediv_nonneg hdiff_nn hd1_pos.le
      refine mem_coe.mpr (mem_range.mpr ?_)
      dsimp [g]
      omega
    have hinj : Set.InjOn g ↑T := by
      intro t1 ht1 t2 ht2 heq
      have ht1T : t1 ∈ T := mem_coe.mp ht1
      have ht2T : t2 ∈ T := mem_coe.mp ht2
      have h1_ge : t0 ≤ t1 := min'_le T t1 ht1T
      have h2_ge : t0 ≤ t2 := min'_le T t2 ht2T
      have hd1_pos : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1
      have hq1_nn : 0 ≤ (t1 - t0) / (d1 : ℤ) := Int.ediv_nonneg (by linarith) hd1_pos.le
      have hq2_nn : 0 ≤ (t2 - t0) / (d1 : ℤ) := Int.ediv_nonneg (by linarith) hd1_pos.le
      have hq_eq : (t1 - t0) / (d1 : ℤ) = (t2 - t0) / (d1 : ℤ) := by
        dsimp [g] at heq
        omega
      have hmul1 : (d1 : ℤ) * ((t1 - t0) / (d1 : ℤ)) = t1 - t0 :=
        Int.mul_ediv_cancel' (hdvd t1 ht1T t0 ht0_mem)
      have hmul2 : (d1 : ℤ) * ((t2 - t0) / (d1 : ℤ)) = t2 - t0 :=
        Int.mul_ediv_cancel' (hdvd t2 ht2T t0 ht0_mem)
      linarith [show t1 - t0 = t2 - t0 by rw [← hmul1, ← hmul2, hq_eq]]
    calc
      T.card ≤ (Finset.range ((2 * L2) / d1 + 1)).card := card_le_card_of_injOn g hmaps hinj
      _ = (2 * L2) / d1 + 1 := card_range _
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

open scoped Classical in
/-- Helper for Theorem B.1: fixed-`t2` slice bound on a dyadic block `n > N`. -/
private theorem gap2d_dyadic_slice_bound (M L1 q1 : ℕ) (hM : 2 ≤ M) (hL1M : L1 ≤ M)
    (hq1 : 1 ≤ q1) (N : ℝ) (hNpos : 0 < N) (c' : ℤ) (F : Finset ℕ)
    (hF : ∀ n ∈ F, N < (n : ℝ) ∧ ∃ t1 ∈ Icc (-(L1 : ℤ)) L1, (n : ℤ) ^ 3 = c' + (q1 : ℤ) * t1) :
    let d := Nat.gcd q1 c'.natAbs
    (F.card : ℝ) ≤ (q1.divisors.card : ℝ) ^ 2 *
      (1 + min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
        (2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2))) := by
  dsimp only
  set d : ℕ := Nat.gcd q1 c'.natAbs
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_le_q1 : d ≤ q1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q1 c'.natAbs)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  by_cases hne : F.Nonempty
  · let n0 := F.min' hne
    let n1 := F.max' hne
    have hn0_mem : n0 ∈ F := min'_mem F hne
    have hn1_mem : n1 ∈ F := max'_mem F hne
    have hn0_le : n0 ≤ n1 := min'_le F n1 hn1_mem
    obtain ⟨hn0_gt_N, t1_0, ht1_0, heq0⟩ := hF n0 hn0_mem
    obtain ⟨_, t1_1, ht1_1, heq1⟩ := hF n1 hn1_mem
    have hdiff_z : (n1 : ℤ) ^ 3 - (n0 : ℤ) ^ 3 ≤ 2 * (q1 : ℤ) * (L1 : ℤ) := by
      obtain ⟨h0a, h0b⟩ := mem_Icc.mp ht1_0
      obtain ⟨h1a, h1b⟩ := mem_Icc.mp ht1_1
      have hsub : (n1 : ℤ) ^ 3 - (n0 : ℤ) ^ 3 = (q1 : ℤ) * (t1_1 - t1_0) := by linarith only [heq0, heq1]
      have htd : t1_1 - t1_0 ≤ 2 * (L1 : ℤ) := by omega
      have hq1_nn : (0 : ℤ) ≤ (q1 : ℤ) := by positivity
      rw [hsub]
      exact mul_le_mul_of_nonneg_left htd hq1_nn |>.trans_eq (by ring)
    have hdiff_r : (n1 : ℝ) ^ 3 - (n0 : ℝ) ^ 3 ≤ 2 * (q1 : ℝ) * (L1 : ℝ) := by
      exact_mod_cast hdiff_z
    have hcube_gap : ((n1 - n0 : ℕ) : ℝ) ^ 3 ≤ 2 * (q1 : ℝ) * (L1 : ℝ) := by
      have hcast : ((n1 - n0 : ℕ) : ℝ) = (n1 : ℝ) - (n0 : ℝ) := Nat.cast_sub hn0_le
      have hsub_nn : (0 : ℝ) ≤ (n1 : ℝ) - (n0 : ℝ) := by rw [← hcast]; positivity
      have hnn : (0 : ℝ) ≤ 3 * (n0 : ℝ) * (n1 : ℝ) * ((n1 : ℝ) - (n0 : ℝ)) := by positivity
      have hid : (n1 : ℝ) ^ 3 - (n0 : ℝ) ^ 3 - ((n1 : ℝ) - (n0 : ℝ)) ^ 3 =
          3 * (n0 : ℝ) * (n1 : ℝ) * ((n1 : ℝ) - (n0 : ℝ)) := by ring
      rw [hcast]
      linarith only [hdiff_r, hnn, hid]
    have hlin_gap : 3 * N ^ 2 * ((n1 - n0 : ℕ) : ℝ) ≤ 2 * (q1 : ℝ) * (L1 : ℝ) := by
      have hcast : ((n1 - n0 : ℕ) : ℝ) = (n1 : ℝ) - (n0 : ℝ) := Nat.cast_sub hn0_le
      have hsub_nn : (0 : ℝ) ≤ (n1 : ℝ) - (n0 : ℝ) := by rw [← hcast]; positivity
      have h1 : 3 * (n0 : ℝ) ^ 2 * ((n1 : ℝ) - (n0 : ℝ)) ≤ (n1 : ℝ) ^ 3 - (n0 : ℝ) ^ 3 := by
        have hid : (n1 : ℝ) ^ 3 - (n0 : ℝ) ^ 3 - 3 * (n0 : ℝ) ^ 2 * ((n1 : ℝ) - (n0 : ℝ)) =
            ((n1 : ℝ) - (n0 : ℝ)) ^ 2 * ((n1 : ℝ) + 2 * (n0 : ℝ)) := by ring
        have hnn : 0 ≤ ((n1 : ℝ) - (n0 : ℝ)) ^ 2 * ((n1 : ℝ) + 2 * (n0 : ℝ)) := by positivity
        linarith only [hid, hnn]
      have hN2 : N ^ 2 ≤ (n0 : ℝ) ^ 2 := pow_le_pow_left₀ hNpos.le hn0_gt_N.le 2
      calc
        3 * N ^ 2 * ((n1 - n0 : ℕ) : ℝ)
            = 3 * N ^ 2 * ((n1 : ℝ) - (n0 : ℝ)) := by rw [hcast]
        _ ≤ 3 * (n0 : ℝ) ^ 2 * ((n1 : ℝ) - (n0 : ℝ)) := by nlinarith only [hN2, hsub_nn]
        _ ≤ (n1 : ℝ) ^ 3 - (n0 : ℝ) ^ 3 := h1
        _ ≤ 2 * (q1 : ℝ) * (L1 : ℝ) := hdiff_r
    obtain ⟨q1', hq1'_pos, _, hq13_le, hRq_card⟩ := cubic_cong_modulus_lower_bound q1 hq1 c'
    let Rq := (Finset.range q1').filter fun r : ℕ =>
      ∃ n : ℤ, n % (q1' : ℤ) = (r : ℤ) ∧ n ^ 3 ≡ c' [ZMOD (q1 : ℤ)]
    have hmap_F : ∀ n ∈ F, n % q1' ∈ Rq := by
      intro n hn
      obtain ⟨_, t1, _, heq⟩ := hF n hn
      have hcong : (n : ℤ) ^ 3 ≡ c' [ZMOD (q1 : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-t1, by linarith only [heq]⟩
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (by omega)), (n : ℤ), ?_, hcong⟩
      norm_cast
    have hfib := card_eq_sum_card_fiberwise (f := fun n => n % q1') (s := F) (t := Rq) hmap_F
    have hfb : ∀ r ∈ Rq, (F.filter fun n => n % q1' = r).card ≤ (n1 - n0) / q1' + 1 := fun r _ =>
      nat_mod_class_interval_card_le F n0 n1 q1' r hq1'_pos
        (fun n hn => ⟨min'_le F n hn, le_max' F n hn⟩)
    have hnat : F.card ≤ Rq.card * ((n1 - n0) / q1' + 1) := by
      rw [hfib]
      calc
        ∑ r ∈ Rq, (F.filter fun n => n % q1' = r).card
            ≤ ∑ _r ∈ Rq, ((n1 - n0) / q1' + 1) := sum_le_sum hfb
        _ = Rq.card * ((n1 - n0) / q1' + 1) := by rw [sum_const, smul_eq_mul]
    have hRq_div : (Rq.card : ℝ) ≤ (q1.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast hRq_card.trans (three_pow_omega_le_divisors_sq q1 hq1)
    have hq1'r_pos : (0 : ℝ) < (q1' : ℝ) := by exact_mod_cast hq1'_pos
    have hbr1 : ((n1 - n0 : ℕ) : ℝ) / (q1' : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
      have hq1_le_q1'3 : q1 ≤ q1' ^ 3 := by
        have h1 : q1 * q1 ^ 2 ≤ q1' ^ 3 * q1 ^ 2 := by
          have h2 : q1 ^ 3 ≤ q1' ^ 3 * q1 ^ 2 :=
            hq13_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd_le_q1 2))
          simpa [pow_succ, mul_comm] using h2
        exact Nat.le_of_mul_le_mul_right h1 (pow_pos hq1 2)
      have h3 : (((n1 - n0 : ℕ) : ℝ) / (q1' : ℝ)) ^ (3 : ℕ) ≤
          (2 * (M : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hMpos.le]
        norm_num
        rw [div_le_iff₀ (pow_pos hq1'r_pos 3)]
        have hq1r : (q1 : ℝ) ≤ (q1' : ℝ) ^ 3 := by exact_mod_cast hq1_le_q1'3
        have hL1r : (L1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hL1M
        have h1 : 2 * (q1 : ℝ) * (L1 : ℝ) ≤ 2 * (q1' : ℝ) ^ 3 * (M : ℝ) := by gcongr
        have h2 : (0 : ℝ) ≤ (M : ℝ) * (q1' : ℝ) ^ 3 := by positivity
        linarith only [hcube_gap, h1, h2]
      exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3
    have hbr2 : ((n1 - n0 : ℕ) : ℝ) / (q1' : ℝ) ≤
        2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2) := by
      have hq_ratio : (q1 : ℝ) / (q1' : ℝ) ≤ (d : ℝ) ^ (2 / 3 : ℝ) := by
        have h3 : ((q1 : ℝ) / (q1' : ℝ)) ^ (3 : ℕ) ≤ ((d : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
          rw [div_pow, ← Real.rpow_natCast ((d : ℝ) ^ (2 / 3 : ℝ)) 3,
            ← Real.rpow_mul (by positivity)]
          norm_num
          rw [div_le_iff₀ (pow_pos hq1'r_pos 3)]
          have : (q1 : ℝ) ^ 3 ≤ (q1' : ℝ) ^ 3 * (d : ℝ) ^ 2 := by exact_mod_cast hq13_le
          linarith only [this]
        exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3
      have hstep : ((n1 - n0 : ℕ) : ℝ) ≤ 2 * (q1 : ℝ) * (L1 : ℝ) / (3 * N ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [hlin_gap]
      calc
        ((n1 - n0 : ℕ) : ℝ) / (q1' : ℝ)
            ≤ (2 * (q1 : ℝ) * (L1 : ℝ) / (3 * N ^ 2)) / (q1' : ℝ) :=
              div_le_div_of_nonneg_right hstep hq1'r_pos.le
        _ = (2 * (L1 : ℝ) / (3 * N ^ 2)) * ((q1 : ℝ) / (q1' : ℝ)) := by ring
        _ ≤ (2 * (L1 : ℝ) / (3 * N ^ 2)) * (d : ℝ) ^ (2 / 3 : ℝ) := by gcongr
        _ = 2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2) := by ring
    have hdiv_min : (((n1 - n0) / q1' + 1 : ℕ) : ℝ) ≤
        1 + min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
          (2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2)) := by
      have h1 : (((n1 - n0) / q1' : ℕ) : ℝ) ≤ ((n1 - n0 : ℕ) : ℝ) / (q1' : ℝ) :=
        Nat.cast_div_le
      push_cast
      linarith only [h1, le_min hbr1 hbr2]
    have hreal : (F.card : ℝ) ≤ (Rq.card : ℝ) * (((n1 - n0) / q1' + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    exact hreal.trans (mul_le_mul hRq_div hdiv_min (by positivity) (by positivity))
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero]
    have hmin_nn : 0 ≤ min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
        (2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2)) := le_min (by positivity) (by positivity)
    positivity

open scoped Classical in
/-- Helper for Theorem B.1: bounding each `d ∣ q1` fiber term in a dyadic block. -/
private theorem gap2d_divisor_fiber_term (M L1 L2 q1 q2 d j : ℕ) (c : ℤ)
    (hL12 : L1 * L2 ≤ M) (hq1 : 1 ≤ q1) (hd_dvd_q1 : d ∣ q1) (X : ℝ) (hX_pos : 0 < X) :
    let g := Nat.gcd q1 q2
    let g0 := Nat.gcd g c.natAbs
    let N : ℝ := (2 : ℝ) ^ j * X
    let Td : Finset ℤ := (Icc (-(L2 : ℤ)) L2).filter fun t2 => Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs = d
    (Td.card : ℝ) * min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
      (2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2)) ≤
      2 * (M : ℝ) ^ (1 / 3 : ℝ) +
      (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j := by
  dsimp only
  let g := Nat.gcd q1 q2
  let g0 := Nat.gcd g c.natAbs
  let a1 := q1 / g
  let a2 := q2 / g
  let N : ℝ := (2 : ℝ) ^ j * X
  set Td : Finset ℤ := (Icc (-(L2 : ℤ)) L2).filter fun t2 => Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs = d
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_q1 : g ∣ q1 := Nat.gcd_dvd_left q1 q2
  have hg_dvd_q2 : g ∣ q2 := Nat.gcd_dvd_right q1 q2
  have hcop_a : Nat.Coprime a1 a2 := Nat.coprime_div_gcd_div_gcd hg1
  have hg0_pos : 1 ≤ g0 := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q1 (by omega)
  by_cases hne : Td.Nonempty
  · let d0 : ℕ := Nat.gcd d g
    let d1 : ℕ := d / d0
    have hd0_pos : 1 ≤ d0 := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd0_dvd_d : d0 ∣ d := Nat.gcd_dvd_left d g
    have hd0_dvd_g : d0 ∣ g := Nat.gcd_dvd_right d g
    have hd_eq : d0 * d1 = d := Nat.mul_div_cancel' hd0_dvd_d
    have hd1_pos : 1 ≤ d1 := Nat.div_pos (Nat.le_of_dvd hd_pos hd0_dvd_d) hd0_pos
    obtain ⟨t0, ht0⟩ := hne
    have hd0_le_g0 : d0 ≤ g0 := by
      have ht0_gcd : Nat.gcd q1 (c + (q2 : ℤ) * t0).natAbs = d := (mem_filter.mp ht0).2
      have hd_c : d ∣ (c + (q2 : ℤ) * t0).natAbs := ht0_gcd ▸ Nat.gcd_dvd_right _ _
      have hd0_cz : (d0 : ℤ) ∣ c + (q2 : ℤ) * t0 :=
        Int.natCast_dvd.mpr (hd0_dvd_d.trans hd_c)
      have hd0_q2 : (d0 : ℤ) ∣ (q2 : ℤ) * t0 :=
        (Int.ofNat_dvd.mpr (hd0_dvd_g.trans hg_dvd_q2)).mul_right t0
      have hd0_c : (d0 : ℤ) ∣ c := by
        have := dvd_sub hd0_cz hd0_q2
        simpa using this
      exact Nat.le_of_dvd hg0_pos (Nat.dvd_gcd hd0_dvd_g (Int.natCast_dvd.mp hd0_c))
    have hcop_d1 : Nat.Coprime d1 ((g / d0) * a2) := by
      have hcop1 : Nat.Coprime d1 (g / d0) := Nat.coprime_div_gcd_div_gcd hd0_pos
      have hd1_dvd_a1 : d1 ∣ a1 := by
        have hq1_eq : q1 = d0 * ((g / d0) * a1) := by
          have hg_eq : g = d0 * (g / d0) := (Nat.mul_div_cancel' hd0_dvd_g).symm
          have hq1g : q1 = g * a1 := (Nat.mul_div_cancel' hg_dvd_q1).symm
          conv_lhs => rw [hq1g, hg_eq, mul_assoc]
        have hmul : d0 * d1 ∣ d0 * ((g / d0) * a1) := by rw [hd_eq, ← hq1_eq]; exact hd_dvd_q1
        have h1 : d1 ∣ (g / d0) * a1 := (Nat.mul_dvd_mul_iff_left hd0_pos).mp hmul
        exact hcop1.dvd_of_dvd_mul_left h1
      have hcop2 : Nat.Coprime d1 a2 := hcop_a.coprime_dvd_left hd1_dvd_a1
      exact hcop1.mul_right hcop2
    have hdvd_diff : ∀ t1 ∈ Td, ∀ t2 ∈ Td, (d1 : ℤ) ∣ t1 - t2 := by
      intro t1 ht1 t2 ht2
      have hd1z : (d : ℤ) ∣ c + (q2 : ℤ) * t1 :=
        Int.natCast_dvd.mpr ((mem_filter.mp ht1).2 ▸ Nat.gcd_dvd_right _ _)
      have hd2z : (d : ℤ) ∣ c + (q2 : ℤ) * t2 :=
        Int.natCast_dvd.mpr ((mem_filter.mp ht2).2 ▸ Nat.gcd_dvd_right _ _)
      have hsub : (d : ℤ) ∣ (q2 : ℤ) * (t1 - t2) := by
        have := dvd_sub hd1z hd2z
        convert this using 1; ring
      have hq2_eq : q2 = d0 * ((g / d0) * a2) := by
        have hg_eq : g = d0 * (g / d0) := (Nat.mul_div_cancel' hd0_dvd_g).symm
        have hq2g : q2 = g * a2 := (Nat.mul_div_cancel' hg_dvd_q2).symm
        conv_lhs => rw [hq2g, hg_eq, mul_assoc]
      have hmul : ((d0 : ℤ) * (d1 : ℤ)) ∣ (d0 : ℤ) * ((((g / d0) * a2 : ℕ) : ℤ) * (t1 - t2)) := by
        have heq1 : (d : ℤ) = (d0 : ℤ) * (d1 : ℤ) := by exact_mod_cast hd_eq.symm
        have heq2 : (q2 : ℤ) = (d0 : ℤ) * (((g / d0) * a2 : ℕ) : ℤ) := by exact_mod_cast hq2_eq
        rw [heq1, heq2, mul_assoc] at hsub
        exact hsub
      have hd1_mul : (d1 : ℤ) ∣ (((g / d0) * a2 : ℕ) : ℤ) * (t1 - t2) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast (show d0 ≠ 0 by omega))).mp hmul
      have hcopz : IsCoprime (d1 : ℤ) (((g / d0) * a2 : ℕ) : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop_d1)
      exact hcopz.dvd_of_dvd_mul_left hd1_mul
    have hTd_nat : Td.card ≤ (2 * L2) / d1 + 1 :=
      int_step_subset_card_le Td L2 d1 hd1_pos (filter_subset _ _) hdvd_diff
    have hTd_real : (Td.card : ℝ) ≤ 1 + 2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ) := by
      have h1 : (((2 * L2) / d1 : ℕ) : ℝ) ≤ ((2 * L2 : ℕ) : ℝ) / (d1 : ℝ) := Nat.cast_div_le
      have hdeq_r : (d : ℝ) = (d0 : ℝ) * (d1 : ℝ) := by exact_mod_cast hd_eq.symm
      have hd0r_pos : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0_pos
      have hd1r_pos : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1_pos
      have h2 : ((2 * L2 : ℕ) : ℝ) / (d1 : ℝ) = 2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ) := by
        rw [hdeq_r]; push_cast; field_simp [hd0r_pos.ne', hd1r_pos.ne']
      have h0 : (Td.card : ℝ) ≤ (((2 * L2) / d1 + 1 : ℕ) : ℝ) := by exact_mod_cast hTd_nat
      push_cast at h0
      linarith only [h0, h1, h2]
    set A1 : ℝ := 2 * (M : ℝ) ^ (1 / 3 : ℝ)
    set A2 : ℝ := 2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2)
    have hmin_nn : 0 ≤ min A1 A2 := le_min (by positivity) (by positivity)
    have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hd0_le_d : (d0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd_pos hd0_dvd_d
    have hratio_d : (d0 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (d : ℝ) ≤ (g0 : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : (d : ℝ) ^ (2 / 3 : ℝ) / (d : ℝ) = ((d : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        rw [div_eq_iff hd_rpos.ne', eq_inv_mul_iff_mul_eq₀ (Real.rpow_pos_of_pos hd_rpos _).ne',
          ← Real.rpow_add hd_rpos]
        norm_num
      have h2 : (d0 : ℝ) ^ (1 / 3 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hd0_le_d (by norm_num)
      have h3 : (d0 : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ))⁻¹ ≤ (d0 : ℝ) * ((d0 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        gcongr
      have h4 : (d0 : ℝ) * ((d0 : ℝ) ^ (1 / 3 : ℝ))⁻¹ = (d0 : ℝ) ^ (2 / 3 : ℝ) := by
        have hd0r_pos : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0_pos
        rw [mul_inv_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hd0r_pos _).ne',
          ← Real.rpow_add hd0r_pos]
        norm_num
      have h5 : (d0 : ℝ) ^ (2 / 3 : ℝ) ≤ (g0 : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd0_le_g0) (by norm_num)
      calc
        (d0 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (d : ℝ)
            = (d0 : ℝ) * ((d : ℝ) ^ (2 / 3 : ℝ) / (d : ℝ)) := by ring
        _ = (d0 : ℝ) * ((d : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by rw [h1]
        _ ≤ (d0 : ℝ) * ((d0 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := h3
        _ = (d0 : ℝ) ^ (2 / 3 : ℝ) := h4
        _ ≤ (g0 : ℝ) ^ (2 / 3 : ℝ) := h5
    have hN2_eq : 1 / N ^ 2 = (1 / X ^ 2) * (1 / 4 : ℝ) ^ j := by
      dsimp [N]
      have h24 : ((2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
        rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
      rw [mul_pow, h24, div_pow, one_pow]
      field_simp [hX_pos.ne']
    have hterm2 : (2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ)) * A2 ≤
        (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j := by
      have hL12r : (L1 : ℝ) * (L2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hL12
      calc
        (2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ)) * A2
            = (4 / 3 : ℝ) * ((L1 : ℝ) * (L2 : ℝ)) *
                ((d0 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (d : ℝ)) * (1 / N ^ 2) := by
                dsimp [A2]; ring
        _ ≤ (4 / 3 : ℝ) * (M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) * (1 / N ^ 2) := by gcongr
        _ = (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j := by
              rw [hN2_eq]; ring
    calc
      (Td.card : ℝ) * min A1 A2
          ≤ (1 + 2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ)) * min A1 A2 :=
            mul_le_mul_of_nonneg_right hTd_real hmin_nn
      _ = min A1 A2 + (2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ)) * min A1 A2 := by ring
      _ ≤ A1 + (2 * (L2 : ℝ) * (d0 : ℝ) / (d : ℝ)) * A2 := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
      _ ≤ A1 + (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j := by
            linarith only [hterm2]
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty, Nat.cast_zero, zero_mul]
    positivity

open scoped Classical in
private theorem gap2d_cubes_bound_asymm (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
      ∀ c : ℤ, ∀ q1 q2 : ℕ, 1 ≤ q1 → q1 ≤ M ^ 3 → 1 ≤ q2 → q2 ≤ M ^ 3 →
      (((Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c (q1 : ℤ) (q2 : ℤ) L1 L2).card : ℝ) ≤
        C * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨D, hD, HD⟩ := uniform_maxDivisor (ε / 4) (by positivity)
  obtain ⟨Clog, hClog, Hlog⟩ := nat_log2_le_rpow (ε / 4) (by positivity)
  refine ⟨2 * D ^ 2 + (3 * Clog + 2 * Clog + 2) * D ^ 3 + 1, by positivity, ?_⟩
  intro M hM L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hL1M : L1 ≤ M := by nlinarith only [hL2, hL12]
  set S : Finset ℕ := (Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c (q1 : ℤ) (q2 : ℤ) L1 L2
  let g : ℕ := Nat.gcd q1 q2
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_q1 : g ∣ q1 := Nat.gcd_dvd_left q1 q2
  have hg_dvd_q2 : g ∣ q2 := Nat.gcd_dvd_right q1 q2
  have hgM : g ≤ M ^ 3 := (Nat.le_of_dvd (by omega) hg_dvd_q1).trans hq1M
  let g0 : ℕ := Nat.gcd g c.natAbs
  have hg0_pos : 1 ≤ g0 := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg0_le_g : g0 ≤ g := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left g c.natAbs)
  obtain ⟨g1, hg1_pos, _, hg3_le, hRg_card⟩ := cubic_cong_modulus_lower_bound g hg1 c
  have hg0_le_g1_3 : g0 ≤ g1 ^ 3 := by
    have h1 : g0 ^ 3 ≤ g1 ^ 3 * g0 ^ 2 :=
      (Nat.pow_le_pow_left hg0_le_g 3).trans hg3_le
    have h2 : g0 * g0 ^ 2 ≤ g1 ^ 3 * g0 ^ 2 := by
      simpa [pow_succ, mul_comm] using h1
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos hg0_pos 2)
  have hg0r_pos : (0 : ℝ) < (g0 : ℝ) := by exact_mod_cast hg0_pos
  have hg1r_pos : (0 : ℝ) < (g1 : ℝ) := by exact_mod_cast hg1_pos
  have hg0_g1_ratio : (g0 : ℝ) ^ (2 / 3 : ℝ) ≤ (g1 : ℝ) ^ 2 := by
    have hpow : ((g0 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((g1 : ℝ) ^ 2) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast ((g0 : ℝ) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hg0r_pos.le]
      norm_num
      have h2 : (g0 : ℝ) ^ 2 ≤ ((g1 : ℝ) ^ 3) ^ 2 :=
        pow_le_pow_left₀ hg0r_pos.le (by exact_mod_cast hg0_le_g1_3) 2
      linarith only [h2, show ((g1 : ℝ) ^ 2) ^ 3 = ((g1 : ℝ) ^ 3) ^ 2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) hpow
  let X : ℝ := ((M : ℝ) * (g1 : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 3 : ℝ)
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have hg1_ge1 : (1 : ℝ) ≤ (g1 : ℝ) := by exact_mod_cast hg1_pos
    have hg0_ge1 : (1 : ℝ) ≤ (g0 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hg0_pos) (by norm_num)
    have hrad : (1 : ℝ) ≤ (M : ℝ) * (g1 : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1r hg1_ge1) hg0_ge1
    exact Real.one_le_rpow hrad (by norm_num)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
  have hX3 : X ^ (3 : ℕ) = (M : ℝ) * (g1 : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hX_div_g1 : X / (g1 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
    have h3 : (X / (g1 : ℝ)) ^ (3 : ℕ) ≤ ((M : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
      rw [div_pow, hX3, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hMpos.le]
      norm_num
      rw [div_le_iff₀ (pow_pos hg1r_pos 3)]
      have hstep : (M : ℝ) * (g1 : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) ≤ (M : ℝ) * (g1 : ℝ) * (g1 : ℝ) ^ 2 := by
        gcongr
      linarith only [hstep]
    exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) h3
  have hMg0_div_X2 : (M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2 ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by
    have heq : (M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2 = X / (g1 : ℝ) := by
      rw [div_eq_div_iff (pow_pos hX_pos 2).ne' hg1r_pos.ne']
      linarith only [hX3]
    rw [heq]
    exact hX_div_g1
  let S_lo : Finset ℕ := S.filter fun n : ℕ => (n : ℝ) ≤ X
  let S_hi : Finset ℕ := S.filter fun n : ℕ => X < (n : ℝ)
  have hS_split : S.card ≤ S_lo.card + S_hi.card := by
    have hsub : S ⊆ S_lo ∪ S_hi := by
      intro n hn
      rcases le_or_gt (n : ℝ) X with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hn, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  -- Small n ≤ X
  have hS_lo_le : (S_lo.card : ℝ) ≤ 2 * (g.divisors.card : ℝ) ^ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
    let Rg := (Finset.range g1).filter fun r : ℕ =>
      ∃ n : ℤ, n % (g1 : ℤ) = (r : ℤ) ∧ n ^ 3 ≡ c [ZMOD (g : ℤ)]
    have hmap : ∀ n ∈ S_lo, n % g1 ∈ Rg := by
      intro n hn
      have hnS : n ∈ S := (mem_filter.mp hn).1
      obtain ⟨⟨t1, t2⟩, _, heq⟩ := mem_image.mp (mem_filter.mp hnS).2
      have hcong : (n : ℤ) ^ 3 ≡ c [ZMOD (g : ℤ)] := by
        refine Int.modEq_iff_dvd.mpr ?_
        have hd1 : (g : ℤ) ∣ (q1 : ℤ) := Int.ofNat_dvd.mpr hg_dvd_q1
        have hd2 : (g : ℤ) ∣ (q2 : ℤ) := Int.ofNat_dvd.mpr hg_dvd_q2
        have hsub_eq : c - (n : ℤ) ^ 3 = -((q1 : ℤ) * t1 + (q2 : ℤ) * t2) := by
          dsimp at heq; linarith only [heq]
        rw [hsub_eq]
        exact dvd_neg.mpr (dvd_add (hd1.mul_right t1) (hd2.mul_right t2))
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (by omega)), (n : ℤ), ?_, hcong⟩
      norm_cast
    have hfib := card_eq_sum_card_fiberwise (f := fun n => n % g1) (s := S_lo) (t := Rg) hmap
    have hfb : ∀ r ∈ Rg, (S_lo.filter fun n => n % g1 = r).card ≤ Nat.floor X / g1 + 1 := fun r _ => by
      simpa using nat_mod_class_interval_card_le S_lo 0 (Nat.floor X) g1 r hg1_pos
        (fun n hn => ⟨Nat.zero_le n, Nat.le_floor (mem_filter.mp hn).2⟩)
    have hnat : S_lo.card ≤ Rg.card * (Nat.floor X / g1 + 1) := by
      rw [hfib]
      calc
        ∑ r ∈ Rg, (S_lo.filter fun n => n % g1 = r).card
            ≤ ∑ _r ∈ Rg, (Nat.floor X / g1 + 1) := sum_le_sum hfb
        _ = Rg.card * (Nat.floor X / g1 + 1) := by rw [sum_const, smul_eq_mul]
    have hRg_div : (Rg.card : ℝ) ≤ (g.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast hRg_card.trans (three_pow_omega_le_divisors_sq g hg1)
    have hfl : ((Nat.floor X / g1 + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : ((Nat.floor X / g1 : ℕ) : ℝ) ≤ (Nat.floor X : ℝ) / (g1 : ℝ) := Nat.cast_div_le
      have h2 : (Nat.floor X : ℝ) / (g1 : ℝ) ≤ X / (g1 : ℝ) :=
        div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) hg1r_pos.le
      have h4 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hM1r (by norm_num)
      push_cast
      linarith only [h1, h2, hX_div_g1, h4]
    have hreal : (S_lo.card : ℝ) ≤ (Rg.card : ℝ) * ((Nat.floor X / g1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc
      (S_lo.card : ℝ) ≤ (Rg.card : ℝ) * ((Nat.floor X / g1 + 1 : ℕ) : ℝ) := hreal
      _ ≤ (g.divisors.card : ℝ) ^ 2 * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) := by gcongr
      _ = 2 * (g.divisors.card : ℝ) ^ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by ring
  -- Large n > X via dyadic shells
  let K : ℕ := Nat.log 2 M + 1
  let B : ℕ → Finset ℕ := fun j =>
    S_hi.filter fun n : ℕ => (2 : ℝ) ^ j * X < (n : ℝ) ∧ (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) * X
  have hcov : S_hi ⊆ (Finset.range K).biUnion B := by
    intro n hn
    have hnS : n ∈ S := (mem_filter.mp hn).1
    have hnX : X < (n : ℝ) := (mem_filter.mp hn).2
    have hnM : n ≤ M := (mem_Icc.mp (mem_filter.mp hnS).1).2
    have hltK : (n : ℝ) ≤ (2 : ℝ) ^ K * X := by
      have h1 : M < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) M
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast (le_of_lt (lt_of_le_of_lt hnM h1))
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
      nlinarith only [h2, hX_ge1, h2pos]
    have hex : ∃ j : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) * X := ⟨Nat.log 2 M, hltK⟩
    let j := Nat.find hex
    have hj_hi : (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) * X := Nat.find_spec hex
    have hj_le : j ≤ Nat.log 2 M := Nat.find_min' hex hltK
    have hj_lo : (2 : ℝ) ^ j * X < (n : ℝ) := by
      cases hj_eq : j with
      | zero => simpa using hnX
      | succ m =>
        have hnot := Nat.find_min hex (show m < Nat.find hex by omega)
        exact lt_of_not_ge hnot
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨hn, hj_lo, hj_hi⟩⟩
  have hblock : ∀ j ∈ Finset.range K,
      ((B j).card : ℝ) ≤ (q1.divisors.card : ℝ) ^ 2 *
        (3 * (L2 : ℝ) + (q1.divisors.card : ℝ) *
          (2 * (M : ℝ) ^ (1 / 3 : ℝ) +
            (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j)) := by
    intro j _
    let N : ℝ := (2 : ℝ) ^ j * X
    have hNpos : 0 < N := by positivity
    let I2 : Finset ℤ := Icc (-(L2 : ℤ)) L2
    let Bt2 : ℤ → Finset ℕ := fun t2 =>
      (B j).filter fun n : ℕ => ∃ t1 ∈ Icc (-(L1 : ℤ)) L1,
        (n : ℤ) ^ 3 = c + (q1 : ℤ) * t1 + (q2 : ℤ) * t2
    have hB_cov : B j ⊆ I2.biUnion Bt2 := by
      intro n hn
      have hnS : n ∈ S := (mem_filter.mp (mem_filter.mp hn).1).1
      obtain ⟨⟨t1, t2⟩, hp, heq⟩ := mem_image.mp (mem_filter.mp hnS).2
      obtain ⟨ht1, ht2⟩ := mem_product.mp hp
      exact mem_biUnion.mpr ⟨t2, ht2, mem_filter.mpr ⟨hn, t1, ht1, heq.symm⟩⟩
    have hslice : ∀ t2 ∈ I2,
        ((Bt2 t2).card : ℝ) ≤ (q1.divisors.card : ℝ) ^ 2 *
          (1 + min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
            (2 * (L1 : ℝ) * ((Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
              (3 * N ^ 2))) := fun t2 _ =>
      gap2d_dyadic_slice_bound M L1 q1 hM hL1M hq1 N hNpos (c + (q2 : ℤ) * t2) (Bt2 t2)
        (fun n hn => by
          obtain ⟨hnB, t1, ht1, heq⟩ := mem_filter.mp hn
          exact ⟨(mem_filter.mp hnB).2.1, t1, ht1, by linarith only [heq]⟩)
    let Td : ℕ → Finset ℤ := fun d => I2.filter fun t2 => Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs = d
    have hmap_I2 : ∀ t2 ∈ I2, Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs ∈ q1.divisors := fun t2 _ =>
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q1 _, by omega⟩
    have hI2_card : (I2.card : ℝ) ≤ 3 * (L2 : ℝ) := by
      have hc : I2.card = 2 * L2 + 1 := by
        dsimp [I2]
        rw [Int.card_Icc]
        omega
      rw [hc]
      have hL2r : (1 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2
      push_cast
      linarith only [hL2r]
    calc
      ((B j).card : ℝ)
          ≤ ((I2.biUnion Bt2).card : ℝ) := by exact_mod_cast card_le_card hB_cov
      _ ≤ ∑ t2 ∈ I2, ((Bt2 t2).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ t2 ∈ I2, (q1.divisors.card : ℝ) ^ 2 *
            (1 + min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
              (2 * (L1 : ℝ) * ((Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
                (3 * N ^ 2))) := sum_le_sum hslice
      _ = (q1.divisors.card : ℝ) ^ 2 *
            ((I2.card : ℝ) + ∑ t2 ∈ I2, min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
              (2 * (L1 : ℝ) * ((Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs : ℕ) : ℝ) ^ (2 / 3 : ℝ) /
                (3 * N ^ 2))) := by
            rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      _ = (q1.divisors.card : ℝ) ^ 2 *
            ((I2.card : ℝ) + ∑ d ∈ q1.divisors, ((Td d).card : ℝ) *
              min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
                (2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2))) := by
            congr 2
            rw [← sum_fiberwise_of_maps_to' (s := I2) (t := q1.divisors)
              (g := fun t2 => Nat.gcd q1 (c + (q2 : ℤ) * t2).natAbs)
              (f := fun d : ℕ => min (2 * (M : ℝ) ^ (1 / 3 : ℝ))
                (2 * (L1 : ℝ) * (d : ℝ) ^ (2 / 3 : ℝ) / (3 * N ^ 2)))
              hmap_I2]
            refine sum_congr rfl fun d _ => ?_
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (q1.divisors.card : ℝ) ^ 2 *
            (3 * (L2 : ℝ) + ∑ _d ∈ q1.divisors,
              (2 * (M : ℝ) ^ (1 / 3 : ℝ) +
                (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hI2_card ?_) (sq_nonneg _)
            exact sum_le_sum fun d hd =>
              gap2d_divisor_fiber_term M L1 L2 q1 q2 d j c hL12 hq1 (Nat.mem_divisors.mp hd).1 X hX_pos
      _ = (q1.divisors.card : ℝ) ^ 2 *
            (3 * (L2 : ℝ) + (q1.divisors.card : ℝ) *
              (2 * (M : ℝ) ^ (1 / 3 : ℝ) +
                (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j)) := by
            rw [sum_const, nsmul_eq_mul]
  have hgeom : ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
    have hrew : ((1 / 4 : ℝ) ^ K - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ K) := by ring
    rw [hrew]
    linarith only [hnn]
  have hS_hi_le : (S_hi.card : ℝ) ≤
      (q1.divisors.card : ℝ) ^ 3 *
        ((K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) := by
    have hq1d1 : (1 : ℝ) ≤ (q1.divisors.card : ℝ) := by
      have : 1 ≤ q1.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    calc
      (S_hi.card : ℝ)
          ≤ (((Finset.range K).biUnion B).card : ℝ) := by exact_mod_cast card_le_card hcov
      _ ≤ ∑ j ∈ Finset.range K, ((B j).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range K, (q1.divisors.card : ℝ) ^ 2 *
            (3 * (L2 : ℝ) + (q1.divisors.card : ℝ) *
              (2 * (M : ℝ) ^ (1 / 3 : ℝ) +
                (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) * (1 / 4 : ℝ) ^ j)) :=
            sum_le_sum hblock
      _ = (q1.divisors.card : ℝ) ^ 2 *
            ((K : ℝ) * (3 * (L2 : ℝ)) +
              (q1.divisors.card : ℝ) * ((K : ℝ) * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) +
                (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) *
                  ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j)) := by
            simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
            ring
      _ ≤ (q1.divisors.card : ℝ) ^ 3 *
            ((K : ℝ) * (3 * (L2 : ℝ)) +
              (K : ℝ) * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) +
              (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (4 / 3 : ℝ)) := by
            have hsum_le : (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) *
                ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j ≤
                (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (4 / 3 : ℝ) := by gcongr
            have hK3L2 : (q1.divisors.card : ℝ) ^ 2 * ((K : ℝ) * (3 * (L2 : ℝ))) ≤
                (q1.divisors.card : ℝ) ^ 3 * ((K : ℝ) * (3 * (L2 : ℝ))) := by
              have hq23 : (q1.divisors.card : ℝ) ^ 2 ≤ (q1.divisors.card : ℝ) ^ 3 := by
                nlinarith only [hq1d1]
              gcongr
            have hrest : (q1.divisors.card : ℝ) ^ 2 * ((q1.divisors.card : ℝ) *
                ((K : ℝ) * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) +
                  (4 / 3 : ℝ) * ((M : ℝ) * (g0 : ℝ) ^ (2 / 3 : ℝ) / X ^ 2) *
                    ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j)) ≤
                (q1.divisors.card : ℝ) ^ 3 *
                ((K : ℝ) * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) +
                  (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (4 / 3 : ℝ)) := by
              have hcube : (q1.divisors.card : ℝ) ^ 2 * (q1.divisors.card : ℝ) =
                  (q1.divisors.card : ℝ) ^ 3 := by ring
              rw [← mul_assoc, hcube]
              gcongr
            linarith only [hK3L2, hrest]
      _ ≤ (q1.divisors.card : ℝ) ^ 3 *
            ((K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) := by
            have hM3nn : 0 ≤ (M : ℝ) ^ (1 / 3 : ℝ) := by positivity
            have h44 : (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (4 / 3 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
              linarith only [hM3nn]
            have hq3nn : 0 ≤ (q1.divisors.card : ℝ) ^ 3 := by positivity
            have hinner : (K : ℝ) * (3 * (L2 : ℝ)) + (K : ℝ) * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) +
                (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 3 : ℝ) * (4 / 3 : ℝ) ≤
                (K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) + 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by
              linarith only [h44]
            exact mul_le_mul_of_nonneg_left hinner hq3nn
  -- Combine divisor and log bounds into M^ε
  have htau_q1 : (q1.divisors.card : ℝ) ≤ D * (M : ℝ) ^ (ε / 4) :=
    (Nat.cast_le.mpr (divisors_card_le_maxDivisor hq1 hq1M)).trans (HD M hM1)
  have htau_g : (g.divisors.card : ℝ) ≤ D * (M : ℝ) ^ (ε / 4) :=
    (Nat.cast_le.mpr (divisors_card_le_maxDivisor hg1 hgM)).trans (HD M hM1)
  have hK_le : (K : ℝ) ≤ Clog * (M : ℝ) ^ (ε / 4) := Hlog M hM
  have hMe4_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 4) := Real.one_le_rpow hM1r (by positivity)
  have hMe_eq4 : ((M : ℝ) ^ (ε / 4)) ^ (4 : ℕ) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    congr 1; push_cast; ring
  have hMe2_le : ((M : ℝ) ^ (ε / 4)) ^ (2 : ℕ) ≤ (M : ℝ) ^ ε := by
    rw [← hMe_eq4]; exact pow_le_pow_right₀ hMe4_ge1 (by norm_num)
  have hMe3_le : ((M : ℝ) ^ (ε / 4)) ^ (3 : ℕ) ≤ (M : ℝ) ^ ε := by
    rw [← hMe_eq4]; exact pow_le_pow_right₀ hMe4_ge1 (by norm_num)
  have hlo_final : (S_lo.card : ℝ) ≤ 2 * D ^ 2 * (M : ℝ) ^ ε * (M : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      (S_lo.card : ℝ) ≤ 2 * (g.divisors.card : ℝ) ^ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := hS_lo_le
      _ ≤ 2 * (D * (M : ℝ) ^ (ε / 4)) ^ 2 * (M : ℝ) ^ (1 / 3 : ℝ) := by gcongr
      _ = 2 * D ^ 2 * ((M : ℝ) ^ (ε / 4)) ^ (2 : ℕ) * (M : ℝ) ^ (1 / 3 : ℝ) := by ring
      _ ≤ 2 * D ^ 2 * (M : ℝ) ^ ε * (M : ℝ) ^ (1 / 3 : ℝ) := by gcongr
  have hhi_final : (S_hi.card : ℝ) ≤
      ((3 * Clog + 2 * Clog + 2) * D ^ 3) * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
    have hq3 : (q1.divisors.card : ℝ) ^ 3 ≤ D ^ 3 * ((M : ℝ) ^ (ε / 4)) ^ (3 : ℕ) := by
      calc
        (q1.divisors.card : ℝ) ^ 3 ≤ (D * (M : ℝ) ^ (ε / 4)) ^ 3 := by gcongr
        _ = D ^ 3 * ((M : ℝ) ^ (ε / 4)) ^ (3 : ℕ) := by ring
    have h1 : (q1.divisors.card : ℝ) ^ 3 * ((K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ))) ≤
        (3 * Clog + 2 * Clog) * D ^ 3 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
      have h32 : 3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ) ≤
          (3 + 2) * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
        linarith only [show (0 : ℝ) ≤ (L2 : ℝ) by positivity, show (0 : ℝ) ≤ (M : ℝ) ^ (1 / 3 : ℝ) by positivity]
      calc
        (q1.divisors.card : ℝ) ^ 3 * ((K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)))
            ≤ (D ^ 3 * ((M : ℝ) ^ (ε / 4)) ^ (3 : ℕ)) *
                ((Clog * (M : ℝ) ^ (ε / 4)) * ((3 + 2) * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)))) := by
                gcongr
        _ = (3 * Clog + 2 * Clog) * D ^ 3 * ((M : ℝ) ^ (ε / 4)) ^ (4 : ℕ) *
              ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by ring
        _ = (3 * Clog + 2 * Clog) * D ^ 3 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
              rw [hMe_eq4]
    have h2 : (q1.divisors.card : ℝ) ^ 3 * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) ≤
        2 * D ^ 3 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
      calc
        (q1.divisors.card : ℝ) ^ 3 * (2 * (M : ℝ) ^ (1 / 3 : ℝ))
            ≤ (D ^ 3 * ((M : ℝ) ^ (ε / 4)) ^ (3 : ℕ)) * (2 * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ))) := by
              gcongr; linarith only [show (0 : ℝ) ≤ (L2 : ℝ) by positivity]
        _ ≤ (D ^ 3 * (M : ℝ) ^ ε) * (2 * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ))) := by gcongr
        _ = 2 * D ^ 3 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by ring
    calc
      (S_hi.card : ℝ)
          ≤ (q1.divisors.card : ℝ) ^ 3 *
              ((K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) + 2 * (M : ℝ) ^ (1 / 3 : ℝ)) :=
            hS_hi_le
      _ = (q1.divisors.card : ℝ) ^ 3 * ((K : ℝ) * (3 * (L2 : ℝ) + 2 * (M : ℝ) ^ (1 / 3 : ℝ))) +
          (q1.divisors.card : ℝ) ^ 3 * (2 * (M : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ (3 * Clog + 2 * Clog) * D ^ 3 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) +
          2 * D ^ 3 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := add_le_add h1 h2
      _ = ((3 * Clog + 2 * Clog + 2) * D ^ 3) * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
            ring
  have hS_real : (S.card : ℝ) ≤ (S_lo.card : ℝ) + (S_hi.card : ℝ) := by exact_mod_cast hS_split
  have hlo_pad : (S_lo.card : ℝ) ≤
      2 * D ^ 2 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
    have hnn : 0 ≤ 2 * D ^ 2 * (M : ℝ) ^ ε := by positivity
    have hL2_nn : (0 : ℝ) ≤ (L2 : ℝ) := by positivity
    have h1 : 2 * D ^ 2 * (M : ℝ) ^ ε * (M : ℝ) ^ (1 / 3 : ℝ) ≤
        2 * D ^ 2 * (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hL2_nn]) hnn
    exact hlo_final.trans h1
  have hbase_nn : 0 ≤ (M : ℝ) ^ ε * ((L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by positivity
  linarith only [hS_real, hlo_pad, hhi_final, hbase_nn]

/-- **Theorem B.1** (unconditional 2D GAP pure-cube bound):
for any `ε > 0`, `M ≥ 2`, `1 ≤ L1, L2` with `L1 * L2 ≤ M`, and `1 ≤ |q1|, |q2| ≤ M^3`,
the number of `n ∈ [1, M]` with `n^3 ∈ gap2D c q1 q2 L1 L2` is at most
`C * M^ε * (min(L1, L2) + M^(1/3))`. -/
theorem gap2d_cubes_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
      ∀ c q1 q2 : ℤ, 1 ≤ q1.natAbs → q1.natAbs ≤ M ^ 3 →
        1 ≤ q2.natAbs → q2.natAbs ≤ M ^ 3 →
      (((Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c q1 q2 L1 L2).card : ℝ) ≤
        C * (M : ℝ) ^ ε * ((min L1 L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := gap2d_cubes_bound_asymm ε hε
  refine ⟨C, hC, fun M hM L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M => ?_⟩
  rw [gap2D_natAbs]
  rcases le_total L1 L2 with hle | hle
  · have hmin : (min L1 L2 : ℝ) = (L1 : ℝ) := by exact_mod_cast min_eq_left hle
    rw [hmin, gap2D_swap]
    exact H M hM L2 L1 hL2 hL1 (by rwa [mul_comm]) c q2.natAbs q1.natAbs hq2 hq2M hq1 hq1M
  · have hmin : (min L1 L2 : ℝ) = (L2 : ℝ) := by exact_mod_cast min_eq_right hle
    rw [hmin]
    exact H M hM L1 L2 hL1 hL2 hL12 c q1.natAbs q2.natAbs hq1 hq1M hq2 hq2M

/-- Corollary of Theorem B.1: unconditional `O_ε(M^(1/2 + ε))` bound for pure cubes in any
2D GAP of volume `≤ M`. -/
theorem gap2d_cubes_sqrt_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
      ∀ c q1 q2 : ℤ, 1 ≤ q1.natAbs → q1.natAbs ≤ M ^ 3 →
        1 ≤ q2.natAbs → q2.natAbs ≤ M ^ 3 →
      (((Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c q1 q2 L1 L2).card : ℝ) ≤
        C * (M : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, H⟩ := gap2d_cubes_bound ε hε
  refine ⟨2 * C, by positivity, fun M hM L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M => ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hmin_le : (min L1 L2 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_nat : (min L1 L2) ^ 2 ≤ M := by
      have : min L1 L2 * min L1 L2 ≤ L1 * L2 :=
        Nat.mul_le_mul (min_le_left L1 L2) (min_le_right L1 L2)
      rw [sq]; exact this.trans hL12
    have hsq : ((min L1 L2 : ℝ)) ^ (2 : ℕ) ≤ ((M : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hMpos.le]
      norm_num
      exact_mod_cast hsq_nat
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) hsq
  have h13_le : (M : ℝ) ^ (1 / 3 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  calc
    (((Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c q1 q2 L1 L2).card : ℝ)
        ≤ C * (M : ℝ) ^ ε * ((min L1 L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) :=
          H M hM L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M
    _ ≤ C * (M : ℝ) ^ ε * ((M : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = 2 * C * ((M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ ε) := by ring
    _ = 2 * C * (M : ℝ) ^ (1 / 2 + ε) := by rw [← Real.rpow_add hMpos]


/-!
## Module B.2: Theorem B.2 (Universal `I_4` Doubling Bound)
-/

private theorem sum_add_mult_sq_eq_rDefect_zero (f : ℕ → ℤ) (S : Finset ℕ) :
    let Psum := (S ×ˢ S).image fun p => f p.1 + f p.2
    ∑ t ∈ Psum, (((S ×ˢ S).filter fun p => f p.1 + f p.2 = t).card : ℝ) ^ 2 =
      (rDefect f S 0 : ℝ) := by
  dsimp only
  let Psum := (S ×ˢ S).image fun p => f p.1 + f p.2
  have hnat : ∑ t ∈ Psum, ((S ×ˢ S).filter fun p => f p.1 + f p.2 = t).card ^ 2 =
      rDefect f S 0 := by
    let E0 := (Q4 S).filter fun q => ell f q = 0
    have hmap : ∀ q ∈ E0, f q.1.1 + f q.1.2 ∈ Psum := fun q hq =>
      mem_image.mpr ⟨q.1, (mem_product.mp (mem_filter.mp hq).1).1, rfl⟩
    have hfib := card_eq_sum_card_fiberwise (f := fun q : Quad => f q.1.1 + f q.1.2)
      (s := E0) (t := Psum) hmap
    change _ = E0.card
    rw [hfib]
    refine sum_congr rfl fun t _ => ?_
    let Ft := (S ×ˢ S).filter fun p => f p.1 + f p.2 = t
    have heq : E0.filter (fun q => f q.1.1 + f q.1.2 = t) = Ft ×ˢ Ft := by
      ext ⟨p1, p2⟩
      simp only [E0, Ft, mem_filter, mem_product, Q4]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hel⟩, ht⟩
        dsimp only [ell] at hel
        exact ⟨⟨h1, ht⟩, ⟨h2, by omega⟩⟩
      · rintro ⟨⟨h1, ht1⟩, ⟨h2, ht2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, by dsimp only [ell]; omega⟩, ht1⟩
    rw [heq, card_product, sq]
  exact_mod_cast hnat

/-- **Theorem B.2** (universal `I_4` doubling bound):
for any cubic polynomial `P` and any `ε > 0`, if a finite set `G ⊂ ℤ` satisfies `|G + G| ≤ K * M`,
then `#{n ∈ [1, M] : P(n) ∈ G} ≤ C * K^(1/2) * M^(1/2 + ε)`. -/
theorem doubling_cubic_preimage_bound (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ G : Finset ℤ, ∀ K : ℝ, 0 ≤ K →
      ((((G ×ˢ G).image fun p => p.1 + p.2).card : ℝ) ≤ K * (M : ℝ)) →
      (((Icc 1 M).filter fun n : ℕ => P.eval (n : ℤ) ∈ G).card : ℝ) ≤
        C * K ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C4, hC4, H4⟩ := cubic_fourth_moment_le P hP (2 * ε) (by positivity)
  refine ⟨Real.sqrt C4, Real.sqrt_pos.mpr hC4, ?_⟩
  intro M hM G K hK hGG
  set S : Finset ℕ := (Icc 1 M).filter fun n : ℕ => P.eval (n : ℤ) ∈ G
  have hS_sub : S ⊆ Icc 1 M := filter_subset _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  by_cases hS0 : S.card = 0
  · rw [hS0, Nat.cast_zero]
    positivity
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    let Psum := (S ×ˢ S).image fun p => evalPhase P p.1 + evalPhase P p.2
    have hPsum_sub : Psum ⊆ (G ×ˢ G).image fun p => p.1 + p.2 := by
      intro t ht
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp ht
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      exact mem_image.mpr ⟨(P.eval (a : ℤ), P.eval (b : ℤ)),
        mem_product.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩, rfl⟩
    have hPsum_card : (Psum.card : ℝ) ≤ K * (M : ℝ) :=
      (Nat.cast_le.mpr (card_le_card hPsum_sub)).trans hGG
    have hsum_card : ∑ t ∈ Psum,
        (((S ×ˢ S).filter fun p => evalPhase P p.1 + evalPhase P p.2 = t).card : ℝ) =
        (S.card : ℝ) ^ 2 := by
      have hfib := card_eq_sum_card_fiberwise
        (f := fun p : ℕ × ℕ => evalPhase P p.1 + evalPhase P p.2)
        (s := S ×ˢ S) (t := Psum) (fun p hp => mem_image_of_mem _ hp)
      have hnat : ∑ t ∈ Psum,
          ((S ×ˢ S).filter fun p => evalPhase P p.1 + evalPhase P p.2 = t).card = S.card ^ 2 := by
        rw [← hfib, card_product, sq]
      exact_mod_cast hnat
    have hcs : (S.card : ℝ) ^ 4 ≤ (Psum.card : ℝ) * (rDefect (evalPhase P) S 0 : ℝ) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Psum)
        (f := fun t => (((S ×ˢ S).filter fun p => evalPhase P p.1 + evalPhase P p.2 = t).card : ℝ))
      rw [hsum_card, sum_add_mult_sq_eq_rDefect_zero (evalPhase P) S] at h1
      linarith only [h1, show ((S.card : ℝ) ^ 2) ^ 2 = (S.card : ℝ) ^ 4 by ring]
    have hr0 : (rDefect (evalPhase P) S 0 : ℝ) ≤
        C4 * (M : ℝ) ^ (2 * ε) * (S.card : ℝ) ^ 2 := H4 M hM S hS_sub
    have hS4 : (S.card : ℝ) ^ 4 ≤
        (K * (M : ℝ)) * (C4 * (M : ℝ) ^ (2 * ε) * (S.card : ℝ) ^ 2) :=
      hcs.trans (mul_le_mul hPsum_card hr0 (Nat.cast_nonneg _) (by positivity))
    have hS2 : (S.card : ℝ) ^ 2 ≤ C4 * K * (M : ℝ) ^ (1 + 2 * ε) := by
      have hMexp : (M : ℝ) * (M : ℝ) ^ (2 * ε) = (M : ℝ) ^ (1 + 2 * ε) := by
        rw [Real.rpow_add hMpos, Real.rpow_one]
      have hmul : (S.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2 ≤
          (C4 * K * (M : ℝ) ^ (1 + 2 * ε)) * (S.card : ℝ) ^ 2 := by
        calc
          (S.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2 = (S.card : ℝ) ^ 4 := by ring
          _ ≤ (K * (M : ℝ)) * (C4 * (M : ℝ) ^ (2 * ε) * (S.card : ℝ) ^ 2) := hS4
          _ = (C4 * K * ((M : ℝ) * (M : ℝ) ^ (2 * ε))) * (S.card : ℝ) ^ 2 := by ring
          _ = (C4 * K * (M : ℝ) ^ (1 + 2 * ε)) * (S.card : ℝ) ^ 2 := by rw [hMexp]
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hSpos)
    have hrhs_sq : (Real.sqrt C4 * K ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 + ε)) ^ (2 : ℕ) =
        C4 * K * (M : ℝ) ^ (1 + 2 * ε) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC4.le,
        ← Real.rpow_natCast (K ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hK,
        ← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hMpos.le,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
        show (1 / 2 + ε) * ((2 : ℕ) : ℝ) = 1 + 2 * ε by push_cast; ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) (by rwa [hrhs_sq])


/-!
## Module B.3: Corollary B.3 (Unbalanced 2D GAP Cube Differences Exclusion)
-/

/-- **Corollary B.3** (unconditional cube-difference bound in 2D GAPs):
for any `ε > 0`, `M ≥ 2`, `A ⊆ [1, M]`, `1 ≤ L1, L2` with `L1 * L2 ≤ M`, and `1 ≤ |q1|, |q2| ≤ M^3`,
`|(A^3 - A^3) ∩ gap2D c q1 q2 L1 L2| ≤ C * M^ε * |A| * (min(L1, L2) + M^(1/3))`. -/
theorem gap2d_cube_diffs_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
      ∀ c q1 q2 : ℤ, 1 ≤ q1.natAbs → q1.natAbs ≤ M ^ 3 →
        1 ≤ q2.natAbs → q2.natAbs ≤ M ^ 3 →
      ((((A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3).filter fun t =>
        t ∈ gap2D c q1 q2 L1 L2).card : ℝ) ≤
        C * (M : ℝ) ^ ε * (A.card : ℝ) * ((min L1 L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := gap2d_cubes_bound ε hε
  refine ⟨C, hC, fun M hM A hA L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M => ?_⟩
  let D_hit := ((A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3).filter fun t =>
    t ∈ gap2D c q1 q2 L1 L2
  let Fy : ℕ → Finset ℕ := fun y =>
    (Icc 1 M).filter fun x : ℕ => (x : ℤ) ^ 3 ∈ gap2D (c + (y : ℤ) ^ 3) q1 q2 L1 L2
  have hcov : D_hit ⊆ A.biUnion fun y => (Fy y).image fun x : ℕ => (x : ℤ) ^ 3 - (y : ℤ) ^ 3 := by
    intro t ht
    obtain ⟨himg, hgap⟩ := mem_filter.mp ht
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp himg
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨p, hp, hpeq⟩ := mem_image.mp hgap
    refine mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨x, mem_filter.mpr ⟨hA hx, ?_⟩, rfl⟩⟩
    exact mem_image.mpr ⟨p, hp, by dsimp at hpeq ⊢; linarith only [hpeq]⟩
  have hcard : (D_hit.card : ℝ) ≤ ∑ y ∈ A, ((Fy y).card : ℝ) := by
    have h1 : D_hit.card ≤ ∑ y ∈ A, ((Fy y).image fun x : ℕ => (x : ℤ) ^ 3 - (y : ℤ) ^ 3).card :=
      (card_le_card hcov).trans card_biUnion_le
    have h2 : ∑ y ∈ A, ((Fy y).image fun x : ℕ => (x : ℤ) ^ 3 - (y : ℤ) ^ 3).card ≤
        ∑ y ∈ A, (Fy y).card := sum_le_sum fun y _ => card_image_le
    exact_mod_cast h1.trans h2
  calc
    (D_hit.card : ℝ) ≤ ∑ y ∈ A, ((Fy y).card : ℝ) := hcard
    _ ≤ ∑ _y ∈ A, C * (M : ℝ) ^ ε * ((min L1 L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) :=
        sum_le_sum fun y _ => H M hM L1 L2 hL1 hL2 hL12 (c + (y : ℤ) ^ 3) q1 q2 hq1 hq1M hq2 hq2M
    _ = (A.card : ℝ) * (C * (M : ℝ) ^ ε * ((min L1 L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ = C * (M : ℝ) ^ ε * (A.card : ℝ) * ((min L1 L2 : ℝ) + (M : ℝ) ^ (1 / 3 : ℝ)) := by ring


/-!
## Module B.4: Theorem B.4 (Exact Equivalence of Problem 1A and 1B at the `M^(1/2)` Threshold)
-/

/-- Problem 1A power-saving threshold break: pure cubes in any volume-`M` 2D GAP have size
`O(M^(1/2 - η))` for some `η > 0`. -/
def Gap2DCubicPowerSaving : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
    ∀ c q1 q2 : ℤ, 1 ≤ q1.natAbs → q1.natAbs ≤ M ^ 3 → 1 ≤ q2.natAbs → q2.natAbs ≤ M ^ 3 →
      (((Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c q1 q2 L1 L2).card : ℝ) ≤
        C * (M : ℝ) ^ (1 / 2 - η)

/-- Problem 1B power-saving threshold break: for any `A ⊆ [1, M]` with `|A| ≤ M^(1/2)`,
cube differences `A^3 - A^3` in any volume-`M` 2D GAP have size `O(M^(1 - η'))` for some `η' > 0`. -/
def Gap2DCubeDiffPowerSaving : Prop :=
  ∃ η' : ℝ, 0 < η' ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
    (A.card : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) →
    ∀ L1 L2 : ℕ, 1 ≤ L1 → 1 ≤ L2 → L1 * L2 ≤ M →
    ∀ c q1 q2 : ℤ, 1 ≤ q1.natAbs → q1.natAbs ≤ M ^ 3 → 1 ≤ q2.natAbs → q2.natAbs ≤ M ^ 3 →
      ((((A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3).filter fun t =>
        t ∈ gap2D c q1 q2 L1 L2).card : ℝ) ≤
        C' * (M : ℝ) ^ (1 - η')

private theorem sum_sub_mult_sq_eq_rDefect_zero (f : ℕ → ℤ) (A : Finset ℕ) :
    let D_A := (A ×ˢ A).image fun p => f p.1 - f p.2
    ∑ t ∈ D_A, (((A ×ˢ A).filter fun p => f p.1 - f p.2 = t).card : ℝ) ^ 2 =
      (rDefect f A 0 : ℝ) := by
  dsimp only
  let D_A := (A ×ˢ A).image fun p => f p.1 - f p.2
  have hnat : ∑ t ∈ D_A, ((A ×ˢ A).filter fun p => f p.1 - f p.2 = t).card ^ 2 =
      rDefect f A 0 := by
    let E0 := (Q4 A).filter fun q => ell f q = 0
    have hmap : ∀ q ∈ E0, f q.1.1 - f q.2.1 ∈ D_A := fun q hq => by
      obtain ⟨hx, _, hu, _⟩ := mem_Q4.mp (mem_filter.mp hq).1
      exact mem_image.mpr ⟨(q.1.1, q.2.1), mem_product.mpr ⟨hx, hu⟩, rfl⟩
    have hfib := card_eq_sum_card_fiberwise (f := fun q : Quad => f q.1.1 - f q.2.1)
      (s := E0) (t := D_A) hmap
    change _ = E0.card
    rw [hfib]
    refine sum_congr rfl fun t _ => ?_
    let Ft := (A ×ˢ A).filter fun p => f p.1 - f p.2 = t
    change Ft.card ^ 2 = _
    rw [sq, ← card_product]
    refine Finset.card_nbij' (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ((p.1.1, p.2.2), (p.1.2, p.2.1)))
      (fun q : Quad => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Ft, E0, mem_coe, mem_filter, mem_product, mem_Q4] at hp ⊢
      obtain ⟨⟨⟨h1, h2⟩, ht1⟩, ⟨⟨h3, h4⟩, ht2⟩⟩ := hp
      exact ⟨⟨⟨h1, h4, h2, h3⟩, by dsimp only [ell]; omega⟩, ht1⟩
    · intro q hq
      simp only [Ft, E0, mem_coe, mem_filter, mem_product, mem_Q4] at hq ⊢
      obtain ⟨⟨⟨h1, h2, h3, h4⟩, hel⟩, ht⟩ := hq
      dsimp only [ell] at hel
      exact ⟨⟨⟨h1, h3⟩, ht⟩, ⟨⟨h4, h2⟩, by omega⟩⟩
    · intro p _; rfl
    · intro q _; rfl
  exact_mod_cast hnat

private theorem cube_diff_card_lower_of_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ Ctau : ℝ, 0 < Ctau ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Icc 1 M →
      (A.card : ℝ) ^ 2 ≤
        Ctau * (M : ℝ) ^ ε *
          ((((A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3).card : ℝ)) := by
  let P : Polynomial ℤ := Polynomial.X ^ 3
  have hP : P.natDegree = 3 := Polynomial.natDegree_X_pow 3
  have hPf : evalPhase P = fun n : ℕ => (n : ℤ) ^ 3 := by
    ext n; simp [evalPhase, P]
  obtain ⟨C4, hC4, H4⟩ := cubic_fourth_moment_le P hP ε hε
  refine ⟨C4, hC4, fun M hM A hA => ?_⟩
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero, zero_pow (by norm_num)]; positivity
  · have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA0
    let D_A := (A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3
    have hsum_card : ∑ t ∈ D_A,
        (((A ×ˢ A).filter fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3 = t).card : ℝ) =
        (A.card : ℝ) ^ 2 := by
      have hfib := card_eq_sum_card_fiberwise
        (f := fun p : ℕ × ℕ => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3)
        (s := A ×ˢ A) (t := D_A) (fun p hp => mem_image_of_mem _ hp)
      have hnat : ∑ t ∈ D_A, ((A ×ˢ A).filter fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3 = t).card =
          A.card ^ 2 := by
        rw [← hfib, card_product, sq]
      exact_mod_cast hnat
    have hcs : (A.card : ℝ) ^ 4 ≤ (D_A.card : ℝ) * (rDefect (evalPhase P) A 0 : ℝ) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := D_A)
        (f := fun t => (((A ×ˢ A).filter fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3 = t).card : ℝ))
      rw [hsum_card] at h1
      have hsq := sum_sub_mult_sq_eq_rDefect_zero (fun n : ℕ => (n : ℤ) ^ 3) A
      dsimp only at hsq
      rw [hsq, ← hPf] at h1
      linarith only [h1, show ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 by ring]
    have hr0 : (rDefect (evalPhase P) A 0 : ℝ) ≤
        C4 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := H4 M hM A hA
    have hmul : (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 ≤
        (C4 * (M : ℝ) ^ ε * (D_A.card : ℝ)) * (A.card : ℝ) ^ 2 := by
      calc
        (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ 4 := by ring
        _ ≤ (D_A.card : ℝ) * (rDefect (evalPhase P) A 0 : ℝ) := hcs
        _ ≤ (D_A.card : ℝ) * (C4 * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) := by gcongr
        _ = (C4 * (M : ℝ) ^ ε * (D_A.card : ℝ)) * (A.card : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hApos)

/-- **Theorem B.4** (exact equivalence of Problem 1A and Problem 1B at the `M^(1/2)` threshold):
`Gap2DCubicPowerSaving ↔ Gap2DCubeDiffPowerSaving`. -/
theorem gap2d_cubes_iff_diffs : Gap2DCubicPowerSaving ↔ Gap2DCubeDiffPowerSaving := by
  constructor
  · rintro ⟨η, hη, C, hC, H⟩
    refine ⟨η, hη, C, hC, fun M hM A hA hAcard L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M => ?_⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    let D_hit := ((A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3).filter fun t =>
      t ∈ gap2D c q1 q2 L1 L2
    let Fy : ℕ → Finset ℕ := fun y =>
      (Icc 1 M).filter fun x : ℕ => (x : ℤ) ^ 3 ∈ gap2D (c + (y : ℤ) ^ 3) q1 q2 L1 L2
    have hcov : D_hit ⊆ A.biUnion fun y => (Fy y).image fun x : ℕ => (x : ℤ) ^ 3 - (y : ℤ) ^ 3 := by
      intro t ht
      obtain ⟨himg, hgap⟩ := mem_filter.mp ht
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp himg
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨p, hp, hpeq⟩ := mem_image.mp hgap
      refine mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨x, mem_filter.mpr ⟨hA hx, ?_⟩, rfl⟩⟩
      exact mem_image.mpr ⟨p, hp, by dsimp at hpeq ⊢; linarith only [hpeq]⟩
    have hcard : (D_hit.card : ℝ) ≤ ∑ y ∈ A, ((Fy y).card : ℝ) := by
      have h1 : D_hit.card ≤ ∑ y ∈ A, ((Fy y).image fun x : ℕ => (x : ℤ) ^ 3 - (y : ℤ) ^ 3).card :=
        (card_le_card hcov).trans card_biUnion_le
      have h2 : ∑ y ∈ A, ((Fy y).image fun x : ℕ => (x : ℤ) ^ 3 - (y : ℤ) ^ 3).card ≤
          ∑ y ∈ A, (Fy y).card := sum_le_sum fun y _ => card_image_le
      exact_mod_cast h1.trans h2
    calc
      (D_hit.card : ℝ) ≤ ∑ y ∈ A, ((Fy y).card : ℝ) := hcard
      _ ≤ ∑ _y ∈ A, C * (M : ℝ) ^ (1 / 2 - η) :=
          sum_le_sum fun y _ => H M hM L1 L2 hL1 hL2 hL12 (c + (y : ℤ) ^ 3) q1 q2 hq1 hq1M hq2 hq2M
      _ = (A.card : ℝ) * (C * (M : ℝ) ^ (1 / 2 - η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (C * (M : ℝ) ^ (1 / 2 - η)) := by gcongr
      _ = C * ((M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 - η)) := by ring
      _ = C * (M : ℝ) ^ (1 - η) := by
          rw [← Real.rpow_add hMpos]
          congr 2; ring
  · rintro ⟨η', hη', C', hC', H⟩
    obtain ⟨Ctau, hCtau, Htau⟩ := cube_diff_card_lower_of_uniform (η' / 3) (by positivity)
    let K0 : ℝ := max 1 (16 * Ctau * C')
    let α : ℝ := (1 / 2 + η' / 3) / (2 * η' / 3)
    have hα_pos : 0 < α := by positivity
    let C : ℝ := max (Real.sqrt (4 * Ctau * C')) (K0 ^ α)
    have hC : 0 < C := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (le_max_left _ _)
    refine ⟨η' / 3, by positivity, C, hC,
      fun M hM L1 L2 hL1 hL2 hL12 c q1 q2 hq1 hq1M hq2 hq2M => ?_⟩
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    set S : Finset ℕ := (Icc 1 M).filter fun n : ℕ => (n : ℤ) ^ 3 ∈ gap2D c q1 q2 L1 L2
    let m0 : ℕ := Nat.floor ((M : ℝ) ^ (1 / 2 : ℝ))
    let k : ℕ := min S.card m0
    obtain ⟨A, hAS, hAcard_eq⟩ := Finset.exists_subset_card_eq (min_le_left S.card m0)
    have hA_sub : A ⊆ Icc 1 M := hAS.trans (filter_subset _ _)
    have hA_le_sqrt : (A.card : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hAcard_eq]
      exact (Nat.cast_le.mpr (min_le_right S.card m0)).trans (Nat.floor_le (by positivity))
    -- Cover D_A by 4 translates of gap2D of box size (L1, L2)
    let D_A := (A ×ˢ A).image fun p => (p.1 : ℤ) ^ 3 - (p.2 : ℤ) ^ 3
    let signs : Finset (ℤ × ℤ) := ({(-1 : ℤ), 1} : Finset ℤ) ×ˢ ({(-1 : ℤ), 1} : Finset ℤ)
    have hD_cov : D_A ⊆ signs.biUnion fun s =>
        D_A.filter fun t => t ∈ gap2D (q1 * (s.1 * (L1 : ℤ)) + q2 * (s.2 * (L2 : ℤ))) q1 q2 L1 L2 := by
      intro t ht
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp ht
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨⟨u1, u2⟩, hu, hux⟩ := mem_image.mp (mem_filter.mp (hAS hx)).2
      obtain ⟨⟨v1, v2⟩, hv, hvy⟩ := mem_image.mp (mem_filter.mp (hAS hy)).2
      obtain ⟨hu1a, hu1b⟩ := mem_Icc.mp (mem_product.mp hu).1
      obtain ⟨hu2a, hu2b⟩ := mem_Icc.mp (mem_product.mp hu).2
      obtain ⟨hv1a, hv1b⟩ := mem_Icc.mp (mem_product.mp hv).1
      obtain ⟨hv2a, hv2b⟩ := mem_Icc.mp (mem_product.mp hv).2
      let s1 : ℤ := if u1 - v1 ≤ 0 then -1 else 1
      let s2 : ℤ := if u2 - v2 ≤ 0 then -1 else 1
      have hs1 : s1 ∈ ({(-1 : ℤ), 1} : Finset ℤ) := by dsimp [s1]; split_ifs <;> simp
      have hs2 : s2 ∈ ({(-1 : ℤ), 1} : Finset ℤ) := by dsimp [s2]; split_ifs <;> simp
      have hw1 : (u1 - v1) - s1 * (L1 : ℤ) ∈ Icc (-(L1 : ℤ)) L1 := by
        dsimp [s1]; rw [mem_Icc]; split_ifs <;> omega
      have hw2 : (u2 - v2) - s2 * (L2 : ℤ) ∈ Icc (-(L2 : ℤ)) L2 := by
        dsimp [s2]; rw [mem_Icc]; split_ifs <;> omega
      refine mem_biUnion.mpr ⟨(s1, s2), mem_product.mpr ⟨hs1, hs2⟩, mem_filter.mpr ⟨ht, ?_⟩⟩
      refine mem_image.mpr ⟨((u1 - v1) - s1 * (L1 : ℤ), (u2 - v2) - s2 * (L2 : ℤ)),
        mem_product.mpr ⟨hw1, hw2⟩, ?_⟩
      dsimp at hux hvy ⊢
      linarith only [hux, hvy]
    have hsigns_card : signs.card ≤ 4 := by
      dsimp [signs]
      rw [card_product]
      have h2 : ({(-1 : ℤ), 1} : Finset ℤ).card ≤ 2 := (card_insert_le _ _).trans (by norm_num)
      exact Nat.mul_le_mul h2 h2
    have hD_card : (D_A.card : ℝ) ≤ 4 * C' * (M : ℝ) ^ (1 - η') := by
      calc
        (D_A.card : ℝ)
            ≤ ∑ s ∈ signs, ((D_A.filter fun t =>
                t ∈ gap2D (q1 * (s.1 * (L1 : ℤ)) + q2 * (s.2 * (L2 : ℤ))) q1 q2 L1 L2).card : ℝ) := by
              exact_mod_cast (card_le_card hD_cov).trans card_biUnion_le
        _ ≤ ∑ _s ∈ signs, C' * (M : ℝ) ^ (1 - η') :=
              sum_le_sum fun s _ => H M hM A hA_sub hA_le_sqrt L1 L2 hL1 hL2 hL12
                (q1 * (s.1 * (L1 : ℤ)) + q2 * (s.2 * (L2 : ℤ))) q1 q2 hq1 hq1M hq2 hq2M
        _ = (signs.card : ℝ) * (C' * (M : ℝ) ^ (1 - η')) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 4 * (C' * (M : ℝ) ^ (1 - η')) := by gcongr; exact_mod_cast hsigns_card
        _ = 4 * C' * (M : ℝ) ^ (1 - η') := by ring
    have hA2_bound : (A.card : ℝ) ^ 2 ≤ 4 * Ctau * C' * (M : ℝ) ^ (1 - 2 * η' / 3) := by
      have hMexp : (M : ℝ) ^ (η' / 3) * (M : ℝ) ^ (1 - η') = (M : ℝ) ^ (1 - 2 * η' / 3) := by
        rw [← Real.rpow_add hMpos]; congr 1; ring
      calc
        (A.card : ℝ) ^ 2 ≤ Ctau * (M : ℝ) ^ (η' / 3) * (D_A.card : ℝ) := Htau M hM A hA_sub
        _ ≤ Ctau * (M : ℝ) ^ (η' / 3) * (4 * C' * (M : ℝ) ^ (1 - η')) := by gcongr
        _ = 4 * Ctau * C' * ((M : ℝ) ^ (η' / 3) * (M : ℝ) ^ (1 - η')) := by ring
        _ = 4 * Ctau * C' * (M : ℝ) ^ (1 - 2 * η' / 3) := by rw [hMexp]
    rcases le_or_gt S.card m0 with hle | hgt
    · have hA_eq_S : A.card = S.card := by rw [hAcard_eq]; exact min_eq_left hle
      rw [hA_eq_S] at hA2_bound
      have hrhs_sq : (Real.sqrt (4 * Ctau * C') * (M : ℝ) ^ (1 / 2 - η' / 3)) ^ (2 : ℕ) =
          4 * Ctau * C' * (M : ℝ) ^ (1 - 2 * η' / 3) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
        congr 2; push_cast; ring
      have hS_le : (S.card : ℝ) ≤ Real.sqrt (4 * Ctau * C') * (M : ℝ) ^ (1 / 2 - η' / 3) :=
        le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) (by rwa [hrhs_sq])
      exact hS_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hA_eq_m0 : A.card = m0 := by rw [hAcard_eq]; exact min_eq_right (le_of_lt hgt)
      have hsqrt_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hm0_ge : (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) ≤ (m0 : ℝ) := by
        have h1 : 1 ≤ m0 := Nat.le_floor hsqrt_ge1
        have h2 : (M : ℝ) ^ (1 / 2 : ℝ) < (m0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1r : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast h1
        linarith only [h1r, h2]
      have hM_lo : (1 / 4 : ℝ) * (M : ℝ) ≤ (A.card : ℝ) ^ 2 := by
        rw [hA_eq_m0]
        have hsq := pow_le_pow_left₀ (by positivity) hm0_ge 2
        have hM12 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (M : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
        calc
          (1 / 4 : ℝ) * (M : ℝ) = ((1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
            rw [mul_pow, hM12]; ring
          _ ≤ (m0 : ℝ) ^ (2 : ℕ) := hsq
      have hM_pow : (M : ℝ) ^ (2 * η' / 3) ≤ K0 := by
        have h1 : (M : ℝ) ≤ 16 * Ctau * C' * (M : ℝ) ^ (1 - 2 * η' / 3) := by
          linarith only [hM_lo, hA2_bound]
        have h2 : (M : ℝ) = (M : ℝ) ^ (2 * η' / 3) * (M : ℝ) ^ (1 - 2 * η' / 3) := by
          rw [← Real.rpow_add hMpos]; norm_num
        conv_lhs at h1 => rw [h2]
        have h3 : (M : ℝ) ^ (2 * η' / 3) ≤ 16 * Ctau * C' :=
          le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hMpos _)
        exact h3.trans (le_max_right _ _)
      have hM_half : (M : ℝ) ^ (1 / 2 + η' / 3) ≤ K0 ^ α := by
        have h1 := Real.rpow_le_rpow (by positivity) hM_pow hα_pos.le
        rw [← Real.rpow_mul hMpos.le] at h1
        have hexp : 2 * η' / 3 * α = 1 / 2 + η' / 3 := by
          dsimp [α]; field_simp [hη'.ne']
        rwa [hexp] at h1
      have hS_le_M : (S.card : ℝ) ≤ (M : ℝ) := by
        have : S.card ≤ (Icc 1 M).card := card_filter_le _ _
        rw [Nat.card_Icc] at this
        exact_mod_cast (show S.card ≤ M by omega)
      calc
        (S.card : ℝ) ≤ (M : ℝ) := hS_le_M
        _ = (M : ℝ) ^ (1 / 2 + η' / 3) * (M : ℝ) ^ (1 / 2 - η' / 3) := by
            rw [← Real.rpow_add hMpos]; norm_num
        _ ≤ K0 ^ α * (M : ℝ) ^ (1 / 2 - η' / 3) := by gcongr
        _ ≤ C * (M : ℝ) ^ (1 / 2 - η' / 3) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)


/-!
## Module B.5: Quantitative Meta-Barrier Theorems (C1) and (C2)
-/

private theorem meta_barrier_c1_part_a (m Z : ℕ) (hm : 1 ≤ m) :
    rDefect (fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2) (Icc 1 Z) 0 ≤
      (maxDivisor (Z ^ 2) + 1) * Z ^ 2 := by
  let φ_sq : ℕ → ℤ := fun n => (m : ℤ) * (n : ℤ) ^ 2
  let s : Finset ℕ := Icc 1 Z
  have hs_card : s.card = Z := by simp [s]
  let E0 := (Q4 s).filter fun q => ell φ_sq q = 0
  let E_diag := E0.filter fun q => q.1.1 = q.2.1
  let E_off := E0.filter fun q => q.1.1 ≠ q.2.1
  have hsplit : E0.card ≤ E_diag.card + E_off.card := by
    have hsub : E0 ⊆ E_diag ∪ E_off := by
      intro q hq
      by_cases h : q.1.1 = q.2.1
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hdiag_le : E_diag.card ≤ Z ^ 2 := by
    have hmaps : Set.MapsTo (fun q : Quad => (q.1.1, q.1.2)) ↑E_diag ↑(s ×ˢ s) := by
      intro q hq
      obtain ⟨hx, hy, _, _⟩ := mem_Q4.mp (mem_filter.mp (mem_filter.mp (mem_coe.mp hq)).1).1
      exact mem_coe.mpr (mem_product.mpr ⟨hx, hy⟩)
    have hinj : Set.InjOn (fun q : Quad => (q.1.1, q.1.2)) ↑E_diag := by
      intro q1 hq1 q2 hq2 heq
      obtain ⟨h1_eq, h2_eq⟩ := Prod.mk.inj heq
      obtain ⟨hq1E, hq1d⟩ := mem_filter.mp (mem_coe.mp hq1)
      obtain ⟨hq2E, hq2d⟩ := mem_filter.mp (mem_coe.mp hq2)
      obtain ⟨_, hq1l⟩ := mem_filter.mp hq1E
      obtain ⟨_, hq2l⟩ := mem_filter.mp hq2E
      have hq1_y : q1.1.2 = q1.2.2 := by
        simp only [ell, φ_sq, hq1d] at hq1l
        have hfac : (m : ℤ) * ((q1.1.2 : ℤ) ^ 2 - (q1.2.2 : ℤ) ^ 2) = 0 := by linarith only [hq1l]
        have hsq : (q1.1.2 : ℤ) ^ 2 = (q1.2.2 : ℤ) ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hm0)
        have hnat : q1.1.2 ^ 2 = q1.2.2 ^ 2 := by exact_mod_cast hsq
        nlinarith only [hnat]
      have hq2_y : q2.1.2 = q2.2.2 := by
        simp only [ell, φ_sq, hq2d] at hq2l
        have hfac : (m : ℤ) * ((q2.1.2 : ℤ) ^ 2 - (q2.2.2 : ℤ) ^ 2) = 0 := by linarith only [hq2l]
        have hsq : (q2.1.2 : ℤ) ^ 2 = (q2.2.2 : ℤ) ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hm0)
        have hnat : q2.1.2 ^ 2 = q2.2.2 ^ 2 := by exact_mod_cast hsq
        nlinarith only [hnat]
      rcases q1 with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
      rcases q2 with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      dsimp at h1_eq h2_eq hq1d hq2d hq1_y hq2_y
      subst h1_eq; subst h2_eq; subst hq1d; subst hq2d; subst hq1_y; subst hq2_y
      rfl
    calc
      E_diag.card ≤ (s ×ˢ s).card := card_le_card_of_injOn _ hmaps hinj
      _ = Z ^ 2 := by rw [card_product, hs_card, sq]
  have hoff_le : E_off.card ≤ maxDivisor (Z ^ 2) * Z ^ 2 := by
    have hmap : ∀ q ∈ E_off, (q.1.1, q.2.1) ∈ s ×ˢ s := fun q hq => by
      obtain ⟨hx, _, hu, _⟩ := mem_Q4.mp (mem_filter.mp (mem_filter.mp hq).1).1
      exact mem_product.mpr ⟨hx, hu⟩
    have hfib := card_eq_sum_card_fiberwise (f := fun q : Quad => (q.1.1, q.2.1))
      (s := E_off) (t := s ×ˢ s) hmap
    rw [hfib]
    have hfb : ∀ p ∈ s ×ˢ s,
        (E_off.filter fun q => (q.1.1, q.2.1) = p).card ≤ maxDivisor (Z ^ 2) := by
      intro p hp
      set Fp := E_off.filter fun q => (q.1.1, q.2.1) = p
      by_cases hne : Fp.Nonempty
      · obtain ⟨q0, hq0⟩ := hne
        obtain ⟨hq0_off, hq0_p⟩ := mem_filter.mp hq0
        obtain ⟨hq0_1, hq0_2⟩ := Prod.mk.inj hq0_p
        have hp_ne : p.1 ≠ p.2 := by
          have := (mem_filter.mp hq0_off).2
          rwa [hq0_1, hq0_2] at this
        let t : ℤ := (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2
        have ht_ne : t ≠ 0 := by
          intro h0
          have hsq : p.1 ^ 2 = p.2 ^ 2 := by
            have : (p.1 : ℤ) ^ 2 = (p.2 : ℤ) ^ 2 := sub_eq_zero.mp h0
            exact_mod_cast this
          exact hp_ne (by nlinarith only [hsq])
        have ht_le : t.natAbs ≤ Z ^ 2 := by
          obtain ⟨hp1, hp2⟩ := mem_product.mp hp
          have h1sq : (p.1 : ℤ) ^ 2 ≤ (Z : ℤ) ^ 2 := by
            exact_mod_cast Nat.pow_le_pow_left (mem_Icc.mp hp1).2 2
          have h2sq : (p.2 : ℤ) ^ 2 ≤ (Z : ℤ) ^ 2 := by
            exact_mod_cast Nat.pow_le_pow_left (mem_Icc.mp hp2).2 2
          have h1nn : (0 : ℤ) ≤ (p.1 : ℤ) ^ 2 := sq_nonneg _
          have h2nn : (0 : ℤ) ≤ (p.2 : ℤ) ^ 2 := sq_nonneg _
          have habs : (t.natAbs : ℤ) ≤ (Z : ℤ) ^ 2 := by
            rw [Int.natCast_natAbs, abs_le]
            exact ⟨by dsimp [t]; linarith only [h1nn, h2sq], by dsimp [t]; linarith only [h2nn, h1sq]⟩
          have habs' : (t.natAbs : ℤ) ≤ ((Z ^ 2 : ℕ) : ℤ) := by rw [Nat.cast_pow]; exact habs
          exact_mod_cast habs'
        have hmaps : Set.MapsTo (fun q : Quad => q.2.2 + q.1.2) ↑Fp ↑t.natAbs.divisors := by
          intro q hq
          obtain ⟨hq_off, hqp⟩ := mem_filter.mp (mem_coe.mp hq)
          obtain ⟨hp1, hp2⟩ := Prod.mk.inj hqp
          obtain ⟨_, hql⟩ := mem_filter.mp (mem_filter.mp hq_off).1
          have hsq_eq : ((q.2.2 : ℤ) + (q.1.2 : ℤ)) * ((q.2.2 : ℤ) - (q.1.2 : ℤ)) = t := by
            simp only [ell, φ_sq] at hql
            have hfac : (m : ℤ) * ((q.1.1 : ℤ) ^ 2 + (q.1.2 : ℤ) ^ 2 - (q.2.1 : ℤ) ^ 2 - (q.2.2 : ℤ) ^ 2) = 0 := by
              linarith only [hql]
            have hzero := (mul_eq_zero.mp hfac).resolve_left hm0
            dsimp [t]
            rw [← hp1, ← hp2]
            linarith only [hzero]
          have hdvd_nat : q.2.2 + q.1.2 ∣ t.natAbs := by
            refine ⟨((q.2.2 : ℤ) - (q.1.2 : ℤ)).natAbs, ?_⟩
            have h1 := congrArg Int.natAbs hsq_eq
            rw [Int.natAbs_mul] at h1
            have h2 : ((q.2.2 : ℤ) + (q.1.2 : ℤ)).natAbs = q.2.2 + q.1.2 := by
              exact_mod_cast Int.natAbs_natCast (q.2.2 + q.1.2)
            rw [h2] at h1
            exact h1.symm
          exact mem_coe.mpr (Nat.mem_divisors.mpr ⟨hdvd_nat, Int.natAbs_ne_zero.mpr ht_ne⟩)
        have hinj : Set.InjOn (fun q : Quad => q.2.2 + q.1.2) ↑Fp := by
          intro q1 hq1 q2 hq2 hsum_eq
          obtain ⟨hq1_off, hq1p⟩ := mem_filter.mp (mem_coe.mp hq1)
          obtain ⟨hq2_off, hq2p⟩ := mem_filter.mp (mem_coe.mp hq2)
          obtain ⟨h1_1, h1_2⟩ := Prod.mk.inj hq1p
          obtain ⟨h2_1, h2_2⟩ := Prod.mk.inj hq2p
          obtain ⟨hq1Q, hq1l⟩ := mem_filter.mp (mem_filter.mp hq1_off).1
          obtain ⟨_, hq2l⟩ := mem_filter.mp (mem_filter.mp hq2_off).1
          have h11 : q1.1.1 = q2.1.1 := h1_1.trans h2_1.symm
          have h21 : q1.2.1 = q2.2.1 := h1_2.trans h2_2.symm
          have h1sq : (q1.2.2 : ℤ) ^ 2 - (q1.1.2 : ℤ) ^ 2 = t := by
            simp only [ell, φ_sq] at hq1l
            have hfac : (m : ℤ) * ((q1.1.1 : ℤ) ^ 2 + (q1.1.2 : ℤ) ^ 2 - (q1.2.1 : ℤ) ^ 2 - (q1.2.2 : ℤ) ^ 2) = 0 := by
              linarith only [hq1l]
            have hzero := (mul_eq_zero.mp hfac).resolve_left hm0
            dsimp [t]; rw [← h1_1, ← h1_2]; linarith only [hzero]
          have h2sq : (q2.2.2 : ℤ) ^ 2 - (q2.1.2 : ℤ) ^ 2 = t := by
            simp only [ell, φ_sq] at hq2l
            have hfac : (m : ℤ) * ((q2.1.1 : ℤ) ^ 2 + (q2.1.2 : ℤ) ^ 2 - (q2.2.1 : ℤ) ^ 2 - (q2.2.2 : ℤ) ^ 2) = 0 := by
              linarith only [hq2l]
            have hzero := (mul_eq_zero.mp hfac).resolve_left hm0
            dsimp [t]; rw [← h2_1, ← h2_2]; linarith only [hzero]
          have hsum_pos : (0 : ℤ) < (q1.2.2 : ℤ) + (q1.1.2 : ℤ) := by
            obtain ⟨_, hy1, _, hv1⟩ := mem_Q4.mp hq1Q
            have := (mem_Icc.mp hy1).1
            have := (mem_Icc.mp hv1).1
            omega
          have hsum_z : (q1.2.2 : ℤ) + (q1.1.2 : ℤ) = (q2.2.2 : ℤ) + (q2.1.2 : ℤ) := by
            exact_mod_cast hsum_eq
          have hdiff_z : (q1.2.2 : ℤ) - (q1.1.2 : ℤ) = (q2.2.2 : ℤ) - (q2.1.2 : ℤ) := by
            have hA : ((q1.2.2 : ℤ) + (q1.1.2 : ℤ)) * ((q1.2.2 : ℤ) - (q1.1.2 : ℤ)) = t := by
              linarith only [h1sq]
            have hB : ((q1.2.2 : ℤ) + (q1.1.2 : ℤ)) * ((q2.2.2 : ℤ) - (q2.1.2 : ℤ)) = t := by
              rw [hsum_z]; linarith only [h2sq]
            have hmul : ((q1.2.2 : ℤ) + (q1.1.2 : ℤ)) *
                (((q1.2.2 : ℤ) - (q1.1.2 : ℤ)) - ((q2.2.2 : ℤ) - (q2.1.2 : ℤ))) = 0 := by
              linarith only [hA, hB]
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hsum_pos.ne')
          have h12 : q1.1.2 = q2.1.2 := by omega
          have h22 : q1.2.2 = q2.2.2 := by omega
          rcases q1 with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
          rcases q2 with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
          dsimp at h11 h21 h12 h22
          subst h11; subst h21; subst h12; subst h22; rfl
        calc
          Fp.card ≤ t.natAbs.divisors.card := card_le_card_of_injOn _ hmaps hinj
          _ ≤ maxDivisor (Z ^ 2) :=
              divisors_card_le_maxDivisor (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ht_ne)) ht_le
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne, card_empty]
        exact Nat.zero_le _
    calc
      ∑ p ∈ s ×ˢ s, (E_off.filter fun q => (q.1.1, q.2.1) = p).card
          ≤ ∑ _p ∈ s ×ˢ s, maxDivisor (Z ^ 2) := sum_le_sum hfb
      _ = (s ×ˢ s).card * maxDivisor (Z ^ 2) := by rw [sum_const, smul_eq_mul]
      _ = maxDivisor (Z ^ 2) * Z ^ 2 := by rw [card_product, hs_card, sq, mul_comm]
  change E0.card ≤ _
  calc
    E0.card ≤ E_diag.card + E_off.card := hsplit
    _ ≤ Z ^ 2 + maxDivisor (Z ^ 2) * Z ^ 2 := Nat.add_le_add hdiag_le hoff_le
    _ = (maxDivisor (Z ^ 2) + 1) * Z ^ 2 := by ring

private theorem meta_barrier_c1_part_b (m Z : ℕ) (hZ : 1 ≤ Z) :
    let φ_sq : ℕ → ℤ := fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2
    let s : Finset ℕ := Icc 1 Z
    (1 / 4 : ℝ) * (Z : ℝ) ^ 6 ≤
      ∑ l ∈ (Q4 s).image (ell φ_sq), (rDefect φ_sq s l : ℝ) ^ 2 := by
  dsimp only
  let φ_sq : ℕ → ℤ := fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2
  let s : Finset ℕ := Icc 1 Z
  have hs_card : s.card = Z := by simp [s]
  set Z2 : ℕ := Z ^ 2
  let img := (Q4 s).image (ell φ_sq)
  have hsq_bds : ∀ n ∈ s, (1 : ℤ) ≤ (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 ≤ (Z2 : ℤ) := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    exact ⟨by exact_mod_cast Nat.one_le_pow 2 n h1, by exact_mod_cast Nat.pow_le_pow_left h2 2⟩
  have himg_sub : img ⊆ (Icc (-(2 * (Z2 : ℤ) - 2)) (2 * (Z2 : ℤ) - 2)).image fun k => (m : ℤ) * k := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hl
    obtain ⟨hx, hy, hu, hv⟩ := mem_Q4.mp hq
    obtain ⟨hx1, hxZ⟩ := hsq_bds _ hx
    obtain ⟨hy1, hyZ⟩ := hsq_bds _ hy
    obtain ⟨hu1, huZ⟩ := hsq_bds _ hu
    obtain ⟨hv1, hvZ⟩ := hsq_bds _ hv
    refine mem_image.mpr ⟨(q.1.1 : ℤ) ^ 2 + (q.1.2 : ℤ) ^ 2 - (q.2.1 : ℤ) ^ 2 - (q.2.2 : ℤ) ^ 2,
      mem_Icc.mpr ⟨by linarith only [hx1, hy1, huZ, hvZ], by linarith only [hxZ, hyZ, hu1, hv1]⟩,
      by simp only [ell, φ_sq]; ring⟩
  have himg_card : (img.card : ℝ) ≤ 4 * (Z : ℝ) ^ 2 := by
    have h1 : img.card ≤ (Icc (-(2 * (Z2 : ℤ) - 2)) (2 * (Z2 : ℤ) - 2)).card :=
      (card_le_card himg_sub).trans card_image_le
    have hZ2_pos : 1 ≤ Z2 := Nat.one_le_pow 2 Z hZ
    have h2 : (Icc (-(2 * (Z2 : ℤ) - 2)) (2 * (Z2 : ℤ) - 2)).card ≤ 4 * Z2 := by
      rw [Int.card_Icc]; omega
    have h3 : img.card ≤ 4 * Z ^ 2 := h1.trans h2
    exact_mod_cast h3
  have hsum_r : ∑ l ∈ img, (rDefect φ_sq s l : ℝ) = (Z : ℝ) ^ 4 := by
    have hfib := card_eq_sum_card_fiberwise (f := ell φ_sq) (s := Q4 s) (t := img)
      (fun q hq => mem_image_of_mem _ hq)
    have hQ4 : (Q4 s).card = Z ^ 4 := by simp [Q4, card_product, hs_card]; ring
    have hnat : ∑ l ∈ img, rDefect φ_sq s l = Z ^ 4 := by rw [← hQ4, hfib]; rfl
    exact_mod_cast hnat
  have hcs := sq_sum_le_card_mul_sum_sq (s := img) (f := fun l => (rDefect φ_sq s l : ℝ))
  rw [hsum_r] at hcs
  have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZ
  have hZ8 : (Z : ℝ) ^ 8 ≤ (4 * (Z : ℝ) ^ 2) * ∑ l ∈ img, (rDefect φ_sq s l : ℝ) ^ 2 := by
    calc
      (Z : ℝ) ^ 8 = ((Z : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ (img.card : ℝ) * ∑ l ∈ img, (rDefect φ_sq s l : ℝ) ^ 2 := hcs
      _ ≤ (4 * (Z : ℝ) ^ 2) * ∑ l ∈ img, (rDefect φ_sq s l : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right himg_card (sum_nonneg fun _ _ => sq_nonneg _)
  have hmul : (4 * (Z : ℝ) ^ 2) * ((1 / 4 : ℝ) * (Z : ℝ) ^ 6) ≤
      (4 * (Z : ℝ) ^ 2) * ∑ l ∈ img, (rDefect φ_sq s l : ℝ) ^ 2 := by
    linarith only [hZ8]
  exact le_of_mul_le_mul_left hmul (by positivity)

/-- **Meta-Barrier (C1) Explicit Counterexample Theorem**:
for any `m ≥ 1`, `Z ≥ 1`, the scaled square phase `φ_sq n = m * n^2` on `s = Icc 1 Z` satisfies:
(a) the fourth moment `rDefect φ_sq s 0 ≤ (maxDivisor (Z^2) + 1) * Z^2`;
(b) the eighth moment is at least `(1/4) * Z^6` (both in defect form and integral form). -/
theorem meta_barrier_c1_squares_explicit (m Z : ℕ) (hm : 1 ≤ m) (hZ : 1 ≤ Z) :
    let φ_sq : ℕ → ℤ := fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2
    let s : Finset ℕ := Icc 1 Z
    rDefect φ_sq s 0 ≤ (maxDivisor (Z ^ 2) + 1) * Z ^ 2 ∧
    (1 / 4 : ℝ) * (Z : ℝ) ^ 6 ≤
      ∑ l ∈ (Q4 s).image (ell φ_sq), (rDefect φ_sq s l : ℝ) ^ 2 ∧
    (1 / 4 : ℝ) * (Z : ℝ) ^ 6 ≤
      ∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, phaseExp φ_sq t n‖ ^ 8 := by
  dsimp only
  have hb := meta_barrier_c1_part_b m Z hZ
  refine ⟨meta_barrier_c1_part_a m Z hm, hb, ?_⟩
  rwa [eighth_moment_eq_defect_sq_sum]

/-- **Meta-Barrier (C1) Uniform Asymptotic Counterexample Theorem**:
for any `ε > 0`, there exists `C > 0` such that for all `m ≥ 1` and `Z ≥ 1`, the scaled square
phase `φ_sq n = m * n^2` on `s = Icc 1 Z` satisfies simultaneously:
- fourth moment `rDefect φ_sq s 0 ≤ C * Z^(2 + ε)`, AND
- eighth moment `≥ (1/4) * Z^6` (so no proof relying only on `I_4 ≪ Z^(2+ε)` can beat `Z^6`). -/
theorem meta_barrier_c1_squares (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m Z : ℕ, 1 ≤ m → 1 ≤ Z →
      let φ_sq : ℕ → ℤ := fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2
      let s : Finset ℕ := Icc 1 Z
      (rDefect φ_sq s 0 : ℝ) ≤ C * (Z : ℝ) ^ (2 + ε) ∧
      (1 / 4 : ℝ) * (Z : ℝ) ^ 6 ≤
        ∑ l ∈ (Q4 s).image (ell φ_sq), (rDefect φ_sq s l : ℝ) ^ 2 := by
  obtain ⟨D, hD, HD⟩ := uniform_maxDivisor ε hε
  refine ⟨D + 1, by positivity, fun m Z hm hZ => ?_⟩
  dsimp only
  obtain ⟨ha, hb, _⟩ := meta_barrier_c1_squares_explicit m Z hm hZ
  refine ⟨?_, hb⟩
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ
  have hZpos : (0 : ℝ) < (Z : ℝ) := by positivity
  have hmax_le : maxDivisor (Z ^ 2) ≤ maxDivisor (Z ^ 3) := by
    unfold maxDivisor
    refine Finset.sup_mono fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨hk1, hk2.trans (Nat.pow_le_pow_right hZ (by norm_num))⟩
  have htau : (maxDivisor (Z ^ 2) : ℝ) ≤ D * (Z : ℝ) ^ ε :=
    (Nat.cast_le.mpr hmax_le).trans (HD Z hZ)
  have hZe : (1 : ℝ) ≤ (Z : ℝ) ^ ε := Real.one_le_rpow hZ1 hε.le
  have ha_r : (rDefect (fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2) (Icc 1 Z) 0 : ℝ) ≤
      ((maxDivisor (Z ^ 2) : ℝ) + 1) * (Z : ℝ) ^ 2 := by exact_mod_cast ha
  have hZexp : (Z : ℝ) ^ ε * (Z : ℝ) ^ 2 = (Z : ℝ) ^ (2 + ε) := by
    rw [show (Z : ℝ) ^ 2 = (Z : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
      ← Real.rpow_add hZpos]
    congr 1; push_cast; ring
  calc
    (rDefect (fun n : ℕ => (m : ℤ) * (n : ℤ) ^ 2) (Icc 1 Z) 0 : ℝ)
        ≤ ((maxDivisor (Z ^ 2) : ℝ) + 1) * (Z : ℝ) ^ 2 := ha_r
    _ ≤ ((D + 1) * (Z : ℝ) ^ ε) * (Z : ℝ) ^ 2 := by
        have : (maxDivisor (Z ^ 2) : ℝ) + 1 ≤ (D + 1) * (Z : ℝ) ^ ε := by linarith only [htau, hZe]
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = (D + 1) * ((Z : ℝ) ^ ε * (Z : ℝ) ^ 2) := by ring
    _ = (D + 1) * (Z : ℝ) ^ (2 + ε) := by rw [hZexp]

/-- **Meta-Barrier (C2) Full-Interval Operator Lower Bound Theorem**:
for any cubic polynomial `P`, there exists `c > 0` such that for all `M ≥ 2`, the full interval
`Icc 1 M` satisfies `c * M^5 ≤ ∫_0^1 ‖∑_{n=1}^M e(P(n)t)‖^8 dt` (hence any pure `ℓ² → L⁸`
operator bound cannot beat `M * ‖a‖₂^8 = M * Z^4`). -/
theorem meta_barrier_c2_full_interval_lower (P : Polynomial ℤ) (hP : P.natDegree = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 2 ≤ M →
      c * (M : ℝ) ^ 5 ≤
        ∫ t in (0 : ℝ)..1,
          ‖∑ n ∈ Icc 1 M, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ ^ 8 := by
  have hh_pos : 1 ≤ cubicHeight P := by
    have hlead : P.coeff 3 ≠ 0 := cubic_leading_ne_zero P hP
    have hnat : 1 ≤ (P.coeff 3).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlead)
    unfold cubicHeight
    omega
  have hhr_pos : (0 : ℝ) < (cubicHeight P : ℝ) := by exact_mod_cast hh_pos
  refine ⟨1 / (9 * (cubicHeight P : ℝ)), by positivity, fun M hM => ?_⟩
  have hbridge := eighth_moment_eq_defect_sq_sum (Icc 1 M) (evalPhase P)
  simp only [phaseExp, evalPhase] at hbridge
  rw [hbridge]
  let s : Finset ℕ := Icc 1 M
  let img := (Q4 s).image (ell (evalPhase P))
  have hs_card : s.card = M := by simp [s]
  set H : ℕ := cubicHeight P * M ^ 3
  let B : ℤ := 4 * (H : ℤ)
  have himg_sub : img ⊆ Icc (-B) B := by
    intro l hl
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hl
    obtain ⟨hx, hy, hu, hv⟩ := mem_Q4.mp hq
    have hbd : ∀ z : ℤ, z.natAbs ≤ H → -(H : ℤ) ≤ z ∧ z ≤ (H : ℤ) := fun z hz => by
      have habs : |z| ≤ (H : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hz
      exact abs_le.mp habs
    obtain ⟨hxa, hxb⟩ := hbd _ (cubic_eval_growth P hP M q.1.1 hM (mem_Icc.mp hx).2)
    obtain ⟨hya, hyb⟩ := hbd _ (cubic_eval_growth P hP M q.1.2 hM (mem_Icc.mp hy).2)
    obtain ⟨hua, hub⟩ := hbd _ (cubic_eval_growth P hP M q.2.1 hM (mem_Icc.mp hu).2)
    obtain ⟨hva, hvb⟩ := hbd _ (cubic_eval_growth P hP M q.2.2 hM (mem_Icc.mp hv).2)
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · dsimp only [ell, B]; linarith only [hxa, hya, hub, hvb]
    · dsimp only [ell, B]; linarith only [hxb, hyb, hua, hva]
  have himg_card : (img.card : ℝ) ≤ 9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3 := by
    have h1 : img.card ≤ (Icc (-B) B).card := card_le_card himg_sub
    have h2 : (Icc (-B) B).card = 8 * H + 1 := by
      rw [Int.card_Icc]
      dsimp only [B]
      omega
    have hH1 : 1 ≤ H := Nat.mul_pos hh_pos (pow_pos (by omega) 3)
    have h4 : img.card ≤ 9 * H := by omega
    have h5 : (img.card : ℝ) ≤ ((9 * (cubicHeight P * M ^ 3) : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at h5
    linarith only [h5]
  have hsum_r : ∑ l ∈ img, (rDefect (evalPhase P) s l : ℝ) = (M : ℝ) ^ 4 := by
    have hfib := card_eq_sum_card_fiberwise (f := ell (evalPhase P)) (s := Q4 s) (t := img)
      (fun q hq => mem_image_of_mem _ hq)
    have hQ4 : (Q4 s).card = M ^ 4 := by simp [Q4, card_product, hs_card]; ring
    have hnat : ∑ l ∈ img, rDefect (evalPhase P) s l = M ^ 4 := by rw [← hQ4, hfib]; rfl
    exact_mod_cast hnat
  have hcs := sq_sum_le_card_mul_sum_sq (s := img) (f := fun l => (rDefect (evalPhase P) s l : ℝ))
  rw [hsum_r] at hcs
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM8 : (M : ℝ) ^ 8 ≤
      (9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3) * ∑ l ∈ img, (rDefect (evalPhase P) s l : ℝ) ^ 2 := by
    calc
      (M : ℝ) ^ 8 = ((M : ℝ) ^ 4) ^ 2 := by ring
      _ ≤ (img.card : ℝ) * ∑ l ∈ img, (rDefect (evalPhase P) s l : ℝ) ^ 2 := hcs
      _ ≤ (9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3) * ∑ l ∈ img, (rDefect (evalPhase P) s l : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right himg_card (sum_nonneg fun _ _ => sq_nonneg _)
  have hden_pos : 0 < 9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3 := by positivity
  have hmul : (9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3) * (1 / (9 * (cubicHeight P : ℝ)) * (M : ℝ) ^ 5) ≤
      (9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3) * ∑ l ∈ img, (rDefect (evalPhase P) s l : ℝ) ^ 2 := by
    have hlhs : (9 * (cubicHeight P : ℝ) * (M : ℝ) ^ 3) * (1 / (9 * (cubicHeight P : ℝ)) * (M : ℝ) ^ 5) =
        (M : ℝ) ^ 8 := by field_simp [hhr_pos.ne']
    rwa [hlhs]
  exact le_of_mul_le_mul_left hmul hden_pos
end GoldbachCircleToolkit.Gap2DCubicCounting
