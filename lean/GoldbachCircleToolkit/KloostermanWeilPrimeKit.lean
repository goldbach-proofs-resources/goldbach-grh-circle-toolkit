/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure-Mathlib Lean 4.36.0 Unconditional Proof of the Prime-Modulus Kloosterman Weil Bound:
  For every prime p and all nonzero m, n : ZMod p,
    ‖kloostermanSum m n‖ <= 2 * Real.sqrt p.

Proof architecture (zero etale cohomology, zero algebraic geometry beyond K[X] and PowerSeries C):
  1. Hasse derivative Q-th power annihilation over fields of characteristic p
     (`hasseDeriv_pow_char_pow_eq_zero`, `hasseDeriv_mul_pow_char_pow`,
      `X_sub_C_pow_dvd_of_hasseDeriv_eval_zero`).
  2. Stepanov Artin-Schreier auxiliary polynomial bound over GaloisField p (2*m):
     for every c : ZMod p and m >= 3 (Q = p^m, q = Q^2), the trace fiber
     S_c = {x != 0 : Tr(a*x + b*x⁻¹) = c} satisfies |S_c| <= q/p + 5*Q, yielding
     ‖kloostermanSumExt p (2*m) a b‖ <= 5 * p^2 * p^m.
  3. Carlitz elementary degree-2 L-function identity via UFD factorization in (ZMod p)[X]
     and formal logarithmic differentiation in PowerSeries C:
     kloostermanSumExt p r a b = -(α^r + β^r) where α + β = -kloostermanSum a b, α*β = p.
  4. Asymptotic extraction as m -> infty:
     |kloostermanSum a b| > 2*sqrt(p) would force |kloostermanSumExt p (2*m) a b| / p^m -> infty,
     contradicting Step 2. Hence ‖kloostermanSum a b‖ <= 2 * sqrt(p).

Depends ONLY on Mathlib and GoldbachCircleToolkit.KloostermanDispersionKit.
Static-guard clean: no double quotes, no guillemets, no percent operator.
-/
import Mathlib
import GoldbachCircleToolkit.KloostermanDispersionKit

public section

open scoped BigOperators Classical
open Polynomial Finset

namespace GoldbachCircleToolkit
namespace KloostermanWeilPrime

/-! ## Section 1: Hasse Derivative Annihilation of `p^m`-th Powers in Characteristic `p` -/

/-- Taylor coefficient relation: `((f.comp (X + C r)).coeff n) = (hasseDeriv n f).eval r`. -/
theorem coeff_comp_X_add_C_eq_eval_hasseDeriv {R : Type*} [CommSemiring R]
    (r : R) (f : R[X]) (n : ℕ) :
    (f.comp (X + C r)).coeff n = (Polynomial.hasseDeriv n f).eval r := by
  rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff]

/-- If `(hasseDeriv n f).eval r = 0` for all `n < M`, then `(X - C r)^M ∣ f`. -/
theorem X_sub_C_pow_dvd_of_hasseDeriv_eval_zero {R : Type*} [CommRing R]
    (r : R) (f : R[X]) (M : ℕ)
    (h : ∀ n < M, (Polynomial.hasseDeriv n f).eval r = 0) :
    (X - C r) ^ M ∣ f := by
  rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  intro n hn
  rw [coeff_comp_X_add_C_eq_eval_hasseDeriv]
  exact h n hn

/-- In characteristic `p`, `p^m ∣ (i * p^m).choose k` whenever `1 <= k < p^m`, so its cast is `0`. -/
private lemma natChoose_mul_primePow_cast_eq_zero {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (m i k : ℕ) (hk1 : 1 ≤ k) (hklt : k < p ^ m) :
    (((i * p ^ m).choose k : ℕ) : K) = 0 := by
  -- Compare coefficient of `X^k` in `(X + 1)^(i * p^m) = (X^(p^m) + 1)^i`.
  have hpow : ((X + 1 : K[X]) ^ (p ^ m)) = X ^ (p ^ m) + 1 := by
    have h1 := add_pow_char_pow (X : K[X]) (1 : K[X]) p m
    simpa [one_pow] using h1
  have hEq : (X + 1 : K[X]) ^ (i * p ^ m) = (X ^ (p ^ m) + 1) ^ i := by
    rw [mul_comm i (p ^ m), pow_mul, hpow]
  have hLHS : ((X + 1 : K[X]) ^ (i * p ^ m)).coeff k = (((i * p ^ m).choose k : ℕ) : K) := by
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, one_pow, mul_one]
    by_cases hle : k ≤ i * p ^ m
    · rw [Finset.sum_eq_single k]
      · rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro j _ hjk
        rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right (Ne.symm hjk)]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    · have hlt : i * p ^ m < k := Nat.lt_of_not_ge hle
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro j hj
      have hjle : j ≤ i * p ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by omega : k ≠ j)]
  have hRHS : ((X ^ (p ^ m) + 1 : K[X]) ^ i).coeff k = 0 := by
    rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, one_pow, mul_one, ← pow_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
    have hne : k ≠ p ^ m * j := by
      cases j with
      | zero => simp; omega
      | succ j =>
        have hge : p ^ m ≤ p ^ m * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
        omega
    exact ite_eq_right hne
  rw [← hLHS, hEq, hRHS]

/-- Hasse derivative of order `1 <= k < p^m` annihilates any `(p^m)`-th power in char `p`. -/
theorem hasseDeriv_pow_char_pow_eq_zero {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (m k : ℕ) (hk1 : 1 ≤ k) (hklt : k < p ^ m) (H : K[X]) :
    Polynomial.hasseDeriv k (H ^ (p ^ m)) = 0 := by
  have hHpow : H ^ (p ^ m) = H.sum (fun i a => C (a ^ (p ^ m)) * X ^ (i * p ^ m)) := by
    conv_lhs => rw [H.as_sum_support_C_mul_X_pow]
    rw [Polynomial.sum_def]
    have hchar : ∀ (s : Finset ℕ) (g : ℕ → K[X]),
        (∑ i ∈ s, g i) ^ (p ^ m) = ∑ i ∈ s, (g i) ^ (p ^ m) := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]
    rw [hchar]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hHpow, Polynomial.sum_def, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.hasseDeriv_apply, Polynomial.C_mul_X_pow_eq_monomial]
  rw [Polynomial.sum_monomial_index]
  · rw [natChoose_mul_primePow_cast_eq_zero m i k hk1 hklt, zero_mul, Polynomial.monomial_zero_right]
  · simp

/-- Hasse derivative of order `k < p^m` treats `(p^m)`-th powers as constants in char `p`. -/
theorem hasseDeriv_mul_pow_char_pow {K : Type*} [CommRing K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (m k : ℕ) (hklt : k < p ^ m) (u H : K[X]) :
    Polynomial.hasseDeriv k (u * H ^ (p ^ m)) = Polynomial.hasseDeriv k u * H ^ (p ^ m) := by
  rw [Polynomial.hasseDeriv_mul]
  rw [Finset.sum_eq_single (k, 0)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      have ha : a = k := by omega
      exact hne (Prod.ext ha hb0)
    have hblt : b < p ^ m := by omega
    rw [hasseDeriv_pow_char_pow_eq_zero m b hb1 hblt H, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k)))

/-! ## Section 2: Frobenius Trace and Stepanov Auxiliary Polynomial on `GaloisField p (2*m)` -/

/-- The `r`-step Frobenius trace `∑_{i < r} x^(p^i)` in any characteristic-`p` ring. -/
def frobTrace {K : Type*} [Semiring K] (p r : ℕ) (x : K) : K :=
  ∑ i ∈ Finset.range r, x ^ (p ^ i)

private lemma frobTrace_add {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (r : ℕ) (x y : K) :
    frobTrace p r (x + y) = frobTrace p r x + frobTrace p r y := by
  unfold frobTrace
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_pow_char_pow x y p i

private lemma frobTrace_sub {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (r : ℕ) (x y : K) :
    frobTrace p r (x - y) = frobTrace p r x - frobTrace p r y := by
  have h := frobTrace_add (p := p) r (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma frobTrace_zmod_mul {K : Type*} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (r : ℕ) (c : ZMod p) (x : K) :
    frobTrace p r (algebraMap (ZMod p) K c * x) = algebraMap (ZMod p) K c * frobTrace p r x := by
  unfold frobTrace
  rw [Finset.mul_sum]
  have hcp_all : ∀ j : ℕ, c ^ (p ^ j) = c := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, hcp_all i]

private lemma frobTrace_pow_p {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ r) (x : K) :
    (frobTrace p r x) ^ p = frobTrace p r x := by
  cases r with
  | zero => simp [frobTrace, (Fact.out : p.Prime).ne_zero]
  | succ r =>
    unfold frobTrace
    have hchar : ∀ (s : Finset ℕ) (g : ℕ → K), (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow (Fact.out : p.Prime).ne_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    rw [hchar]
    have hterm : ∀ i : ℕ, (x ^ p ^ i) ^ p = x ^ p ^ (i + 1) := by
      intro i; rw [← pow_mul, pow_succ]
    simp_rw [hterm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hwrap : x ^ p ^ (r + 1) = x ^ p ^ 0 := by
      rw [pow_zero, pow_one, ← hcard]
      exact FiniteField.pow_card x
    rw [hwrap, add_comm]

private lemma exists_zmod_eq_of_pow_p_eq {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] {y : K} (hy : y ^ p = y) :
    ∃! c : ZMod p, algebraMap (ZMod p) K c = y := by
  have hp : p.Prime := Fact.out
  have hpoly_ne : (X ^ p - X : K[X]) ≠ 0 := by
    intro h
    have h1 := congrArg (fun q : K[X] => q.coeff p) h
    have hlt : 1 < p := hp.one_lt
    simp [Polynomial.coeff_X, show 1 ≠ p by omega] at h1
  let img : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
  have hinj : Function.Injective (algebraMap (ZMod p) K) := RingHom.injective _
  have himg_card : img.card = p := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have himg_root : ∀ z ∈ img, (X ^ p - X : K[X]).IsRoot z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨c, _, rfl⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  have hy_root : (X ^ p - X : K[X]).IsRoot y := by
    simp [Polynomial.IsRoot, hy]
  have hy_mem : y ∈ img := by
    by_contra hnot
    let S := insert y img
    have hS_card : S.card = p + 1 := by rw [Finset.card_insert_of_notMem hnot, himg_card]
    have hS_sub : S.val ⊆ (X ^ p - X : K[X]).roots := by
      intro z hz
      rw [Polynomial.mem_roots hpoly_ne]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hy_root
      · exact himg_root z hz'
    have hle1 : S.card ≤ (X ^ p - X : K[X]).roots.card := by
      have hnd : S.val.Nodup := S.nodup
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hS_sub)
    have hle2 : (X ^ p - X : K[X]).roots.card ≤ (X ^ p - X : K[X]).natDegree :=
      Polynomial.card_roots' _
    have hdeg : (X ^ p - X : K[X]).natDegree ≤ p :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le p) (Polynomial.natDegree_X_le.trans hp.one_lt.le))
    omega
  rcases Finset.mem_image.mp hy_mem with ⟨c, _, hc⟩
  exact ⟨c, hc, fun c' hc' => hinj (hc'.trans hc.symm)⟩

/-- Unique `ZMod p` value of `frobTrace p r x` inside a field `K` of cardinality `p^r`. -/
noncomputable def zmodTrace {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (hcard : Fintype.card K = p ^ r) (x : K) :
    ZMod p :=
  (exists_zmod_eq_of_pow_p_eq (frobTrace_pow_p hcard x)).choose

private lemma algebraMap_zmodTrace {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (hcard : Fintype.card K = p ^ r) (x : K) :
    algebraMap (ZMod p) K (zmodTrace hcard x) = frobTrace p r x :=
  (exists_zmod_eq_of_pow_p_eq (frobTrace_pow_p hcard x)).choose_spec.1

private lemma zmodTrace_eq_iff {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (hcard : Fintype.card K = p ^ r)
    (x : K) (c : ZMod p) :
    zmodTrace hcard x = c ↔ frobTrace p r x = algebraMap (ZMod p) K c := by
  constructor
  · rintro rfl
    exact (algebraMap_zmodTrace hcard x).symm
  · intro h
    exact RingHom.injective (algebraMap (ZMod p) K) ((algebraMap_zmodTrace hcard x).trans h)

private lemma zmodTrace_surjective {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (hr : 1 ≤ r)
    (hcard : Fintype.card K = p ^ r) (c : ZMod p) :
    ∃ γ : K, zmodTrace hcard γ = c := by
  have hp : p.Prime := Fact.out
  let P : K[X] := ∑ i ∈ Finset.range r, X ^ (p ^ i)
  have hP_eval : ∀ x : K, P.eval x = frobTrace p r x := by
    intro x
    dsimp [P, frobTrace]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp
  have hP_deg : P.natDegree ≤ p ^ (r - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, ?_⟩
    intro i hi
    have hile : i ≤ r - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact (Polynomial.natDegree_X_pow_le _).trans (Nat.pow_le_pow_right hp.pos hile)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun q : K[X] => q.coeff 1) h0
    rw [Polynomial.coeff_zero] at hc1
    dsimp [P] at hc1
    rw [← Polynomial.lcoeff_apply, map_sum] at hc1
    simp only [Polynomial.lcoeff_apply] at hc1
    rw [Finset.sum_eq_single 0] at hc1
    · simp at hc1
    · intro i _ hi0
      rw [Polynomial.coeff_X_pow]
      have hgt : 1 < p ^ i := Nat.one_lt_pow hi0 hp.one_lt
      exact ite_eq_right (by omega)
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hex_ne : ∃ y : K, frobTrace p r y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset K).val ⊆ P.roots := by
      intro x _
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, hP_eval x]
      exact hall x
    have hle1 : Fintype.card K ≤ P.roots.card := by
      have hnd : (Finset.univ : Finset K).val.Nodup := (Finset.univ : Finset K).nodup
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub)
    have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    have hlt : p ^ (r - 1) < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  rcases hex_ne with ⟨y, hy⟩
  have hty_ne : zmodTrace hcard y ≠ 0 := by
    intro h0
    rw [zmodTrace_eq_iff, map_zero] at h0
    exact hy h0
  let s : ZMod p := c * (zmodTrace hcard y)⁻¹
  refine ⟨algebraMap (ZMod p) K s * y, ?_⟩
  rw [zmodTrace_eq_iff, frobTrace_zmod_mul, ← algebraMap_zmodTrace hcard y, ← map_mul]
  congr 1
  dsimp [s]
  rw [mul_assoc, inv_mul_cancel₀ hty_ne, mul_one]

/-- Kloosterman sum over a finite field `K` of cardinality `p^r`. -/
noncomputable def kloostermanSumField {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] (hcard : Fintype.card K = p ^ r)
    (a b : ZMod p) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset K).erase 0,
    ZMod.stdAddChar (zmodTrace hcard (algebraMap (ZMod p) K a * x + algebraMap (ZMod p) K b * x⁻¹))

/-- Stepanov upper bound for each trace fiber `{x != 0 : Tr(a*x + b*x⁻¹) = c}` over `K` of size `p^(2m)`. -/
theorem stepanov_trace_fiber_card_le {K : Type*} [Field K] [Fintype K] {p m : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hm : 3 ≤ m) (hcard : Fintype.card K = p ^ (2 * m))
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (c : ZMod p) :
    (((Finset.univ : Finset K).erase 0).filter (fun x =>
      zmodTrace hcard (algebraMap (ZMod p) K a * x + algebraMap (ZMod p) K b * x⁻¹) = c)).card ≤
      p ^ (2 * m - 1) + 5 * p ^ m := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  let Q : ℕ := p ^ m
  let Qp : ℕ := p ^ (m - 1)
  let q : ℕ := p ^ (2 * m)
  let qp : ℕ := p ^ (2 * m - 1)
  have hQ_eq : Q = p * Qp := by
    dsimp [Q, Qp]
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hq_eq : q = Q * Q := by
    dsimp [q, Q]
    rw [← pow_add, show m + m = 2 * m by omega]
  have hqp_eq : qp = Q * Qp := by
    dsimp [qp, Q, Qp]
    rw [← pow_add, show m + (m - 1) = 2 * m - 1 by omega]
  have hq_pqp : q = p * qp := by
    dsimp [q, qp]
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have hQ_ge8 : 8 ≤ Q := by
    dsimp [Q]
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hQp_pos : 0 < Qp := pow_pos hp.pos _
  have hQ_pos : 0 < Q := pow_pos hp.pos _
  have hqp_pos : 0 < qp := pow_pos hp.pos _
  -- Pick `γ ∈ K` with `zmodTrace γ = c`.
  obtain ⟨γ, hγ⟩ := zmodTrace_surjective (by omega : 1 ≤ 2 * m) hcard c
  let aK : K := algebraMap (ZMod p) K a
  let bK : K := algebraMap (ZMod p) K b
  have haK : aK ≠ 0 := by
    intro h0; exact ha (RingHom.injective (algebraMap (ZMod p) K) (by simpa [aK] using h0))
  have hbK : bK ≠ 0 := by
    intro h0; exact hb (RingHom.injective (algebraMap (ZMod p) K) (by simpa [bK] using h0))
  -- Define the cleared-denominator half-trace polynomial `G(X) ∈ K[X]`.
  let G : K[X] :=
    (∑ i ∈ Finset.range m, C aK * X ^ (Qp + p ^ i)) +
    (∑ i ∈ Finset.range m, C bK * X ^ (Qp - p ^ i)) -
    C (frobTrace p m γ) * X ^ Qp
  have hG_deg : G.natDegree = 2 * Qp := by
    have htop_i : ∀ i ∈ Finset.range (m - 1),
        (C aK * X ^ (Qp + p ^ i)).natDegree < 2 * Qp := by
      intro i hi
      have hilt : i < m - 1 := Finset.mem_range.mp hi
      have hplt : p ^ i < Qp := Nat.pow_lt_pow_right hp.one_lt hilt
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt ?_
      omega
    have hsplit_a : ∑ i ∈ Finset.range m, C aK * X ^ (Qp + p ^ i) =
        (∑ i ∈ Finset.range (m - 1), C aK * X ^ (Qp + p ^ i)) + C aK * X ^ (2 * Qp) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ]
      congr 1
      have : Qp + p ^ (m - 1) = 2 * Qp := by dsimp [Qp]; ring
      rw [this]
    have hrest_deg : ((∑ i ∈ Finset.range (m - 1), C aK * X ^ (Qp + p ^ i)) +
        (∑ i ∈ Finset.range m, C bK * X ^ (Qp - p ^ i)) -
        C (frobTrace p m γ) * X ^ Qp).natDegree < 2 * Qp := by
      have hd1 : (∑ i ∈ Finset.range (m - 1), C aK * X ^ (Qp + p ^ i)).natDegree < 2 * Qp := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨by omega, fun i hi => htop_i i hi⟩
      have hd2 : (∑ i ∈ Finset.range m, C bK * X ^ (Qp - p ^ i)).natDegree < 2 * Qp := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by omega, fun i _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt ?_
        omega
      have hd3 : (C (frobTrace p m γ) * X ^ Qp).natDegree < 2 * Qp :=
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ hd3)
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hd1 hd2)
    have hG_re : G = ((∑ i ∈ Finset.range (m - 1), C aK * X ^ (Qp + p ^ i)) +
        (∑ i ∈ Finset.range m, C bK * X ^ (Qp - p ^ i)) -
        C (frobTrace p m γ) * X ^ Qp) + C aK * X ^ (2 * Qp) := by
      dsimp only [G]; rw [hsplit_a]; ring
    have hlead_deg : (C aK * X ^ (2 * Qp)).natDegree = 2 * Qp :=
      Polynomial.natDegree_C_mul_X_pow (2 * Qp) aK haK
    rw [hG_re, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hlead_deg]
  have hG_ne : G ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hG_deg; omega
  -- Evaluate `G` at any nonzero `x : K`: `G.eval x = x^Qp * frobTrace p m (aK*x + bK*x⁻¹ - γ)`.
  have hG_eval : ∀ x : K, x ≠ 0 →
      G.eval x = x ^ Qp * frobTrace p m (aK * x + bK * x⁻¹ - γ) := by
    intro x hx
    have hsum_eval : ∀ (s : Finset ℕ) (f : ℕ → K[X]), (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
      intro s f; rw [← Polynomial.coe_evalRingHom, map_sum]
    have ha_frob : ∀ i : ℕ, aK ^ (p ^ i) = aK := by
      intro i
      dsimp [aK]
      rw [← map_pow]
      congr 1
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hb_frob : ∀ i : ℕ, bK ^ (p ^ i) = bK := by
      intro i
      dsimp [bK]
      rw [← map_pow]
      congr 1
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    dsimp [G]
    rw [Polynomial.eval_sub, Polynomial.eval_add, hsum_eval, hsum_eval,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      frobTrace_sub, frobTrace_add, mul_sub, mul_add]
    congr 1
    · congr 1
      · rw [frobTrace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_pow, ha_frob i, pow_add]
        ring
      · rw [frobTrace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hile : p ^ i ≤ Qp := Nat.pow_le_pow_right hp.pos (by have := Finset.mem_range.mp hi; omega)
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_pow, hb_frob i, inv_pow]
        have hxpow : x ^ Qp * (x ^ (p ^ i))⁻¹ = x ^ (Qp - p ^ i) := by
          have hadd : x ^ Qp = x ^ (Qp - p ^ i) * x ^ (p ^ i) := by
            rw [← pow_add, Nat.sub_add_cancel hile]
          rw [hadd, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]
        calc
          bK * x ^ (Qp - p ^ i) = bK * (x ^ Qp * (x ^ (p ^ i))⁻¹) := by rw [hxpow]
          _ = x ^ Qp * (bK * (x ^ (p ^ i))⁻¹) := by ring
    · ring
  -- On the trace fiber `S`, `G.eval x ^ Q = -(x^(qp - Qp) * G.eval x)`.
  let S : Finset K := ((Finset.univ : Finset K).erase 0).filter (fun x =>
    zmodTrace hcard (aK * x + bK * x⁻¹) = c)
  have hS_Gpow : ∀ x ∈ S, (G.eval x) ^ Q = -(x ^ (qp - Qp) * G.eval x) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
    have htr : zmodTrace hcard (aK * x + bK * x⁻¹) = c := (Finset.mem_filter.mp hx).2
    have htr_zero : frobTrace p (2 * m) (aK * x + bK * x⁻¹ - γ) = 0 := by
      rw [frobTrace_sub, (zmodTrace_eq_iff hcard _ c).mp htr, (zmodTrace_eq_iff hcard γ c).mp hγ,
        sub_self]
    have hsplit : frobTrace p (2 * m) (aK * x + bK * x⁻¹ - γ) =
        frobTrace p m (aK * x + bK * x⁻¹ - γ) + (frobTrace p m (aK * x + bK * x⁻¹ - γ)) ^ Q := by
      unfold frobTrace
      rw [show 2 * m = m + m by omega, Finset.sum_range_add]
      congr 1
      have hchar : ∀ (s : Finset ℕ) (f : ℕ → K),
          (∑ i ∈ s, f i) ^ Q = ∑ i ∈ s, (f i) ^ Q := by
        intro s f
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hQ_pos.ne']
        | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]
      rw [hchar]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [Q]
      rw [← pow_mul, ← pow_add, Nat.add_comm i m]
    have hgQ : (frobTrace p m (aK * x + bK * x⁻¹ - γ)) ^ Q =
        -frobTrace p m (aK * x + bK * x⁻¹ - γ) := by
      rw [hsplit] at htr_zero
      exact eq_neg_of_add_eq_zero_right htr_zero
    rw [hG_eval x hx0, mul_pow, ← pow_mul, hgQ]
    have hexp : Qp * Q = (qp - Qp) + Qp := by
      have h1 : Qp * Q = qp := by rw [hqp_eq, mul_comm]
      have h2 : Qp ≤ qp := by rw [hqp_eq]; exact Nat.le_mul_of_pos_left Qp hQ_pos
      omega
    rw [hexp, pow_add]
    ring
  -- Parameters: `D = qp`, `L = Qp + 4`, `M = Q`.
  let D : ℕ := qp
  let L : ℕ := Qp + 4
  let M : ℕ := Q
  -- Linear system forcing `R_n(X) = 0` for all `0 <= n < M`.
  let V := Fin p × Fin L × Fin D → K
  let degBound : ℕ := D + L + 2 * Q
  let W := Fin M × Fin degBound → K
  let termPoly (n : ℕ) (j : Fin p) (k : Fin L) (i : Fin D) : K[X] :=
    Polynomial.hasseDeriv n (X ^ i.val) * X ^ k.val *
      X ^ ((p - 1 - j.val) * Qp) * (-G) ^ j.val
  have hterm_deg : ∀ n (j : Fin p) (k : Fin L) (i : Fin D),
      (termPoly n j k i).natDegree < degBound := by
    intro n j k i
    have h1 : (Polynomial.hasseDeriv n (X ^ i.val : K[X])).natDegree ≤ i.val := by
      rw [Polynomial.hasseDeriv_apply, Polynomial.sum_def]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun d hd => ?_⟩
      have hd_le : d ≤ (X ^ i.val : K[X]).natDegree := Polynomial.le_natDegree_of_mem_supp d hd
      exact (Polynomial.natDegree_monomial_le _).trans
        ((Nat.sub_le d n).trans (hd_le.trans (Polynomial.natDegree_X_pow_le _)))
    have h2 : (X ^ k.val : K[X]).natDegree ≤ k.val := Polynomial.natDegree_X_pow_le _
    have h3 : (X ^ ((p - 1 - j.val) * Qp) : K[X]).natDegree ≤ (p - 1 - j.val) * Qp :=
      Polynomial.natDegree_X_pow_le _
    have h4 : ((-G) ^ j.val).natDegree ≤ j.val * (2 * Qp) := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      rw [Polynomial.natDegree_neg, hG_deg]
    have hsum : (termPoly n j k i).natDegree ≤
        i.val + k.val + (p - 1 - j.val) * Qp + j.val * (2 * Qp) := by
      dsimp only [termPoly]
      refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ h4)
      refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ h3)
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
    have hQj : (p - 1 - j.val) * Qp + j.val * (2 * Qp) ≤ 2 * Q := by
      have hjlt : j.val ≤ p - 1 := by omega
      have h1' : (p - 1 - j.val) * Qp + j.val * (2 * Qp) = (p - 1 + j.val) * Qp := by
        have : (p - 1 - j.val) + j.val * 2 = p - 1 + j.val := by omega
        calc
          (p - 1 - j.val) * Qp + j.val * (2 * Qp) = ((p - 1 - j.val) + j.val * 2) * Qp := by ring
          _ = (p - 1 + j.val) * Qp := by rw [this]
      rw [h1', hQ_eq]
      have : p - 1 + j.val ≤ 2 * p := by omega
      calc
        (p - 1 + j.val) * Qp ≤ (2 * p) * Qp := Nat.mul_le_mul_right Qp this
        _ = 2 * (p * Qp) := by ring
    have hi_lt : i.val < D := i.isLt
    have hk_lt : k.val < L := k.isLt
    dsimp [degBound]
    omega
  let T : V →ₗ[K] W :=
    { toFun := fun lam ⟨n, d⟩ =>
        (∑ idx : Fin p × Fin L × Fin D,
          C (lam idx) * termPoly n.val idx.1 idx.2.1 idx.2.2).coeff d.val
      map_add' := fun lam₁ lam₂ => by
        ext ⟨n, d⟩
        change (∑ idx, C (lam₁ idx + lam₂ idx) * _).coeff d.val =
          (∑ idx, C (lam₁ idx) * _).coeff d.val + (∑ idx, C (lam₂ idx) * _).coeff d.val
        simp_rw [map_add, add_mul, Finset.sum_add_distrib, Polynomial.coeff_add]
      map_smul' := fun s lam => by
        ext ⟨n, d⟩
        change (∑ idx, C (s * lam idx) * _).coeff d.val =
          s * (∑ idx, C (lam idx) * _).coeff d.val
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, Polynomial.coeff_C_mul] }
  have hdim_lt : Module.finrank K W < Module.finrank K V := by
    have hV : Module.finrank K V = p * (L * D) := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_self, Fintype.card_prod, Fintype.card_fin]
    have hW : Module.finrank K W = M * degBound := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_self, Fintype.card_prod, Fintype.card_fin]
    rw [hV, hW]
    dsimp only [M, degBound, L, D]
    have hLHS : Q * (qp + (Qp + 4) + 2 * Q) = Q * qp + Q * Qp + 2 * Q ^ 2 + 4 * Q := by ring
    have hRHS : p * ((Qp + 4) * qp) = Q * qp + 4 * Q ^ 2 := by
      have h1 : p * Qp = Q := hQ_eq.symm
      have h2 : p * qp = Q ^ 2 := by rw [← hq_pqp, hq_eq, sq]
      calc
        p * ((Qp + 4) * qp) = (p * Qp) * qp + 4 * (p * qp) := by ring
        _ = Q * qp + 4 * Q ^ 2 := by rw [h1, h2]
    rw [hLHS, hRHS]
    have hQQp : Q * Qp ≤ Q ^ 2 := by
      have : Qp ≤ Q := by rw [hQ_eq]; exact Nat.le_mul_of_pos_left Qp hp.pos
      calc
        Q * Qp ≤ Q * Q := Nat.mul_le_mul_left Q this
        _ = Q ^ 2 := (sq Q).symm
    have h4Q : 4 * Q < Q ^ 2 := by nlinarith [hQ_ge8]
    omega
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨lam, hlam_ker, hlam_ne⟩
  have hTlam : T lam = 0 := LinearMap.mem_ker.mp hlam_ker
  -- Construct the cleared-denominator auxiliary polynomial `Phi ∈ K[X]`.
  let uPoly : Fin p → Fin L → K[X] := fun j k =>
    ∑ i : Fin D, C (lam (j, k, i)) * X ^ i.val
  let basePoly : Fin p → Fin L → K[X] := fun j k =>
    X ^ ((p - 1 - j.val) * qp) * G ^ (Q * j.val) * X ^ (q * k.val)
  let Phi : K[X] := ∑ j : Fin p, ∑ k : Fin L, uPoly j k * basePoly j k
  -- Step A: `Phi ≠ 0` by strict degree separation of `(j, k)` blocks!
  have hu_deg : ∀ j k, (uPoly j k).natDegree < qp := by
    intro j k
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hqp_pos, fun i _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt
  have hbase_deg : ∀ j k, (basePoly j k).natDegree = (p - 1) * qp + j.val * qp + k.val * q := by
    intro j k
    have hGpow_ne : G ^ (Q * j.val) ≠ 0 := pow_ne_zero _ hG_ne
    have h1_ne : (X ^ ((p - 1 - j.val) * qp) : K[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have h2_ne : (X ^ (q * k.val) : K[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    dsimp only [basePoly]
    rw [Polynomial.natDegree_mul (mul_ne_zero h1_ne hGpow_ne) h2_ne,
      Polynomial.natDegree_mul h1_ne hGpow_ne,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, hG_deg, Polynomial.natDegree_X_pow]
    have hGQ : Q * j.val * (2 * Qp) = 2 * j.val * qp := by
      calc
        Q * j.val * (2 * Qp) = 2 * j.val * (Q * Qp) := by ring
        _ = 2 * j.val * qp := by rw [hqp_eq]
    rw [hGQ]
    have hjle : j.val ≤ p - 1 := by omega
    have hadd : (p - 1 - j.val) * qp + 2 * j.val * qp = (p - 1) * qp + j.val * qp := by
      have : (p - 1 - j.val) + 2 * j.val = (p - 1) + j.val := by omega
      calc
        (p - 1 - j.val) * qp + 2 * j.val * qp = ((p - 1 - j.val) + 2 * j.val) * qp := by ring
        _ = ((p - 1) + j.val) * qp := by rw [this]
        _ = (p - 1) * qp + j.val * qp := by ring
    rw [hadd, mul_comm q k.val]
  have hPhi_ne : Phi ≠ 0 := by
    have hex_nz : ∃ jk : Fin p × Fin L, uPoly jk.1 jk.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hlam_ne
      funext ⟨j, k, i⟩
      have h0 := congrArg (fun q : K[X] => q.coeff i.val) (hall (j, k))
      rw [Polynomial.coeff_zero] at h0
      dsimp [uPoly] at h0
      rw [← Polynomial.lcoeff_apply, map_sum] at h0
      simp only [Polynomial.lcoeff_apply] at h0
      rw [Finset.sum_eq_single i] at h0
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true] at h0
        exact h0
      · intro i' _ hi'
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hi' (Fin.ext h.symm))]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    let NZ := (Finset.univ : Finset (Fin p × Fin L)).filter (fun jk => uPoly jk.1 jk.2 ≠ 0)
    have hNZ_ne : NZ.Nonempty := by
      rcases hex_nz with ⟨jk, hjk⟩
      exact ⟨jk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩
    let termJK : Fin p × Fin L → K[X] := fun jk => uPoly jk.1 jk.2 * basePoly jk.1 jk.2
    have hdeg_jk : ∀ jk ∈ NZ,
        (termJK jk).natDegree =
          (uPoly jk.1 jk.2).natDegree + ((p - 1) * qp + jk.1.val * qp + jk.2.val * q) := by
      intro jk hjk
      have hu_ne : uPoly jk.1 jk.2 ≠ 0 := (Finset.mem_filter.mp hjk).2
      have hb_ne : basePoly jk.1 jk.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hG_ne))
          (pow_ne_zero _ Polynomial.X_ne_zero)
      dsimp [termJK]
      rw [Polynomial.natDegree_mul hu_ne hb_ne, hbase_deg]
    have hdeg_inj : Set.InjOn (fun jk => (termJK jk).natDegree) (NZ : Set (Fin p × Fin L)) := by
      intro jk₁ h₁ jk₂ h₂ heq
      dsimp only at heq
      rw [hdeg_jk jk₁ h₁, hdeg_jk jk₂ h₂] at heq
      have hu1 := hu_deg jk₁.1 jk₁.2
      have hu2 := hu_deg jk₂.1 jk₂.2
      have hj1 : jk₁.1.val < p := jk₁.1.isLt
      have hj2 : jk₂.1.val < p := jk₂.1.isLt
      have hk_eq : jk₁.2.val = jk₂.2.val := by
        have h1 : (uPoly jk₁.1 jk₁.2).natDegree + jk₁.1.val * qp < q := by
          have hj_le : jk₁.1.val * qp + qp ≤ p * qp := by
            have : jk₁.1.val + 1 ≤ p := hj1
            calc
              jk₁.1.val * qp + qp = (jk₁.1.val + 1) * qp := by ring
              _ ≤ p * qp := Nat.mul_le_mul_right qp this
          omega
        have h2 : (uPoly jk₂.1 jk₂.2).natDegree + jk₂.1.val * qp < q := by
          have hj_le : jk₂.1.val * qp + qp ≤ p * qp := by
            have : jk₂.1.val + 1 ≤ p := hj2
            calc
              jk₂.1.val * qp + qp = (jk₂.1.val + 1) * qp := by ring
              _ ≤ p * qp := Nat.mul_le_mul_right qp this
          omega
        rcases lt_trichotomy jk₁.2.val jk₂.2.val with hlt | heqk | hgt
        · exfalso
          have hstep : jk₁.2.val * q + q ≤ jk₂.2.val * q := by
            calc
              jk₁.2.val * q + q = (jk₁.2.val + 1) * q := by ring
              _ ≤ jk₂.2.val * q := Nat.mul_le_mul_right q hlt
          omega
        · exact heqk
        · exfalso
          have hstep : jk₂.2.val * q + q ≤ jk₁.2.val * q := by
            calc
              jk₂.2.val * q + q = (jk₂.2.val + 1) * q := by ring
              _ ≤ jk₁.2.val * q := Nat.mul_le_mul_right q hgt
          omega
      have hj_eq : jk₁.1.val = jk₂.1.val := by
        rw [hk_eq] at heq
        rcases lt_trichotomy jk₁.1.val jk₂.1.val with hlt | heqj | hgt
        · exfalso
          have hstep : jk₁.1.val * qp + qp ≤ jk₂.1.val * qp := by
            calc
              jk₁.1.val * qp + qp = (jk₁.1.val + 1) * qp := by ring
              _ ≤ jk₂.1.val * qp := Nat.mul_le_mul_right qp hlt
          omega
        · exact heqj
        · exfalso
          have hstep : jk₂.1.val * qp + qp ≤ jk₁.1.val * qp := by
            calc
              jk₂.1.val * qp + qp = (jk₂.1.val + 1) * qp := by ring
              _ ≤ jk₁.1.val * qp := Nat.mul_le_mul_right qp hgt
          omega
      exact Prod.ext (Fin.ext hj_eq) (Fin.ext hk_eq)
    obtain ⟨jk_max, hjk_max, hmax⟩ :=
      Finset.exists_max_image NZ (fun jk => (termJK jk).natDegree) hNZ_ne
    have hPhi_eq : Phi = termJK jk_max + ∑ jk ∈ NZ.erase jk_max, termJK jk := by
      have h1 : Phi = ∑ jk : Fin p × Fin L, termJK jk := by
        dsimp [Phi, termJK]
        rw [Fintype.sum_prod_type]
      rw [h1]
      have h2 : ∑ jk : Fin p × Fin L, termJK jk = ∑ jk ∈ NZ, termJK jk := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun jk _ hnot => ?_
        have hz : uPoly jk.1 jk.2 = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [termJK, hz]
      rw [h2, ← Finset.add_sum_erase NZ termJK hjk_max]
    have hrest_lt : (∑ jk ∈ NZ.erase jk_max, termJK jk).natDegree < (termJK jk_max).natDegree ∨
        ∑ jk ∈ NZ.erase jk_max, termJK jk = 0 := by
      by_cases h0 : ∑ jk ∈ NZ.erase jk_max, termJK jk = 0
      · exact Or.inr h0
      · left
        have hne_er : (NZ.erase jk_max).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at h0
          exact h0 rfl
        have hlt_all : ∀ jk ∈ NZ.erase jk_max, (termJK jk).natDegree < (termJK jk_max).natDegree := by
          intro jk hjk
          have hmem : jk ∈ NZ := Finset.mem_of_mem_erase hjk
          have hne_jk : jk ≠ jk_max := (Finset.mem_erase.mp hjk).1
          have hle := hmax jk hmem
          have hneq : (termJK jk).natDegree ≠ (termJK jk_max).natDegree :=
            fun heq => hne_jk (hdeg_inj hmem hjk_max heq)
          omega
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨?_, hlt_all⟩
        rcases hne_er with ⟨jk₀, hjk₀⟩
        exact lt_of_le_of_lt (Nat.zero_le _) (hlt_all jk₀ hjk₀)
    have hmax_ne : termJK jk_max ≠ 0 := by
      have hu_ne : uPoly jk_max.1 jk_max.2 ≠ 0 := (Finset.mem_filter.mp hjk_max).2
      have hb_ne : basePoly jk_max.1 jk_max.2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (pow_ne_zero _ hG_ne))
          (pow_ne_zero _ Polynomial.X_ne_zero)
      exact mul_ne_zero hu_ne hb_ne
    rw [hPhi_eq]
    rcases hrest_lt with hlt | h0
    · intro hPhi0
      have hd := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
      rw [hPhi0, Polynomial.natDegree_zero] at hd
      have hpos : 0 < (termJK jk_max).natDegree := by
        rw [hdeg_jk jk_max hjk_max]
        have : 1 ≤ p - 1 := by omega
        have : 1 ≤ (p - 1) * qp := Nat.mul_pos (by omega) hqp_pos
        omega
      omega
    · rw [h0, add_zero]
      exact hmax_ne
  -- Step B: Upper bound `Phi.natDegree <= (L + 1) * q`.
  have hPhi_deg : Phi.natDegree ≤ (L + 1) * q := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ => ?_⟩
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [hbase_deg j k]
    have hu := hu_deg j k
    have hj : j.val ≤ p - 1 := by omega
    have hk : k.val + 1 ≤ L := k.isLt
    have h1 : (p - 1) * qp + j.val * qp + qp ≤ 2 * q := by
      have : (p - 1) + j.val + 1 ≤ 2 * p := by omega
      calc
        (p - 1) * qp + j.val * qp + qp = ((p - 1) + j.val + 1) * qp := by ring
        _ ≤ (2 * p) * qp := Nat.mul_le_mul_right qp this
        _ = 2 * (p * qp) := by ring
        _ = 2 * q := by rw [hq_pqp]
    have h2 : k.val * q + 2 * q ≤ (L + 1) * q := by
      have : k.val + 2 ≤ L + 1 := by omega
      calc
        k.val * q + 2 * q = (k.val + 2) * q := by ring
        _ ≤ (L + 1) * q := Nat.mul_le_mul_right q this
    omega
  -- Step C: Every `x ∈ S` satisfies `(X - C x)^M ∣ Phi`.
  have hvanish : ∀ x ∈ S, (X - C x) ^ M ∣ Phi := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
    have hxq : x ^ q = x := by
      dsimp [q]
      rw [← hcard]
      exact FiniteField.pow_card x
    apply X_sub_C_pow_dvd_of_hasseDeriv_eval_zero
    intro n hn
    have hbase_pow : ∀ j k, ∃ H : K[X], basePoly j k = H ^ Q := by
      intro j k
      refine ⟨X ^ ((p - 1 - j.val) * Qp) * G ^ j.val * X ^ (Q * k.val), ?_⟩
      dsimp only [basePoly]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : (p - 1 - j.val) * Qp * Q = (p - 1 - j.val) * qp := by
        rw [mul_assoc, mul_comm Qp Q, ← hqp_eq]
      have h2 : j.val * Q = Q * j.val := mul_comm _ _
      have h3 : Q * k.val * Q = q * k.val := by rw [hq_eq]; ring
      rw [h1, h2, h3]
    have hHD : Polynomial.hasseDeriv n Phi =
        ∑ j : Fin p, ∑ k : Fin L, Polynomial.hasseDeriv n (uPoly j k) * basePoly j k := by
      dsimp only [Phi]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨H, hH⟩ := hbase_pow j k
      rw [hH]
      exact hasseDeriv_mul_pow_char_pow m n hn (uPoly j k) H
    rw [hHD]
    have hsum_eval : ∀ {ι : Type} (s : Finset ι) (f : ι → K[X]),
        (∑ t ∈ s, f t).eval x = ∑ t ∈ s, (f t).eval x := by
      intro ι s f; rw [← Polynomial.coe_evalRingHom, map_sum]
    rw [hsum_eval]
    simp_rw [hsum_eval]
    simp only [Polynomial.eval_mul]
    -- Show each `basePoly j k` evaluated at `x` factors as `x^((p-1)*(qp - Qp)) * (x^k * x^((p-1-j)*Qp) * (-G.eval x)^j)`.
    have hbase_eval : ∀ j k, (basePoly j k).eval x =
        x ^ ((p - 1) * (qp - Qp)) *
          (x ^ k.val * x ^ ((p - 1 - j.val) * Qp) * (-(G.eval x)) ^ j.val) := by
      intro j k
      dsimp only [basePoly]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_X, pow_mul (G.eval x) Q j.val, hS_Gpow x hx,
        pow_mul x q k.val, hxq]
      have hneg : (-(x ^ (qp - Qp) * G.eval x)) ^ j.val =
          x ^ (j.val * (qp - Qp)) * (-(G.eval x)) ^ j.val := by
        rw [show -(x ^ (qp - Qp) * G.eval x) = x ^ (qp - Qp) * -(G.eval x) by ring,
          mul_pow, ← pow_mul, mul_comm (qp - Qp) j.val]
      rw [hneg]
      have hQp_le_qp : Qp ≤ qp := by rw [hqp_eq]; exact Nat.le_mul_of_pos_left Qp hQ_pos
      have hjle : j.val ≤ p - 1 := by omega
      have hexp_eq : (p - 1 - j.val) * qp + j.val * (qp - Qp) =
          (p - 1) * (qp - Qp) + (p - 1 - j.val) * Qp := by
        have h1 : (p - 1 - j.val) * qp = (p - 1 - j.val) * (qp - Qp) + (p - 1 - j.val) * Qp := by
          rw [← mul_add, Nat.sub_add_cancel hQp_le_qp]
        rw [h1]
        have h2 : (p - 1 - j.val) * (qp - Qp) + j.val * (qp - Qp) = (p - 1) * (qp - Qp) := by
          rw [← add_mul, Nat.sub_add_cancel hjle]
        omega
      calc
        x ^ ((p - 1 - j.val) * qp) * (x ^ (j.val * (qp - Qp)) * (-G.eval x) ^ j.val) * x ^ k.val
            = (x ^ ((p - 1 - j.val) * qp) * x ^ (j.val * (qp - Qp))) *
                ((-G.eval x) ^ j.val * x ^ k.val) := by ring
        _ = x ^ ((p - 1) * (qp - Qp) + (p - 1 - j.val) * Qp) *
                ((-G.eval x) ^ j.val * x ^ k.val) := by rw [← pow_add, hexp_eq]
        _ = x ^ ((p - 1) * (qp - Qp)) *
              (x ^ k.val * x ^ ((p - 1 - j.val) * Qp) * (-G.eval x) ^ j.val) := by
            rw [pow_add]; ring
    simp_rw [hbase_eval]
    -- Factor out `x^((p-1)*(qp - Qp))` and recognize `Rn.eval x = 0`.
    let Rn : K[X] := ∑ idx : Fin p × Fin L × Fin D,
      C (lam idx) * termPoly n idx.1 idx.2.1 idx.2.2
    have hRn_zero : Rn = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      by_cases hd : d < degBound
      · exact congrFun hTlam (⟨n, hn⟩, ⟨d, hd⟩)
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_lt_of_le ?_ (Nat.le_of_not_lt hd)
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        refine ⟨by dsimp [degBound]; omega, fun idx _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hterm_deg n idx.1 idx.2.1 idx.2.2)
    have hRn_eval : ∑ j : Fin p, ∑ k : Fin L,
        (Polynomial.hasseDeriv n (uPoly j k)).eval x *
          (x ^ ((p - 1) * (qp - Qp)) *
            (x ^ k.val * x ^ ((p - 1 - j.val) * Qp) * (-G.eval x) ^ j.val)) =
        x ^ ((p - 1) * (qp - Qp)) * Rn.eval x := by
      dsimp only [Rn]
      rw [hsum_eval, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [uPoly]
      rw [map_sum, hsum_eval, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hC_hd : Polynomial.hasseDeriv n (C (lam (j, k, i)) * X ^ i.val) =
          C (lam (j, k, i)) * Polynomial.hasseDeriv n (X ^ i.val) := by
        rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
      rw [hC_hd]
      dsimp only [termPoly]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_neg]
      ring
    rw [hRn_eval, hRn_zero, Polynomial.eval_zero, mul_zero]
  -- Step D: Count roots with multiplicity `M = Q`.
  have hcop : (S : Set K).Pairwise (fun u v => IsCoprime ((X - C u) ^ M) ((X - C v) ^ M)) := by
    intro u _ v _ huv
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huv))).pow
  have hprod_dvd : (∏ x ∈ S, (X - C x) ^ M) ∣ Phi := Finset.prod_dvd_of_coprime hcop hvanish
  have hMS : M * S.card ≤ Phi.natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hPhi_ne
    rw [Polynomial.natDegree_prod_of_monic S (fun x => (X - C x) ^ M)
      (fun x _ => (Polynomial.monic_X_sub_C x).pow M)] at hle
    simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_comm] using hle
  have hQS : Q * S.card ≤ Q * (qp + 5 * Q) := by
    have h1 : (L + 1) * q = Q * (qp + 5 * Q) := by
      dsimp only [L]
      calc
        (Qp + 4 + 1) * q = Qp * (Q * Q) + 5 * (Q * Q) := by rw [hq_eq]; ring
        _ = Q * (Q * Qp + 5 * Q) := by ring
        _ = Q * (qp + 5 * Q) := by rw [hqp_eq]
    exact (hMS.trans hPhi_deg).trans_eq h1
  exact Nat.le_of_mul_le_mul_left hQS hQ_pos

/-- Consequence of Stepanov's upper bound: `‖kloostermanSumField (2*m) a b‖ <= 5 * p^2 * p^m`. -/
theorem norm_kloostermanSumField_even_le {K : Type*} [Field K] [Fintype K] {p m : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hm : 3 ≤ m) (hcard : Fintype.card K = p ^ (2 * m))
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖kloostermanSumField hcard a b‖ ≤ 5 * (p : ℝ) ^ 2 * (p : ℝ) ^ m := by
  classical
  have hp : p.Prime := Fact.out
  let aK : K := algebraMap (ZMod p) K a
  let bK : K := algebraMap (ZMod p) K b
  let fib : ZMod p → Finset K := fun c =>
    ((Finset.univ : Finset K).erase 0).filter (fun x => zmodTrace hcard (aK * x + bK * x⁻¹) = c)
  have hsum_fib : ∑ c : ZMod p, (fib c).card = p ^ (2 * m) - 1 := by
    have h1 : ∑ c : ZMod p, (fib c).card = ((Finset.univ : Finset K).erase 0).card := by
      have := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset K).erase 0) (t := (Finset.univ : Finset (ZMod p)))
        (f := fun x => zmodTrace hcard (aK * x + bK * x⁻¹))
        (fun _ _ => Finset.mem_univ _)
      exact this.symm
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have hK_eq : kloostermanSumField hcard a b =
      ∑ c : ZMod p, ((((fib c).card : ℝ) - (p : ℝ) ^ (2 * m - 1) : ℝ) : ℂ) * ZMod.stdAddChar c := by
    have h1 : kloostermanSumField hcard a b = ∑ c : ZMod p, ((fib c).card : ℂ) * ZMod.stdAddChar c := by
      unfold kloostermanSumField
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => zmodTrace hcard (aK * x + bK * x⁻¹))
        (t := (Finset.univ : Finset (ZMod p))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hconst : ∑ x ∈ fib c, ZMod.stdAddChar (zmodTrace hcard (aK * x + bK * x⁻¹)) =
          ∑ _x ∈ fib c, ZMod.stdAddChar c :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hchar_zero : ∑ c : ZMod p, ZMod.stdAddChar c = 0 := by
      simpa using sum_stdAddChar_mul (q := p) (1 : ZMod p)
    rw [h1]
    have hsub : ∑ c : ZMod p, ((((fib c).card : ℝ) - (p : ℝ) ^ (2 * m - 1) : ℝ) : ℂ) * ZMod.stdAddChar c =
        (∑ c : ZMod p, ((fib c).card : ℂ) * ZMod.stdAddChar c) -
        (((p : ℝ) ^ (2 * m - 1) : ℝ) : ℂ) * ∑ c : ZMod p, ZMod.stdAddChar c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      push_cast
      ring
    rw [hsub, hchar_zero, mul_zero, sub_zero]
  have hup : ∀ c : ZMod p, ((fib c).card : ℝ) - (p ^ (2 * m - 1) : ℝ) ≤ 5 * (p : ℝ) ^ m := by
    intro c
    have hnat := stepanov_trace_fiber_card_le hm hcard ha hb c
    have hreal : ((fib c).card : ℝ) ≤ (p ^ (2 * m - 1) : ℝ) + 5 * (p : ℝ) ^ m := by
      exact_mod_cast hnat
    linarith
  have hdiff_abs : ∀ c : ZMod p,
      |((fib c).card : ℝ) - (p ^ (2 * m - 1) : ℝ)| ≤ 5 * (p : ℝ) * (p : ℝ) ^ m := by
    intro c
    rw [abs_le]
    constructor
    · -- Lower bound from `∑_{c' != c} (fib c').card <= (p - 1) * (p^(2m-1) + 5*p^m)`.
      have htot : (∑ c' : ZMod p, ((fib c').card : ℝ)) = (p : ℝ) ^ (2 * m) - 1 := by
        rw [← Nat.cast_sum, hsum_fib]
        have hpos : 1 ≤ p ^ (2 * m) := Nat.one_le_pow _ _ hp.pos
        rw [Nat.cast_sub hpos]
        simp
      have hsplit : ∑ c' : ZMod p, ((fib c').card : ℝ) =
          ((fib c).card : ℝ) + ∑ c' ∈ Finset.univ.erase c, ((fib c').card : ℝ) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)).symm
      have hrest : ∑ c' ∈ Finset.univ.erase c, ((fib c').card : ℝ) ≤
          ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * m - 1) + 5 * (p : ℝ) ^ m) := by
        calc
          ∑ c' ∈ Finset.univ.erase c, ((fib c').card : ℝ)
              ≤ ∑ _c' ∈ Finset.univ.erase c, ((p : ℝ) ^ (2 * m - 1) + 5 * (p : ℝ) ^ m) :=
                Finset.sum_le_sum fun c' _ => by linarith [hup c']
          _ = (((Finset.univ : Finset (ZMod p)).erase c).card : ℝ) *
                ((p : ℝ) ^ (2 * m - 1) + 5 * (p : ℝ) ^ m) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((p - 1 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * m - 1) + 5 * (p : ℝ) ^ m) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card]
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_lt.le]; simp
      have hpow_rel : (p : ℝ) * (p : ℝ) ^ (2 * m - 1) = (p : ℝ) ^ (2 * m) := by
        rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
      have hpm : (1 : ℝ) ≤ (p : ℝ) ^ m := by
        exact_mod_cast Nat.one_le_pow m p hp.pos
      rw [hp1] at hrest
      nlinarith [htot, hsplit, hrest, hpow_rel, hpm]
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      nlinarith [hup c, pow_nonneg (Nat.cast_nonneg (α := ℝ) p) m]
  rw [hK_eq]
  calc
    ‖∑ c : ZMod p, ((((fib c).card : ℝ) - (p : ℝ) ^ (2 * m - 1) : ℝ) : ℂ) * ZMod.stdAddChar c‖
        ≤ ∑ c : ZMod p, ‖((((fib c).card : ℝ) - (p : ℝ) ^ (2 * m - 1) : ℝ) : ℂ) * ZMod.stdAddChar c‖ :=
          norm_sum_le _ _
    _ = ∑ c : ZMod p, |((fib c).card : ℝ) - (p : ℝ) ^ (2 * m - 1)| := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [norm_mul, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _c : ZMod p, (5 * (p : ℝ) * (p : ℝ) ^ m) := Finset.sum_le_sum fun c _ => hdiff_abs c
    _ = 5 * (p : ℝ) ^ 2 * (p : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

/-! ## Section 3: Carlitz Elementary Degree-2 L-Function and Recurrence `S_r = -(α^r + β^r)` -/

/-- Additive functional `s1(f) = -f.coeff (deg f - 1)` (sum of roots for monic `f`). -/
def polyRootSum {p : ℕ} (f : (ZMod p)[X]) : ZMod p :=
  if f.natDegree = 0 then 0 else -(f.coeff (f.natDegree - 1))

/-- Additive functional `s_{-1}(f) = -f.coeff 1 * (f.coeff 0)⁻¹` (sum of inverse roots). -/
def polyInvRootSum {p : ℕ} (f : (ZMod p)[X]) : ZMod p :=
  if f.natDegree = 0 then 0 else -(f.coeff 1 * (f.coeff 0)⁻¹)

/-- Completely multiplicative Kloosterman character on monic polynomials `f` with `f(0) != 0`. -/
noncomputable def kloostPsi {p : ℕ} [Fact p.Prime] (a b : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  ZMod.stdAddChar (a * polyRootSum f + b * polyInvRootSum f)

private lemma polyRootSum_one {p : ℕ} : polyRootSum (1 : (ZMod p)[X]) = 0 := by
  simp [polyRootSum]

private lemma polyInvRootSum_one {p : ℕ} : polyInvRootSum (1 : (ZMod p)[X]) = 0 := by
  simp [polyInvRootSum]

private lemma polyRootSum_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) :
    polyRootSum (f * g) = polyRootSum f + polyRootSum g := by
  by_cases hf0 : f.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf hf0, one_mul, polyRootSum_one, zero_add]
  · by_cases hg0 : g.natDegree = 0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hg hg0, mul_one, polyRootSum_one, add_zero]
    · have hfg_deg : (f * g).natDegree = f.natDegree + g.natDegree :=
        Polynomial.natDegree_mul hf.ne_zero hg.ne_zero
      unfold polyRootSum
      rw [ite_eq_right (by omega), ite_eq_right hf0, ite_eq_right hg0, hfg_deg]
      have hcoeff : (f * g).coeff (f.natDegree + g.natDegree - 1) =
          f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) := by
        rw [Polynomial.coeff_mul]
        have hmem1 : (f.natDegree - 1, g.natDegree) ∈
            Finset.HasAntidiagonal.antidiagonal (f.natDegree + g.natDegree - 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        have hmem2 : (f.natDegree, g.natDegree - 1) ∈
            Finset.HasAntidiagonal.antidiagonal (f.natDegree + g.natDegree - 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        have hne12 : (f.natDegree - 1, g.natDegree) ≠ (f.natDegree, g.natDegree - 1) := by
          intro h; have := congrArg Prod.fst h; omega
        have hsub : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (f.natDegree + g.natDegree - 1),
            f.coeff x.1 * g.coeff x.2 =
            ∑ x ∈ ({(f.natDegree - 1, g.natDegree), (f.natDegree, g.natDegree - 1)} :
              Finset (ℕ × ℕ)), f.coeff x.1 * g.coeff x.2 := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hmem1
            · rw [Finset.mem_singleton.mp hx]; exact hmem2
          · rintro ⟨i, j⟩ hij hnot
            have hij_eq : i + j = f.natDegree + g.natDegree - 1 :=
              Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            by_cases hi : f.natDegree < i
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
            · by_cases hj : g.natDegree < j
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
              · exfalso
                apply hnot
                have : (i = f.natDegree - 1 ∧ j = g.natDegree) ∨
                    (i = f.natDegree ∧ j = g.natDegree - 1) := by omega
                rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        rw [hsub, Finset.sum_pair hne12]
        have hf_lc : f.coeff f.natDegree = 1 := hf.leadingCoeff
        have hg_lc : g.coeff g.natDegree = 1 := hg.leadingCoeff
        rw [hf_lc, hg_lc, mul_one, one_mul]
      rw [hcoeff]
      ring

private lemma polyInvRootSum_mul {p : ℕ} [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    polyInvRootSum (f * g) = polyInvRootSum f + polyInvRootSum g := by
  by_cases hdf : f.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf hdf, one_mul, polyInvRootSum_one, zero_add]
  · by_cases hdg : g.natDegree = 0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hg hdg, mul_one, polyInvRootSum_one, add_zero]
    · have hfg_deg : (f * g).natDegree = f.natDegree + g.natDegree :=
        Polynomial.natDegree_mul hf.ne_zero hg.ne_zero
      unfold polyInvRootSum
      rw [ite_eq_right (by omega), ite_eq_right hdf, ite_eq_right hdg]
      have h0 : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := Polynomial.mul_coeff_zero f g
      have h1 : (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) 1]
        simp [Finset.sum_range_succ]
      rw [h0, h1]
      field_simp [hf0, hg0]
      ring

private lemma kloostPsi_one {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    kloostPsi a b 1 = 1 := by
  simp [kloostPsi, polyRootSum_one, polyInvRootSum_one]

private lemma kloostPsi_mul {p : ℕ} [Fact p.Prime] (a b : ZMod p) {f g : (ZMod p)[X]}
    (hf : f.Monic) (hg : g.Monic) (hf0 : f.coeff 0 ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    kloostPsi a b (f * g) = kloostPsi a b f * kloostPsi a b g := by
  unfold kloostPsi
  rw [polyRootSum_mul hf hg, polyInvRootSum_mul hf hg hf0 hg0,
    mul_add, mul_add, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Finset of monic polynomials of degree `d` over `ZMod p` with nonzero constant term. -/
noncomputable def monicNz (p d : ℕ) [NeZero p] : Finset (ZMod p)[X] :=
  match d with
  | 0 => {1}
  | d + 1 =>
    (Finset.univ : Finset (Fin (d + 1) → ZMod p)).filter (fun c => c 0 ≠ 0) |>.image
      (fun c => X ^ (d + 1) + ∑ i : Fin (d + 1), C (c i) * X ^ i.val)

private lemma mem_monicNz {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ monicNz p d ↔ f.Monic ∧ f.natDegree = d ∧ f.coeff 0 ≠ 0 := by
  cases d with
  | zero =>
    simp only [monicNz, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨Polynomial.monic_one, Polynomial.natDegree_one, by simp⟩
    · rintro ⟨hm, hd, _⟩; exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  | succ d =>
    simp only [monicNz, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc0, rfl⟩
      have hlow : (∑ i : Fin (d + 1), C (c i) * X ^ i.val).natDegree < d + 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨Nat.succ_pos d, fun i _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.isLt⟩
      have hmon : (X ^ (d + 1) + ∑ i : Fin (d + 1), C (c i) * X ^ i.val).Monic := by
        rw [add_comm]
        exact (Polynomial.monic_X_pow (d + 1)).add_of_right
          (Polynomial.degree_lt_degree (by simpa [Polynomial.natDegree_X_pow] using hlow))
      have hdeg : (X ^ (d + 1) + ∑ i : Fin (d + 1), C (c i) * X ^ i.val).natDegree = d + 1 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hlow),
          Polynomial.natDegree_X_pow]
      have h0 : (X ^ (d + 1) + ∑ i : Fin (d + 1), C (c i) * X ^ i.val).coeff 0 = c 0 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (Nat.succ_ne_zero d).symm, zero_add,
          ← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp
        · intro i _ hi0
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hi0 (Fin.ext h.symm))]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      exact ⟨hmon, hdeg, by rwa [h0]⟩
    · rintro ⟨hm, hd, h0⟩
      refine ⟨fun i => f.coeff i.val, by simpa using h0, ?_⟩
      ext k
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hk : k < d + 1
      · rw [ite_eq_right (by omega), zero_add]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hik
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hik (Fin.ext h.symm))]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · have hsum0 : ∑ i : Fin (d + 1), (C (f.coeff i.val) * X ^ i.val).coeff k = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        rw [hsum0, add_zero]
        by_cases hkeq : k = d + 1
        · subst hkeq
          rw [ite_eq_left rfl, ← hd]
          exact hm.leadingCoeff.symm
        · rw [ite_eq_right hkeq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Exact degree-`d` coefficient sum of the Carlitz L-series: `1, S_1(a,b;p), p, 0, 0, ...`. -/
theorem sum_monicNz_kloostPsi {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ℕ) :
    ∑ f ∈ monicNz p d, kloostPsi a b f =
      match d with
      | 0 => 1
      | 1 => kloostermanSum a b
      | 2 => (p : ℂ)
      | _ + 3 => 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hbuild_inj : ∀ k : ℕ, Set.InjOn
      (fun c : Fin (k + 1) → ZMod p => X ^ (k + 1) + ∑ i : Fin (k + 1), C (c i) * X ^ i.val)
      (↑((Finset.univ : Finset (Fin (k + 1) → ZMod p)).filter (fun c => c 0 ≠ 0))) := by
    intro k c₁ _ c₂ _ heq
    funext i
    have hcoeff := congrArg (fun q : (ZMod p)[X] => q.coeff i.val) heq
    have heval : ∀ c : Fin (k + 1) → ZMod p,
        (X ^ (k + 1) + ∑ j : Fin (k + 1), C (c j) * X ^ j.val).coeff i.val = c i := by
      intro c
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_add,
        ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hji (Fin.ext h.symm))]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [heval c₁, heval c₂] at hcoeff
    exact hcoeff
  have hcoeff_poly : ∀ (k : ℕ) (c : Fin (k + 1) → ZMod p) (i : Fin (k + 1)),
      (X ^ (k + 1) + ∑ j : Fin (k + 1), C (c j) * X ^ j.val).coeff i.val = c i := by
    intro k c i
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_add,
      ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h => hji (Fin.ext h.symm))]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hdeg_poly : ∀ (k : ℕ) (c : Fin (k + 1) → ZMod p),
      (X ^ (k + 1) + ∑ j : Fin (k + 1), C (c j) * X ^ j.val).natDegree = k + 1 := by
    intro k c
    have hlow : (∑ j : Fin (k + 1), C (c j) * X ^ j.val).natDegree < k + 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨Nat.succ_pos k, fun j _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt⟩
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa [Polynomial.natDegree_X_pow] using hlow),
      Polynomial.natDegree_X_pow]
  match d with
  | 0 =>
    simp [monicNz, kloostPsi_one]
  | 1 =>
    unfold monicNz
    rw [Finset.sum_image (hbuild_inj 0)]
    unfold kloostermanSum
    refine Finset.sum_bij (fun c hc => Units.mk0 (-(c 0)) (neg_ne_zero.mpr (Finset.mem_filter.mp hc).2)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ h₁ c₂ h₂ heq
      have hv := congrArg Units.val heq
      simp only [Units.val_mk0] at hv
      funext i
      rw [Fin.eq_zero i]
      exact neg_inj.mp hv
    · intro u _
      refine ⟨fun _ => -(u : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr u.ne_zero⟩, ?_⟩
      apply Units.ext
      simp
    · intro c hc
      have hc0 : c 0 ≠ 0 := (Finset.mem_filter.mp hc).2
      unfold kloostPsi polyRootSum polyInvRootSum
      rw [hdeg_poly 0 c, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h0 : (X ^ 1 + ∑ j : Fin 1, C (c j) * X ^ j.val).coeff 0 = c 0 := hcoeff_poly 0 c 0
      have h1 : (X ^ 1 + ∑ j : Fin 1, C (c j) * X ^ j.val).coeff 1 = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl]
        have hz : (∑ j : Fin 1, C (c j) * X ^ j.val).coeff 1 = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
          apply Finset.sum_eq_zero; intro j _
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        rw [hz, add_zero]
      simp only [Nat.add_sub_cancel, h0, h1, Units.val_mk0, Units.val_inv_eq_inv_val]
      congr 1
      rw [inv_neg]
      ring
  | 2 =>
    unfold monicNz
    rw [Finset.sum_image (hbuild_inj 1)]
    let e : (Fin 2 → ZMod p) ≃ ZMod p × ZMod p :=
      { toFun := fun c => (c 0, c 1)
        invFun := fun xy i => if i = 0 then xy.1 else xy.2
        left_inv := fun c => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨x, y⟩ => rfl }
    have hre : ∑ c ∈ (Finset.univ : Finset (Fin 2 → ZMod p)).filter (fun c => c 0 ≠ 0),
        kloostPsi a b (X ^ 2 + ∑ i : Fin 2, C (c i) * X ^ i.val) =
        ∑ c₀ ∈ (Finset.univ : Finset (ZMod p)).erase 0, ∑ c₁ : ZMod p,
          ZMod.stdAddChar (-(c₁ * (a + b * c₀⁻¹))) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun c _ => (c 0, c 1)) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2, Finset.mem_univ _⟩,
          Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ heq
        funext i; fin_cases i
        · exact congrArg Prod.fst heq
        · exact congrArg Prod.snd heq
      · rintro ⟨x, y⟩ hxy
        have hx : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hxy).1).1
        refine ⟨e.symm (x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro c _
        unfold kloostPsi polyRootSum polyInvRootSum
        rw [hdeg_poly 1 c, ite_eq_right (by omega), ite_eq_right (by omega)]
        have h0 : (X ^ 2 + ∑ j : Fin 2, C (c j) * X ^ j.val).coeff 0 = c 0 := hcoeff_poly 1 c 0
        have h1 : (X ^ 2 + ∑ j : Fin 2, C (c j) * X ^ j.val).coeff 1 = c 1 := hcoeff_poly 1 c 1
        rw [show (1 + 1 : ℕ) - 1 = 1 from rfl, h1, h0]
        congr 1
        ring
    rw [hre]
    have hinner : ∀ c₀ : ZMod p,
        ∑ c₁ : ZMod p, ZMod.stdAddChar (-(c₁ * (a + b * c₀⁻¹))) =
          if a + b * c₀⁻¹ = 0 then (p : ℂ) else 0 := by
      intro c₀
      have hneg : ∀ c₁ : ZMod p, -(c₁ * (a + b * c₀⁻¹)) = c₁ * (-(a + b * c₀⁻¹)) := fun c₁ => by ring
      simp_rw [hneg]
      rw [sum_stdAddChar_mul]
      by_cases h0 : a + b * c₀⁻¹ = 0
      · rw [ite_eq_left (by simp [h0]), ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (neg_eq_zero.mp h)), ite_eq_right h0]
    simp_rw [hinner]
    let cstar : ZMod p := -(b * a⁻¹)
    have hcstar_ne : cstar ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb (inv_ne_zero ha))
    rw [Finset.sum_eq_single cstar]
    · have hzero : a + b * cstar⁻¹ = 0 := by
        dsimp [cstar]
        field_simp [ha, hb]
        ring
      rw [ite_eq_left hzero]
    · intro c₀ hc₀ hne
      have hc₀0 : c₀ ≠ 0 := (Finset.mem_erase.mp hc₀).1
      rw [ite_eq_right]
      intro h0
      apply hne
      have hmul : a * c₀ + b = 0 := by
        have := congrArg (fun z => z * c₀) h0
        simp only [add_mul, mul_assoc, inv_mul_cancel₀ hc₀0, mul_one, zero_mul] at this
        exact this
      have : c₀ = -(b * a⁻¹) := by
        apply mul_left_cancel₀ ha
        calc
          a * c₀ = -b := eq_neg_of_add_eq_zero_left hmul
          _ = a * -(b * a⁻¹) := by field_simp [ha]
      exact this
    · intro hnot
      exact False.elim (hnot (Finset.mem_erase.mpr ⟨hcstar_ne, Finset.mem_univ _⟩))
  | k + 3 =>
    unfold monicNz
    rw [Finset.sum_image (hbuild_inj (k + 2))]
    -- Group over the free `(k+2)`-th coefficient `c (Fin.last (k+2))` which ONLY appears in `polyRootSum`!
    let topIdx : Fin (k + 3) := ⟨k + 2, by omega⟩
    let dropTop (c : Fin (k + 3) → ZMod p) : Fin (k + 2) → ZMod p := fun i => c ⟨i.val, by omega⟩
    let mkC (r : Fin (k + 2) → ZMod p) (t : ZMod p) : Fin (k + 3) → ZMod p :=
      fun i => if h : i.val < k + 2 then r ⟨i.val, h⟩ else t
    let Rset := (Finset.univ : Finset (Fin (k + 2) → ZMod p)).filter (fun r => r 0 ≠ 0)
    have hre : ∑ c ∈ (Finset.univ : Finset (Fin (k + 3) → ZMod p)).filter (fun c => c 0 ≠ 0),
        kloostPsi a b (X ^ (k + 3) + ∑ i : Fin (k + 3), C (c i) * X ^ i.val) =
        ∑ r ∈ Rset, ∑ t : ZMod p,
          kloostPsi a b (X ^ (k + 3) + ∑ i : Fin (k + 3), C (mkC r t i) * X ^ i.val) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun c _ => (dropTop c, c topIdx)) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩,
          Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        funext i
        by_cases hi : i.val < k + 2
        · exact congrFun h1 ⟨i.val, hi⟩
        · have hi_lt : i.val < k + 3 := i.isLt
          have htop_val : topIdx.val = k + 2 := rfl
          have : i = topIdx := Fin.ext (by omega)
          rw [this]; exact h2
      · rintro ⟨r, t⟩ hrt
        have hr0 : r 0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hrt).1).2
        refine ⟨mkC r t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [mkC] using hr0⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · funext i; simp [dropTop, mkC, i.isLt]
        · simp [mkC, topIdx]
      · intro c _
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < k + 2
        · simp [mkC, dropTop, hi]
        · have hi_lt : i.val < k + 3 := i.isLt
          have htop_val : topIdx.val = k + 2 := rfl
          have : i = topIdx := Fin.ext (by omega)
          rw [this]; simp [mkC, topIdx]
    rw [hre]
    apply Finset.sum_eq_zero
    intro r _
    have hsplit : ∀ t : ZMod p,
        kloostPsi a b (X ^ (k + 3) + ∑ i : Fin (k + 3), C (mkC r t i) * X ^ i.val) =
          ZMod.stdAddChar (-(b * (r ⟨1, by omega⟩ * (r 0)⁻¹))) *
            ZMod.stdAddChar (t * (-a)) := by
      intro t
      unfold kloostPsi polyRootSum polyInvRootSum
      rw [hdeg_poly (k + 2) (mkC r t), ite_eq_right (by omega), ite_eq_right (by omega)]
      have h0 : (X ^ (k + 3) + ∑ j : Fin (k + 3), C (mkC r t j) * X ^ j.val).coeff 0 = mkC r t 0 :=
        hcoeff_poly (k + 2) (mkC r t) 0
      have h1 : (X ^ (k + 3) + ∑ j : Fin (k + 3), C (mkC r t j) * X ^ j.val).coeff 1 = mkC r t ⟨1, by omega⟩ :=
        hcoeff_poly (k + 2) (mkC r t) ⟨1, by omega⟩
      have htop : (X ^ (k + 3) + ∑ j : Fin (k + 3), C (mkC r t j) * X ^ j.val).coeff (k + 2) = mkC r t topIdx :=
        hcoeff_poly (k + 2) (mkC r t) topIdx
      have h0' : mkC r t 0 = r 0 := by simp [mkC]
      have h1' : mkC r t ⟨1, by omega⟩ = r ⟨1, by omega⟩ := by simp [mkC]
      have htop' : mkC r t topIdx = t := by simp [mkC, topIdx]
      rw [show (k + 2 + 1) - 1 = k + 2 by omega, htop, htop', h1, h1', h0, h0',
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, sum_stdAddChar_mul, ite_eq_right (neg_ne_zero.mpr ha), mul_zero]

/-- Set of monic irreducible polynomials `π ≠ X` over `ZMod p` of degree `<= R`. -/
noncomputable def irredNzLe (p R : ℕ) [NeZero p] : Finset (ZMod p)[X] :=
  (Finset.Icc 1 R).biUnion (fun d => (monicNz p d).filter Irreducible)

private lemma mem_irredNzLe {p R : ℕ} [Fact p.Prime] {π : (ZMod p)[X]} :
    π ∈ irredNzLe p R ↔ π.Monic ∧ Irreducible π ∧ 1 ≤ π.natDegree ∧ π.natDegree ≤ R ∧ π.coeff 0 ≠ 0 := by
  simp only [irredNzLe, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_monicNz]
  constructor
  · rintro ⟨d, ⟨hd1, hdR⟩, ⟨hmon, rfl, h0⟩, hirr⟩
    exact ⟨hmon, hirr, hd1, hdR, h0⟩
  · rintro ⟨hmon, hirr, hd1, hdR, h0⟩
    exact ⟨π.natDegree, ⟨hd1, hdR⟩, ⟨hmon, rfl, h0⟩, hirr⟩

/-- Formal power series identity `(1 + S_1 T + p T^2) * ∏_{π ∈ irredNzLe p R} (1 - ψ(π) T^{deg π}) ≡ 1 (mod T^{R+1})`. -/
private lemma carlitz_powerSeries_mul_eq_one {p R : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (_hR : 2 ≤ R) :
    let L : PowerSeries ℂ := 1 + PowerSeries.C (kloostermanSum a b) * PowerSeries.X +
      PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2
    let PR : PowerSeries ℂ := ∏ π ∈ irredNzLe p R,
      (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)
    ∀ n ≤ R, PowerSeries.coeff n (L * PR) = if n = 0 then 1 else 0 := by
  classical
  dsimp only
  let L : PowerSeries ℂ := 1 + PowerSeries.C (kloostermanSum a b) * PowerSeries.X +
    PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2
  let S := irredNzLe p R
  let PR : PowerSeries ℂ := ∏ π ∈ S, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)
  -- For each `π ∈ S`, define its geometric inverse `G_π = ∑_{k>=0} ψ(π)^k T^(k * deg π)`.
  let geom (π : (ZMod p)[X]) : PowerSeries ℂ :=
    PowerSeries.mk fun n =>
      if π.natDegree ∣ n then (kloostPsi a b π) ^ (n / π.natDegree) else 0
  have hgeom_mul : ∀ π ∈ S,
      (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree) * geom π = 1 := by
    intro π hπ
    have hd1 : 1 ≤ π.natDegree := (mem_irredNzLe.mp hπ).2.2.1
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [geom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left (dvd_zero _), ite_eq_right (by omega), Nat.zero_div, pow_zero, mul_zero, sub_zero, ite_eq_left rfl]
    · rw [ite_eq_right hn0]
      by_cases hle : π.natDegree ≤ n
      · rw [ite_eq_left hle]
        by_cases hdvd : π.natDegree ∣ n
        · have hdvd' : π.natDegree ∣ n - π.natDegree := Nat.dvd_sub hdvd dvd_rfl
          rw [ite_eq_left hdvd, ite_eq_left hdvd']
          have hq : n / π.natDegree = (n - π.natDegree) / π.natDegree + 1 := by
            rcases hdvd with ⟨k, rfl⟩
            cases k with
            | zero => simp at hn0
            | succ k =>
              have hsub : π.natDegree * (k + 1) - π.natDegree = π.natDegree * k := by
                rw [mul_add, mul_one, Nat.add_sub_cancel]
              rw [hsub, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          rw [hq, pow_succ', sub_self]
        · have hndvd' : ¬ π.natDegree ∣ n - π.natDegree := fun h =>
            hdvd (by rw [← Nat.sub_add_cancel hle]; exact dvd_add h dvd_rfl)
          rw [ite_eq_right hdvd, ite_eq_right hndvd', mul_zero, sub_zero]
      · rw [ite_eq_right hle, mul_zero, sub_zero]
        have hndvd : ¬ π.natDegree ∣ n := fun h => hle (Nat.le_of_dvd (by omega) h)
        rw [ite_eq_right hndvd]
  let E : PowerSeries ℂ := ∏ π ∈ S, geom π
  have hPR_E : PR * E = 1 := by
    dsimp only [PR, E]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hgeom_mul
  -- Show `coeff n E = coeff n L` for every `n <= R` via UFD induction on `T ⊆ S`!
  let monicSupp (T : Finset (ZMod p)[X]) (k : ℕ) : Finset (ZMod p)[X] :=
    (monicNz p k).filter (fun f => ∀ q ∈ UniqueFactorizationMonoid.normalizedFactors f, q ∈ T)
  have hE_sub : ∀ (T : Finset (ZMod p)[X]), T ⊆ S → ∀ k : ℕ,
      PowerSeries.coeff k (∏ π ∈ T, geom π) = ∑ f ∈ monicSupp T k, kloostPsi a b f := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ k
      rw [Finset.prod_empty, PowerSeries.coeff_one]
      cases k with
      | zero =>
        rw [ite_eq_left rfl]
        have h1 : monicSupp ∅ 0 = {1} := by
          ext f
          simp only [monicSupp, Finset.mem_filter, mem_monicNz, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hm, hd, _⟩, _⟩; exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
          · rintro rfl; refine ⟨⟨Polynomial.monic_one, Polynomial.natDegree_one, by simp⟩, ?_⟩
            intro q hq; simp at hq
        rw [h1, Finset.sum_singleton, kloostPsi_one]
      | succ k =>
        rw [ite_eq_right (Nat.succ_ne_zero k)]
        have hemp : monicSupp ∅ (k + 1) = ∅ := by
          ext f
          simp only [monicSupp, Finset.mem_filter, mem_monicNz, Finset.notMem_empty, iff_false, not_and]
          rintro ⟨hm, hd, _⟩ hall
          have hnu : ¬ IsUnit f := by
            intro hu
            have := Polynomial.natDegree_eq_zero_of_isUnit hu
            omega
          have hnf_ne : UniqueFactorizationMonoid.normalizedFactors f ≠ 0 := by
            intro h0
            have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hm.ne_zero
            rw [h0, Multiset.prod_zero] at hassoc
            exact hnu (associated_one_iff_isUnit.mp hassoc.symm)
          obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hnf_ne
          exact hall q hq
        rw [hemp, Finset.sum_empty]
    | insert q T hqT ih =>
      intro hsub k
      have hqS : q ∈ S := hsub (Finset.mem_insert_self q T)
      have hTS : T ⊆ S := (Finset.subset_insert q T).trans hsub
      have hq_prop := mem_irredNzLe.mp hqS
      have hq_mon : q.Monic := hq_prop.1
      have hq_irr : Irreducible q := hq_prop.2.1
      have hq_d1 : 1 ≤ q.natDegree := hq_prop.2.2.1
      have hq_0 : q.coeff 0 ≠ 0 := hq_prop.2.2.2.2
      have hq_norm : normalize q = q :=
        Polynomial.eq_of_monic_of_associated (Polynomial.monic_normalize hq_mon.ne_zero) hq_mon
          (normalize_associated q)
      rw [Finset.prod_insert hqT, PowerSeries.coeff_mul]
      simp_rw [ih hTS]
      -- Reindex `∑_{(i, j), i + j = k} coeff i (geom q) * ∑_{g ∈ monicSupp T j} ψ(g)`
      -- as `∑_{f ∈ monicSupp (insert q T) k} ψ(f)` via `(m, g) ↦ q^m * g`.
      let pairs : Finset (ℕ × (ZMod p)[X]) :=
        (Finset.range (k + 1)).sigma (fun m => if m * q.natDegree ≤ k then monicSupp T (k - m * q.natDegree) else ∅)
          |>.image (fun mg => (mg.1, mg.2))
      have hLHS : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          PowerSeries.coeff ij.1 (geom q) * ∑ g ∈ monicSupp T ij.2, kloostPsi a b g =
          ∑ m ∈ (Finset.range (k + 1)).filter (fun m => m * q.natDegree ≤ k),
            ∑ g ∈ monicSupp T (k - m * q.natDegree), (kloostPsi a b q) ^ m * kloostPsi a b g := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (geom q) * ∑ g ∈ monicSupp T j, kloostPsi a b g) k]
        simp only [geom, PowerSeries.coeff_mk]
        have hstep1 : ∑ i ∈ Finset.range (k + 1),
            (if q.natDegree ∣ i then (kloostPsi a b q) ^ (i / q.natDegree) else 0) *
              ∑ g ∈ monicSupp T (k - i), kloostPsi a b g =
            ∑ i ∈ (Finset.range (k + 1)).filter (fun i => q.natDegree ∣ i),
              (kloostPsi a b q) ^ (i / q.natDegree) * ∑ g ∈ monicSupp T (k - i), kloostPsi a b g := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [hstep1]
        symm
        refine Finset.sum_bij (fun m _ => m * q.natDegree) ?_ ?_ ?_ ?_
        · intro m hm
          have hle : m * q.natDegree ≤ k := (Finset.mem_filter.mp hm).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_mul_left _ _⟩
        · intro m₁ _ m₂ _ heq
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q.natDegree) heq
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hi_r, ⟨m, hm_eq⟩⟩
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
          have hmk : m ≤ k := by
            have : m ≤ q.natDegree * m := Nat.le_mul_of_pos_left m (by omega)
            omega
          refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rw [mul_comm]; omega⟩, ?_⟩
          rw [hm_eq, mul_comm]
        · intro m _
          rw [Nat.mul_div_cancel _ (by omega : 0 < q.natDegree), Finset.mul_sum]
      have hq_pow_0 : ∀ n : ℕ, (q ^ n).coeff 0 ≠ 0 := fun n => by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
        exact pow_ne_zero n hq_0
      have hmon_mprod : ∀ s : Multiset (ZMod p)[X], (∀ r ∈ s, r.Monic) → s.prod.Monic := fun s hs => by
        simpa using Polynomial.monic_multiset_prod_of_monic s id hs
      rw [hLHS, Finset.sum_sigma']
      refine Finset.sum_bij (fun mg _ => q ^ mg.1 * mg.2) ?_ ?_ ?_ ?_
      · rintro ⟨m, g⟩ hmg
        rcases Finset.mem_sigma.mp hmg with ⟨hm, hg⟩
        dsimp only at hm hg
        have hm_le : m * q.natDegree ≤ k := (Finset.mem_filter.mp hm).2
        rcases Finset.mem_filter.mp hg with ⟨hg_nz, hg_fac⟩
        rcases mem_monicNz.mp hg_nz with ⟨hg_mon, hg_deg, hg_0⟩
        refine Finset.mem_filter.mpr ⟨mem_monicNz.mpr ⟨(hq_mon.pow m).mul hg_mon, ?_, ?_⟩, ?_⟩
        · rw [Polynomial.natDegree_mul (pow_ne_zero m hq_mon.ne_zero) hg_mon.ne_zero,
            Polynomial.natDegree_pow, hg_deg]
          omega
        · rw [Polynomial.mul_coeff_zero]
          exact mul_ne_zero (hq_pow_0 m) hg_0
        · intro r hr
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero m hq_mon.ne_zero) hg_mon.ne_zero,
            Multiset.mem_add] at hr
          rcases hr with hr1 | hr2
          · rw [UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hq_irr, hq_norm,
              Multiset.nsmul_singleton, Multiset.mem_replicate] at hr1
            rw [hr1.2]; exact Finset.mem_insert_self q T
          · exact Finset.mem_insert_of_mem (hg_fac r hr2)
      · rintro ⟨m₁, g₁⟩ h₁ ⟨m₂, g₂⟩ h₂ heq
        rcases Finset.mem_sigma.mp h₁ with ⟨_, hg₁⟩
        rcases Finset.mem_sigma.mp h₂ with ⟨_, hg₂⟩
        have hg₁_mon : g₁.Monic := (mem_monicNz.mp (Finset.mem_filter.mp hg₁).1).1
        have hg₂_mon : g₂.Monic := (mem_monicNz.mp (Finset.mem_filter.mp hg₂).1).1
        have hq_not_g₁ : q ∉ UniqueFactorizationMonoid.normalizedFactors g₁ := fun hmem =>
          hqT ((Finset.mem_filter.mp hg₁).2 q hmem)
        have hq_not_g₂ : q ∉ UniqueFactorizationMonoid.normalizedFactors g₂ := fun hmem =>
          hqT ((Finset.mem_filter.mp hg₂).2 q hmem)
        have hnf := congrArg (fun f => (UniqueFactorizationMonoid.normalizedFactors f).count q) heq
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero m₁ hq_mon.ne_zero) hg₁_mon.ne_zero,
          UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero m₂ hq_mon.ne_zero) hg₂_mon.ne_zero,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hq_irr, hq_norm,
          Multiset.nsmul_singleton, Multiset.nsmul_singleton,
          Multiset.count_add, Multiset.count_add,
          Multiset.count_replicate_self, Multiset.count_replicate_self,
          Multiset.count_eq_zero.mpr hq_not_g₁, Multiset.count_eq_zero.mpr hq_not_g₂,
          add_zero, add_zero] at hnf
        have hg_eq : g₁ = g₂ := mul_left_cancel₀ (pow_ne_zero m₁ hq_mon.ne_zero) (hnf ▸ heq)
        exact Sigma.ext hnf (heq_of_eq hg_eq)
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hf_nz, hf_fac⟩
        rcases mem_monicNz.mp hf_nz with ⟨hf_mon, hf_deg, hf_0⟩
        let nf := UniqueFactorizationMonoid.normalizedFactors f
        let m : ℕ := nf.count q
        let nf' : Multiset (ZMod p)[X] := nf.filter (· ≠ q)
        let g : (ZMod p)[X] := nf'.prod
        have hnf_eq : nf = Multiset.replicate m q + nf' := by
          ext r
          by_cases hr : r = q
          · subst hr; simp [m, nf']
          · simp [nf', hr, Ne.symm hr, Multiset.count_replicate]
        have hnf_mon : ∀ r ∈ nf, r.Monic := by
          intro r hr
          rw [← UniqueFactorizationMonoid.normalize_normalized_factor r hr]
          exact Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor r hr).ne_zero
        have hprod_f : nf.prod = f := by
          have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf_mon.ne_zero
          exact Polynomial.eq_of_monic_of_associated (hmon_mprod nf hnf_mon) hf_mon hassoc
        have hfg : q ^ m * g = f := by
          have h1 : nf.prod = (Multiset.replicate m q).prod * nf'.prod := by
            rw [hnf_eq, Multiset.prod_add]
          rw [Multiset.prod_replicate] at h1
          exact h1.symm.trans hprod_f
        have hg_mon : g.Monic := hmon_mprod nf' (fun r hr => hnf_mon r (Multiset.mem_filter.mp hr).1)
        have hg_0 : g.coeff 0 ≠ 0 := by
          intro h0
          have := congrArg (fun r : (ZMod p)[X] => r.coeff 0) hfg
          rw [Polynomial.mul_coeff_zero, h0, mul_zero] at this
          exact hf_0 this.symm
        have hdeg_add : m * q.natDegree + g.natDegree = k := by
          have := congrArg Polynomial.natDegree hfg
          rw [Polynomial.natDegree_mul (pow_ne_zero m hq_mon.ne_zero) hg_mon.ne_zero,
            Polynomial.natDegree_pow, hf_deg] at this
          exact this
        have hnf_g : UniqueFactorizationMonoid.normalizedFactors g = nf' := by
          have h1 : UniqueFactorizationMonoid.normalizedFactors (q ^ m * g) = nf := by rw [hfg]
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero m hq_mon.ne_zero) hg_mon.ne_zero,
            UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible hq_irr, hq_norm,
            Multiset.nsmul_singleton, hnf_eq] at h1
          exact add_left_cancel h1
        have hg_mem : g ∈ monicSupp T (k - m * q.natDegree) := by
          refine Finset.mem_filter.mpr ⟨mem_monicNz.mpr ⟨hg_mon, by omega, hg_0⟩, ?_⟩
          intro r hr
          rw [hnf_g] at hr
          have hr1 := (Multiset.mem_filter.mp hr).1
          have hr_ne : r ≠ q := (Multiset.mem_filter.mp hr).2
          exact (Finset.mem_insert.mp (hf_fac r hr1)).resolve_left hr_ne
        have hm_le_k : m ≤ k := by
          have : m ≤ m * q.natDegree := Nat.le_mul_of_pos_right m (by omega)
          omega
        have hm_mem : m ∈ (Finset.range (k + 1)).filter (fun m => m * q.natDegree ≤ k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        refine ⟨⟨m, g⟩, Finset.mem_sigma.mpr ⟨hm_mem, hg_mem⟩, hfg⟩
      · rintro ⟨m, g⟩ hmg
        rcases Finset.mem_sigma.mp hmg with ⟨_, hg⟩
        rcases mem_monicNz.mp (Finset.mem_filter.mp hg).1 with ⟨hg_mon, _, hg_0⟩
        have hpow_psi : ∀ n : ℕ, kloostPsi a b (q ^ n) = (kloostPsi a b q) ^ n := by
          intro n
          induction n with
          | zero => simp [kloostPsi_one]
          | succ n ihn =>
            rw [pow_succ, pow_succ, kloostPsi_mul a b (hq_mon.pow n) hq_mon (hq_pow_0 n) hq_0, ihn]
        rw [kloostPsi_mul a b (hq_mon.pow m) hg_mon (hq_pow_0 m) hg_0, hpow_psi m]
  have hE_eq_L : ∀ n ≤ R, PowerSeries.coeff n E = PowerSeries.coeff n L := by
    intro n hnR
    rw [show E = ∏ π ∈ S, geom π from rfl, hE_sub S Subset.rfl n]
    have hsupp_eq : monicSupp S n = monicNz p n := by
      ext f
      simp only [monicSupp, Finset.mem_filter, and_iff_left_iff_imp]
      intro hf
      rcases mem_monicNz.mp hf with ⟨hf_mon, hf_deg, hf_0⟩
      intro q hq
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
      have hmon : q.Monic := by rw [← hnorm]; exact Polynomial.monic_normalize hirr.ne_zero
      have hqdvd : q ∣ f := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        hirr.ne_zero hf_mon.ne_zero).mpr (by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, hnorm]
          exact Multiset.singleton_le.mpr hq)
      have hdeg1 : 1 ≤ q.natDegree := by
        by_contra hlt
        have hd0 : q.natDegree = 0 := by omega
        exact hirr.not_isUnit (by rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hd0]; exact isUnit_one)
      have hdegR : q.natDegree ≤ R := (Polynomial.natDegree_le_of_dvd hqdvd hf_mon.ne_zero).trans (by omega)
      have hq0 : q.coeff 0 ≠ 0 := by
        intro h0
        rcases hqdvd with ⟨g, hg⟩
        have := congrArg (fun r : (ZMod p)[X] => r.coeff 0) hg
        rw [Polynomial.mul_coeff_zero, h0, zero_mul] at this
        exact hf_0 this
      exact mem_irredNzLe.mpr ⟨hmon, hirr, hdeg1, hdegR, hq0⟩
    rw [hsupp_eq, sum_monicNz_kloostPsi ha hb n]
    dsimp only [L]
    match n with
    | 0 => simp
    | 1 => simp [PowerSeries.coeff_X_pow]
    | 2 => simp [PowerSeries.coeff_X_pow]
    | k + 3 =>
      rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega),
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero,
        add_zero, add_zero]
  intro n hnR
  have h1 : PowerSeries.coeff n (L * PR) = PowerSeries.coeff n (E * PR) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hi : ij.1 ≤ R := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
    rw [hE_eq_L ij.1 hi]
  rw [h1, mul_comm E PR, hPR_E, PowerSeries.coeff_one]

/-- Formal logarithmic derivative extraction: for any `α, β : ℂ` with `α + β = -S_1` and `α*β = p`,
    `-(α^R + β^R) = ∑_{π ∈ irredNzLe p R, deg π ∣ R} (deg π) * ψ(π)^(R / deg π)`. -/
theorem carlitz_irred_sum_eq_neg_pow_add {p R : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hR : 1 ≤ R)
    {α β : ℂ} (hsum : α + β = -kloostermanSum a b) (hprod : α * β = (p : ℂ)) :
    ∑ π ∈ (irredNzLe p R).filter (fun π => π.natDegree ∣ R),
        (π.natDegree : ℂ) * (kloostPsi a b π) ^ (R / π.natDegree) =
      -(α ^ R + β ^ R) := by
  classical
  let R' : ℕ := max R 2
  have hR'2 : 2 ≤ R' := le_max_right R 2
  have hRR' : R ≤ R' := le_max_left R 2
  let S := irredNzLe p R'
  let L : PowerSeries ℂ := 1 + PowerSeries.C (kloostermanSum a b) * PowerSeries.X +
    PowerSeries.C (p : ℂ) * PowerSeries.X ^ 2
  let PR : PowerSeries ℂ := ∏ π ∈ S, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)
  let geo (z : ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n => z ^ n)
  let geom (π : (ZMod p)[X]) : PowerSeries ℂ :=
    PowerSeries.mk fun n =>
      if π.natDegree ∣ n then (kloostPsi a b π) ^ (n / π.natDegree) else 0
  have hgeo_mul : ∀ z : ℂ, (1 - PowerSeries.C z * PowerSeries.X) * geo z = 1 := by
    intro z; ext n
    cases n with
    | zero =>
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
      simp [geo]
    | succ n =>
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [geo, pow_succ']
  have hgeom_mul : ∀ π ∈ S,
      (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree) * geom π = 1 := by
    intro π hπ
    have hd1 : 1 ≤ π.natDegree := (mem_irredNzLe.mp hπ).2.2.1
    ext n
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [geom, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      rw [ite_eq_left (dvd_zero _), ite_eq_right (by omega), Nat.zero_div, pow_zero, mul_zero, sub_zero, ite_eq_left rfl]
    · rw [ite_eq_right hn0]
      by_cases hle : π.natDegree ≤ n
      · rw [ite_eq_left hle]
        by_cases hdvd : π.natDegree ∣ n
        · have hdvd' : π.natDegree ∣ n - π.natDegree := Nat.dvd_sub hdvd dvd_rfl
          rw [ite_eq_left hdvd, ite_eq_left hdvd']
          have hq : n / π.natDegree = (n - π.natDegree) / π.natDegree + 1 := by
            rcases hdvd with ⟨k, rfl⟩
            cases k with
            | zero => simp at hn0
            | succ k =>
              have hsub : π.natDegree * (k + 1) - π.natDegree = π.natDegree * k := by
                rw [mul_add, mul_one, Nat.add_sub_cancel]
              rw [hsub, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          rw [hq, pow_succ', sub_self]
        · have hndvd' : ¬ π.natDegree ∣ n - π.natDegree := fun h =>
            hdvd (by rw [← Nat.sub_add_cancel hle]; exact dvd_add h dvd_rfl)
          rw [ite_eq_right hdvd, ite_eq_right hndvd', mul_zero, sub_zero]
      · rw [ite_eq_right hle, mul_zero, sub_zero]
        have hndvd : ¬ π.natDegree ∣ n := fun h => hle (Nat.le_of_dvd (by omega) h)
        rw [ite_eq_right hndvd]
  let E : PowerSeries ℂ := ∏ π ∈ S, geom π
  have hPR_E : PR * E = 1 := by
    dsimp only [PR, E]; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one hgeom_mul
  have hL_fac : L = (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) := by
    dsimp only [L]
    have h1 : kloostermanSum a b = -(α + β) := by
      calc
        kloostermanSum a b = -(-kloostermanSum a b) := (neg_neg _).symm
        _ = -(α + β) := by rw [← hsum]
    rw [h1, ← hprod, map_neg, map_add, map_mul]
    ring
  have hL_inv : L * (geo α * geo β) = 1 := by
    rw [hL_fac]
    calc
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X) * (geo α * geo β)
          = ((1 - PowerSeries.C α * PowerSeries.X) * geo α) *
            ((1 - PowerSeries.C β * PowerSeries.X) * geo β) := by ring
      _ = 1 * 1 := by rw [hgeo_mul α, hgeo_mul β]
      _ = 1 := one_mul 1
  -- `derivative (L * PR)` vanishes on all coefficients `n < R'`.
  have hderiv_zero : ∀ n < R', PowerSeries.coeff n (PowerSeries.derivative (L * PR)) = 0 := by
    intro n hn
    rw [PowerSeries.coeff_derivative, carlitz_powerSeries_mul_eq_one ha hb hR'2 (n + 1) (by omega),
      ite_eq_right (Nat.succ_ne_zero n), zero_mul]
  -- Hence `X * derivative (L * PR) * (E * (geo α * geo β))` has `R`-th coeff equal to `0`.
  have hXderiv_zero : PowerSeries.coeff R
      (PowerSeries.X * PowerSeries.derivative (L * PR) * (E * (geo α * geo β))) = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hi : ij.1 ≤ R := by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega
    cases hi0 : ij.1 with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, hderiv_zero k (by omega), zero_mul]
  -- Split `X * derivative (L * PR) * (E * (geo α * geo β))` via Leibniz rule into L-term + PR-term.
  have hleib : PowerSeries.X * PowerSeries.derivative (L * PR) * (E * (geo α * geo β)) =
      PowerSeries.X * PowerSeries.derivative L * (geo α * geo β) +
      PowerSeries.X * PowerSeries.derivative PR * E := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    calc
      PowerSeries.X * (L * PowerSeries.derivative PR + PR * PowerSeries.derivative L) *
          (E * (geo α * geo β))
          = (PowerSeries.X * PowerSeries.derivative L * (geo α * geo β)) * (PR * E) +
            (PowerSeries.X * PowerSeries.derivative PR * E) * (L * (geo α * geo β)) := by ring
      _ = _ := by rw [hPR_E, hL_inv, mul_one, mul_one]
  -- Compute the `R`-th coefficient of the L-term: `-(α^R + β^R)`.
  have hL_term : PowerSeries.coeff R (PowerSeries.X * PowerSeries.derivative L * (geo α * geo β)) =
      -(α ^ R + β ^ R) := by
    have hd1 : ∀ z : ℂ, PowerSeries.derivative (1 - PowerSeries.C z * PowerSeries.X) = -PowerSeries.C z := by
      intro z
      ext n
      rw [PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
        zero_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, map_neg, PowerSeries.coeff_C]
      cases n with
      | zero => simp
      | succ n => simp
    have hdL : PowerSeries.X * PowerSeries.derivative L * (geo α * geo β) =
        -(PowerSeries.C α * PowerSeries.X * geo α + PowerSeries.C β * PowerSeries.X * geo β) := by
      rw [hL_fac, Derivation.leibniz]
      simp only [smul_eq_mul, hd1]
      calc
        PowerSeries.X * ((1 - PowerSeries.C α * PowerSeries.X) * -PowerSeries.C β +
            (1 - PowerSeries.C β * PowerSeries.X) * -PowerSeries.C α) * (geo α * geo β)
            = -(PowerSeries.C α * PowerSeries.X * geo α * ((1 - PowerSeries.C β * PowerSeries.X) * geo β) +
                PowerSeries.C β * PowerSeries.X * geo β * ((1 - PowerSeries.C α * PowerSeries.X) * geo α)) := by ring
        _ = _ := by rw [hgeo_mul α, hgeo_mul β, mul_one, mul_one]
    rw [hdL, map_neg, map_add]
    have hcoeff_z : ∀ z : ℂ, PowerSeries.coeff R (PowerSeries.C z * PowerSeries.X * geo z) = z ^ R := by
      intro z
      rw [mul_assoc, PowerSeries.coeff_C_mul, show R = (R - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul]
      simp only [geo, PowerSeries.coeff_mk, ← pow_succ', show R - 1 + 1 = R by omega]
    rw [hcoeff_z α, hcoeff_z β]
  -- Compute the `R`-th coefficient of the PR-term via product logarithmic derivative.
  have hprod_logderiv : ∀ (T : Finset (ZMod p)[X]), T ⊆ S →
      PowerSeries.X * PowerSeries.derivative
          (∏ π ∈ T, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)) *
          (∏ π ∈ T, geom π) =
        -∑ π ∈ T, PowerSeries.C ((π.natDegree : ℂ) * kloostPsi a b π) *
          PowerSeries.X ^ π.natDegree * geom π := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert q T hqT ih =>
      intro hsub
      have hqS : q ∈ S := hsub (Finset.mem_insert_self q T)
      have hTS : T ⊆ S := (Finset.subset_insert q T).trans hsub
      have hq_d1 : 1 ≤ q.natDegree := (mem_irredNzLe.mp hqS).2.2.1
      have hT_inv : (∏ π ∈ T, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)) *
          (∏ π ∈ T, geom π) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun π hπ => hgeom_mul π (hTS hπ)
      have hdq : PowerSeries.X * PowerSeries.derivative
          (1 - PowerSeries.C (kloostPsi a b q) * PowerSeries.X ^ q.natDegree) =
          -(PowerSeries.C ((q.natDegree : ℂ) * kloostPsi a b q) * PowerSeries.X ^ q.natDegree) := by
        ext n
        cases n with
        | zero =>
          simp only [PowerSeries.coeff_zero_X_mul, map_neg, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X_pow, ite_eq_right (by omega : 0 ≠ q.natDegree), mul_zero, neg_zero]
        | succ n =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
            ite_eq_right (Nat.succ_ne_zero n), zero_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
            map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          by_cases hnq : n + 1 = q.natDegree
          · rw [ite_eq_left hnq, mul_one, mul_one, ← hnq]
            push_cast; ring
          · rw [ite_eq_right hnq]; simp
      rw [Finset.prod_insert hqT, Finset.prod_insert hqT, Finset.sum_insert hqT, Derivation.leibniz]
      simp only [smul_eq_mul]
      calc
        PowerSeries.X *
            ((1 - PowerSeries.C (kloostPsi a b q) * PowerSeries.X ^ q.natDegree) *
              PowerSeries.derivative (∏ π ∈ T, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)) +
            (∏ π ∈ T, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)) *
              PowerSeries.derivative (1 - PowerSeries.C (kloostPsi a b q) * PowerSeries.X ^ q.natDegree)) *
            (geom q * ∏ π ∈ T, geom π)
            = ((1 - PowerSeries.C (kloostPsi a b q) * PowerSeries.X ^ q.natDegree) * geom q) *
                (PowerSeries.X * PowerSeries.derivative
                  (∏ π ∈ T, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)) *
                  ∏ π ∈ T, geom π) +
              ((∏ π ∈ T, (1 - PowerSeries.C (kloostPsi a b π) * PowerSeries.X ^ π.natDegree)) *
                ∏ π ∈ T, geom π) *
                (PowerSeries.X * PowerSeries.derivative
                  (1 - PowerSeries.C (kloostPsi a b q) * PowerSeries.X ^ q.natDegree) * geom q) := by ring
        _ = 1 * (-∑ π ∈ T, PowerSeries.C ((π.natDegree : ℂ) * kloostPsi a b π) *
                PowerSeries.X ^ π.natDegree * geom π) +
            1 * (-(PowerSeries.C ((q.natDegree : ℂ) * kloostPsi a b q) * PowerSeries.X ^ q.natDegree) * geom q) := by
            rw [hgeom_mul q hqS, hT_inv, ih hTS, hdq]
        _ = _ := by ring
  have hPR_term : PowerSeries.coeff R (PowerSeries.X * PowerSeries.derivative PR * E) =
      -∑ π ∈ (irredNzLe p R).filter (fun π => π.natDegree ∣ R),
        (π.natDegree : ℂ) * (kloostPsi a b π) ^ (R / π.natDegree) := by
    dsimp only [PR, E]
    rw [hprod_logderiv S Subset.rfl, map_neg, map_sum]
    congr 1
    have hcoeff_π : ∀ π ∈ S,
        PowerSeries.coeff R (PowerSeries.C ((π.natDegree : ℂ) * kloostPsi a b π) *
          PowerSeries.X ^ π.natDegree * geom π) =
          if π.natDegree ∣ R then (π.natDegree : ℂ) * (kloostPsi a b π) ^ (R / π.natDegree) else 0 := by
      intro π hπ
      have hd1 : 1 ≤ π.natDegree := (mem_irredNzLe.mp hπ).2.2.1
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases hle : π.natDegree ≤ R
      · rw [ite_eq_left hle]
        simp only [geom, PowerSeries.coeff_mk]
        by_cases hdvd : π.natDegree ∣ R
        · have hdvd' : π.natDegree ∣ R - π.natDegree := Nat.dvd_sub hdvd dvd_rfl
          rw [ite_eq_left hdvd, ite_eq_left hdvd']
          have hq : R / π.natDegree = (R - π.natDegree) / π.natDegree + 1 := by
            rcases hdvd with ⟨k, hk⟩
            cases k with
            | zero => omega
            | succ k =>
              have hsub : R - π.natDegree = π.natDegree * k := by
                rw [hk, mul_add, mul_one, Nat.add_sub_cancel]
              rw [hsub, hk, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
          rw [hq, pow_succ']
          ring
        · have hndvd' : ¬ π.natDegree ∣ R - π.natDegree := fun h =>
            hdvd (by rw [← Nat.sub_add_cancel hle]; exact dvd_add h dvd_rfl)
          rw [ite_eq_right hdvd, ite_eq_right hndvd', mul_zero]
      · rw [ite_eq_right hle, mul_zero]
        have hndvd : ¬ π.natDegree ∣ R := fun h => hle (Nat.le_of_dvd (by omega) h)
        rw [ite_eq_right hndvd]
    rw [Finset.sum_congr rfl hcoeff_π, ← Finset.sum_filter]
    congr 1
    ext π
    simp only [Finset.mem_filter, S, mem_irredNzLe]
    constructor
    · rintro ⟨⟨hmon, hirr, hd1, _, h0⟩, hdvd⟩
      exact ⟨⟨hmon, hirr, hd1, Nat.le_of_dvd (by omega) hdvd, h0⟩, hdvd⟩
    · rintro ⟨⟨hmon, hirr, hd1, hdR, h0⟩, hdvd⟩
      exact ⟨⟨hmon, hirr, hd1, hdR.trans hRR', h0⟩, hdvd⟩
  rw [hleib, map_add, hL_term, hPR_term] at hXderiv_zero
  linear_combination -hXderiv_zero

/-- Splitting of `X^(p^r) - X` over a finite field `K` of cardinality `p^r`. -/
private lemma X_pow_card_sub_X_eq_prod {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] (hr : 1 ≤ r) (hcard : Fintype.card K = p ^ r) :
    (X ^ (p ^ r) - X : K[X]) = ∏ y : K, (X - C y) := by
  have hp : p.Prime := Fact.out
  have hpr : 2 ≤ p ^ r := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
  have hmon_L : (X ^ (p ^ r) - X : K[X]).Monic := by
    rw [sub_eq_add_neg]
    exact (Polynomial.monic_X_pow (p ^ r)).add_of_left
      (Polynomial.degree_lt_degree
        (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega))
  have hmon_R : (∏ y : K, (X - C y : K[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)
  have hdeg_L : (X ^ (p ^ r) - X : K[X]).natDegree = p ^ r := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega),
      Polynomial.natDegree_X_pow]
  have hdeg_R : (∏ y : K, (X - C y : K[X])).natDegree = p ^ r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)]
    simp [hcard]
  have hdvd : (∏ y : K, (X - C y : K[X])) ∣ (X ^ (p ^ r) - X : K[X]) := by
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
    · intro y _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, ← hcard, FiniteField.pow_card, sub_self]
  rcases hdvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hmon_L.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hQ
    rw [hdeg_L, Polynomial.natDegree_mul hmon_R.ne_zero hQ_ne, hdeg_R] at this
    omega
  have hQ_mon : Q.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ
    rw [hmon_L.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_R.leadingCoeff, one_mul] at this
    exact this.symm
  rw [Polynomial.eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, mul_one] at hQ
  exact hQ

/-- Express `kloostermanSumField` over a field of cardinality `p^r` as the irreducible sum. -/
theorem kloostermanSumField_eq_irred_sum {K : Type*} [Field K] [Fintype K] {p r : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hr : 1 ≤ r) (hcard : Fintype.card K = p ^ r) (a b : ZMod p) :
    kloostermanSumField hcard a b =
      ∑ π ∈ (irredNzLe p r).filter (fun π => π.natDegree ∣ r),
        (π.natDegree : ℂ) * (kloostPsi a b π) ^ (r / π.natDegree) := by
  classical
  have hp : p.Prime := Fact.out
  let aK : K := algebraMap (ZMod p) K a
  let bK : K := algebraMap (ZMod p) K b
  let ι := algebraMap (ZMod p) K
  have hι_inj : Function.Injective ι := RingHom.injective ι
  -- Every `x ∈ K` is integral over `ZMod p`, and `minpoly (ZMod p) x` splits over `K` into its Frobenius orbit.
  have hx_int : ∀ x : K, IsIntegral (ZMod p) x := fun x => Algebra.IsIntegral.isIntegral x
  have hmin_dvd : ∀ x : K, minpoly (ZMod p) x ∣ (X ^ (p ^ r) - X : (ZMod p)[X]) := by
    intro x
    apply minpoly.dvd
    simp only [map_sub, map_pow, aeval_X, ← hcard, FiniteField.pow_card, sub_self]
  -- Helper: any polynomial `q ∈ (ZMod p)[X]` dividing `X^(p^r) - X` equals `∏_{y ∈ roots} (X - C y)` in `K[X]`.
  have hmap_split : ∀ {q : (ZMod p)[X]}, q.Monic → q ∣ (X ^ (p ^ r) - X : (ZMod p)[X]) →
      q.map ι = ∏ y ∈ (Finset.univ : Finset K).filter (fun y => Polynomial.aeval y q = 0),
        (X - C y : K[X]) := by
    intro q hq_mon hq_dvd
    let Rq := (Finset.univ : Finset K).filter (fun y => Polynomial.aeval y q = 0)
    have hq_map_mon : (q.map ι).Monic := hq_mon.map ι
    have hRq_dvd : (∏ y ∈ Rq, (X - C y : K[X])) ∣ q.map ι := by
      apply Finset.prod_dvd_of_coprime
      · intro y₁ _ y₂ _ hne
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      · intro y hy
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        exact (Finset.mem_filter.mp hy).2
    rcases hq_dvd with ⟨g, hg⟩
    have hmap_big : (q.map ι) * (g.map ι) = ∏ y : K, (X - C y : K[X]) := by
      rw [← Polynomial.map_mul, ← hg, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X]
      exact X_pow_card_sub_X_eq_prod hr hcard
    rcases hRq_dvd with ⟨H, hH⟩
    -- Any root of `H` would be a double root of `∏ y : K, (X - C y)` — impossible!
    have hH_unit : H.natDegree = 0 := by
      by_contra hpos
      have hH_dvd : H ∣ ∏ y ∈ (Finset.univ : Finset K) \ Rq, (X - C y : K[X]) := by
        have hsplit : (∏ y : K, (X - C y : K[X])) =
            (∏ y ∈ Rq, (X - C y : K[X])) * (∏ y ∈ (Finset.univ : Finset K) \ Rq, (X - C y : K[X])) := by
          rw [mul_comm]
          exact (Finset.prod_sdiff (Finset.subset_univ Rq)).symm
        have hmul : (∏ y ∈ Rq, (X - C y : K[X])) * (H * g.map ι) =
            (∏ y ∈ Rq, (X - C y : K[X])) * (∏ y ∈ (Finset.univ : Finset K) \ Rq, (X - C y : K[X])) := by
          rw [← mul_assoc, ← hH, hmap_big, hsplit]
        have hprod_ne : (∏ y ∈ Rq, (X - C y : K[X])) ≠ 0 :=
          (Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)).ne_zero
        exact ⟨g.map ι, (mul_left_cancel₀ hprod_ne hmul).symm⟩
      -- Since `H` has positive degree and divides a product of linear factors `X - C y` (`y ∉ Rq`),
      -- some `X - C y` (`y ∉ Rq`) divides `H`, hence `y` is a root of `q.map ι`, contradicting `y ∉ Rq`!
      have hnot_u : ¬ IsUnit H := fun hu => hpos (Polynomial.natDegree_eq_zero_of_isUnit hu)
      have hH_ne : H ≠ 0 := fun h0 => by rw [h0, mul_zero] at hH; exact hq_map_mon.ne_zero hH
      obtain ⟨r₀, hr₀_irr, hr₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_u hH_ne
      have hr₀_prime : Prime r₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr₀_irr
      have hr₀_dvd_prod : r₀ ∣ ∏ y ∈ (Finset.univ : Finset K) \ Rq, (X - C y : K[X]) :=
        hr₀_dvd.trans hH_dvd
      have hdvd_finset : ∀ (t : Finset K), r₀ ∣ ∏ y ∈ t, (X - C y : K[X]) →
          ∃ y ∈ t, r₀ ∣ (X - C y : K[X]) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          intro h1
          rw [Finset.prod_empty] at h1
          exact False.elim (hr₀_prime.not_isUnit (isUnit_of_dvd_one h1))
        | insert y t hyt iht =>
          intro h1
          rw [Finset.prod_insert hyt] at h1
          rcases hr₀_prime.dvd_or_dvd h1 with hy | ht
          · exact ⟨y, Finset.mem_insert_self y t, hy⟩
          · rcases iht ht with ⟨z, hz, hzd⟩
            exact ⟨z, Finset.mem_insert_of_mem hz, hzd⟩
      obtain ⟨y, hy_sdiff, hy_dvd⟩ := hdvd_finset _ hr₀_dvd_prod
      have hlin_irr : Irreducible (X - C y : K[X]) := Polynomial.irreducible_X_sub_C y
      have hassoc : Associated r₀ (X - C y : K[X]) := hr₀_irr.associated_of_dvd hlin_irr hy_dvd
      have hXy_dvd_H : (X - C y : K[X]) ∣ H := hassoc.symm.dvd.trans hr₀_dvd
      have hXy_dvd_q : (X - C y : K[X]) ∣ q.map ι := by
        rw [hH]; exact dvd_mul_of_dvd_right hXy_dvd_H _
      have hy_root : Polynomial.aeval y q = 0 := by
        have := Polynomial.dvd_iff_isRoot.mp hXy_dvd_q
        rwa [Polynomial.IsRoot, Polynomial.eval_map] at this
      exact (Finset.mem_sdiff.mp hy_sdiff).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_root⟩)
    have hH_mon : H.Monic := by
      have hmon_R : (∏ y ∈ Rq, (X - C y : K[X])).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C y)
      have := congrArg Polynomial.leadingCoeff hH
      rw [hq_map_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hmon_R.leadingCoeff, one_mul] at this
      exact this.symm
    rw [Polynomial.eq_one_of_monic_natDegree_zero hH_mon hH_unit, mul_one] at hH
    exact hH
  -- For any `x ∈ K \ {0}` with `π = minpoly (ZMod p) x`: `π ∈ irredNzLe p r`, `deg π ∣ r`,
  -- and the roots of `π` in `K` are `{x^(p^i) : i < deg π}`, giving `stdAddChar(Tr(a*x + b*x⁻¹)) = ψ(π)^(r/d)`.
  have hmin_spec : ∀ x ∈ (Finset.univ : Finset K).erase 0,
      let π := minpoly (ZMod p) x
      π ∈ (irredNzLe p r).filter (fun q => q.natDegree ∣ r) ∧
      ZMod.stdAddChar (zmodTrace hcard (aK * x + bK * x⁻¹)) = (kloostPsi a b π) ^ (r / π.natDegree) := by
    intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    let π := minpoly (ZMod p) x
    have hπ_mon : π.Monic := minpoly.monic (hx_int x)
    have hπ_irr : Irreducible π := minpoly.irreducible (hx_int x)
    have hπ_dvd : π ∣ (X ^ (p ^ r) - X : (ZMod p)[X]) := hmin_dvd x
    have hπ_0 : π.coeff 0 ≠ 0 := by
      intro h0
      have hXdvd : (X : (ZMod p)[X]) ∣ π := Polynomial.X_dvd_iff.mpr h0
      have hassoc : Associated (X : (ZMod p)[X]) π :=
        Polynomial.irreducible_X.associated_of_dvd hπ_irr hXdvd
      have hπ_eq_X : π = X := Polynomial.eq_of_monic_of_associated hπ_mon Polynomial.monic_X hassoc.symm
      have hzero : Polynomial.aeval x π = 0 := minpoly.aeval (ZMod p) x
      rw [hπ_eq_X, Polynomial.aeval_X] at hzero
      exact hx0 hzero
    -- Let `d₀` be the least positive integer with `x ^ (p ^ d₀) = x`.
    have hex_per : ∃ k, 0 < k ∧ x ^ (p ^ k) = x := ⟨r, by omega, by rw [← hcard]; exact FiniteField.pow_card x⟩
    let d₀ : ℕ := Nat.find hex_per
    have hd₀_pos : 0 < d₀ := (Nat.find_spec hex_per).1
    have hd₀_pow : x ^ (p ^ d₀) = x := (Nat.find_spec hex_per).2
    have hd₀_min : ∀ k, 0 < k → k < d₀ → x ^ (p ^ k) ≠ x := fun k hk1 hklt =>
      fun heq => Nat.find_min hex_per hklt ⟨hk1, heq⟩
    have hd₀_dvd_r : d₀ ∣ r := by
      -- Standard division algorithm: write `r = d₀ * q + rem`, show `x^(p^rem) = x`, hence `rem = 0`.
      have hpow_mul : ∀ q : ℕ, x ^ (p ^ (d₀ * q)) = x := by
        intro q
        induction q with
        | zero => simp
        | succ q ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hd₀_pow]
      let rem := Nat.mod r d₀
      have hrem_lt : rem < d₀ := Nat.mod_lt r hd₀_pos
      have hrem_pow : x ^ (p ^ rem) = x := by
        have hdiv : d₀ * (r / d₀) + rem = r := Nat.div_add_mod r d₀
        have hr_pow : x ^ (p ^ r) = x := by rw [← hcard]; exact FiniteField.pow_card x
        rw [← hdiv, pow_add, pow_mul, hpow_mul (r / d₀)] at hr_pow
        exact hr_pow
      have hrem0 : rem = 0 := by
        by_contra hne
        exact hd₀_min rem (by omega) hrem_lt hrem_pow
      exact Nat.dvd_of_mod_eq_zero hrem0
    -- Show `x, x^p, ..., x^(p^(d₀-1))` are distinct roots of `π`, and their product lies in `(ZMod p)[X]`.
    have horb_inj : Set.InjOn (fun i : ℕ => x ^ (p ^ i)) (Finset.range d₀) := by
      have hinj_frob : ∀ (n : ℕ) {u v : K}, u ^ (p ^ n) = v ^ (p ^ n) → u = v := by
        intro n
        induction n with
        | zero => intro u v h; simpa using h
        | succ n _ =>
          intro u v h
          have hsub : (u - v) ^ (p ^ (n + 1)) = 0 := by
            rw [sub_pow_char_pow, h, sub_self]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
      have hlt_absurd : ∀ {a b : ℕ}, a < b → b < d₀ → x ^ (p ^ a) = x ^ (p ^ b) → False := by
        intro a b hlt hb heq
        have h1 : (x ^ (p ^ (b - a))) ^ (p ^ a) = x ^ (p ^ a) := by
          rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le, heq.symm]
        exact hd₀_min (b - a) (by omega) (by omega) (hinj_frob a h1)
      intro i hi j hj heq
      have hi' : i < d₀ := Finset.mem_range.mp hi
      have hj' : j < d₀ := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with hlt | heqij | hgt
      · exact False.elim (hlt_absurd hlt hj' heq)
      · exact heqij
      · exact False.elim (hlt_absurd hgt hi' heq.symm)
    have horb_root : ∀ i : ℕ, Polynomial.aeval (x ^ (p ^ i)) π = 0 := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero, pow_one]
        exact minpoly.aeval (ZMod p) x
      | succ i ih =>
        have h1 : (Polynomial.aeval (x ^ (p ^ i)) π) ^ p = Polynomial.aeval ((x ^ (p ^ i)) ^ p) π := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, ← frobenius_def, Polynomial.hom_eval₂]
          congr 1
          ext c
          simp only [RingHom.comp_apply, frobenius_def, ← map_pow, ZMod.pow_card]
        rw [ih, zero_pow hp.ne_zero] at h1
        rw [pow_succ, pow_mul]
        exact h1.symm
    let Q : K[X] := ∏ i ∈ Finset.range d₀, (X - C (x ^ (p ^ i)))
    have hQ_frob : Q.map (frobenius K p) = Q := by
      dsimp only [Q]
      rw [Polynomial.map_prod]
      have hterm : ∀ i : ℕ, Polynomial.map (frobenius K p) (X - C (x ^ (p ^ i))) =
          X - C (x ^ (p ^ (i + 1))) := by
        intro i
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, frobenius_def, ← pow_mul, pow_succ]
      simp_rw [hterm]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hd₀_pos.ne'
      have hd₀_pow' : x ^ (p ^ (k + 1)) = x := by
        rw [← Nat.succ_eq_add_one, ← hk]
        exact hd₀_pow
      rw [hk, Nat.succ_eq_add_one, Finset.prod_range_succ, Finset.prod_range_succ',
        pow_zero, pow_one, hd₀_pow', mul_comm]
    -- Every coefficient of `Q` satisfies `c^p = c`, so `Q = Q₀.map ι` for some `Q₀ ∈ (ZMod p)[X]`.
    have hQ_desc : ∃ Q₀ : (ZMod p)[X], Q₀.map ι = Q := by
      have hcoeff_p : ∀ k : ℕ, (Q.coeff k) ^ p = Q.coeff k := by
        intro k
        have := congrArg (fun f : K[X] => f.coeff k) hQ_frob
        rwa [Polynomial.coeff_map, frobenius_def] at this
      let c₀ : ℕ → ZMod p := fun k => (exists_zmod_eq_of_pow_p_eq (hcoeff_p k)).choose
      have hc₀ : ∀ k : ℕ, ι (c₀ k) = Q.coeff k := fun k =>
        (exists_zmod_eq_of_pow_p_eq (hcoeff_p k)).choose_spec.1
      refine ⟨∑ k ∈ Finset.range (Q.natDegree + 1), C (c₀ k) * X ^ k, ?_⟩
      ext k
      rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hk : k ≤ Q.natDegree
      · rw [Finset.sum_eq_single k]
        · simp [hc₀ k]
        · intro j _ hjk; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjk)]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · have hz : ∑ j ∈ Finset.range (Q.natDegree + 1), (C (c₀ j) * X ^ j).coeff k = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have := Finset.mem_range.mp hj
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        rw [hz, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rcases hQ_desc with ⟨Q₀, hQ₀⟩
    have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
    have hQ_deg : Q.natDegree = d₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hQ_dvd_π : Q ∣ π.map ι := by
      dsimp only [Q]
      apply Finset.prod_dvd_of_coprime
      · intro i hi j hj hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun heq => hij (horb_inj hi hj heq))))
      · intro i _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map]
        exact horb_root i
    have hπ_dvd_Q₀ : π ∣ Q₀ := by
      apply minpoly.dvd
      have hQx : Q.eval x = 0 := by
        dsimp only [Q]
        rw [Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hd₀_pos)
        simp
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ₀]
      exact hQx
    have hπ_eq_Q : π.map ι = Q := by
      have hdvd1 : Q ∣ π.map ι := hQ_dvd_π
      have hdvd2 : π.map ι ∣ Q := by rw [← hQ₀]; exact Polynomial.map_dvd ι hπ_dvd_Q₀
      exact Polynomial.eq_of_monic_of_associated (hπ_mon.map ι) hQ_mon (associated_of_dvd_dvd hdvd2 hdvd1)
    have hπ_deg : π.natDegree = d₀ := by
      have h1 := congrArg Polynomial.natDegree hπ_eq_Q
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hQ_deg] at h1
      exact h1
    have hπ_mem : π ∈ (irredNzLe p r).filter (fun q => q.natDegree ∣ r) := by
      refine Finset.mem_filter.mpr ⟨mem_irredNzLe.mpr ⟨hπ_mon, hπ_irr, by omega,
        Nat.le_of_dvd (by omega) (hπ_deg ▸ hd₀_dvd_r), hπ_0⟩, hπ_deg ▸ hd₀_dvd_r⟩
    -- Compute `polyRootSum π` and `polyInvRootSum π` directly from `π.map ι = ∏_{i < d₀} (X - C (x^(p^i)))`!
    have hprod_coeffs : ∀ {n : ℕ} (f : ℕ → K), 1 ≤ n → (∀ i < n, f i ≠ 0) →
        (∏ i ∈ Finset.range n, (X - C (f i) : K[X])).coeff (n - 1) = -(∑ i ∈ Finset.range n, f i) ∧
        (∏ i ∈ Finset.range n, (X - C (f i) : K[X])).coeff 0 = (-1 : K) ^ n * ∏ i ∈ Finset.range n, f i ∧
        (∏ i ∈ Finset.range n, (X - C (f i) : K[X])).coeff 1 =
          -((-1 : K) ^ n * (∏ i ∈ Finset.range n, f i) * ∑ i ∈ Finset.range n, (f i)⁻¹) := by
      intro n
      induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro f _ hfnz
        cases n with
        | zero =>
          simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, Finset.sum_singleton,
            Nat.sub_self]
          have hf0 : f 0 ≠ 0 := hfnz 0 (by omega)
          refine ⟨by simp, by simp, ?_⟩
          simp [mul_inv_cancel₀ hf0]
        | succ k =>
          obtain ⟨ih1, ih0, ih1'⟩ := ih f (by omega) (fun i hi => hfnz i (by omega))
          let P : K[X] := ∏ i ∈ Finset.range (k + 1), (X - C (f i))
          have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
          have hP_deg : P.natDegree = k + 1 := by
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
            simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          have hP_c_k : P.coeff k = -(∑ i ∈ Finset.range (k + 1), f i) := ih1
          have hP_c_0 : P.coeff 0 = (-1 : K) ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), f i := ih0
          have hP_c_1 : P.coeff 1 =
              -((-1 : K) ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), f i) *
                ∑ i ∈ Finset.range (k + 1), (f i)⁻¹) := ih1'
          have hstep : ∏ i ∈ Finset.range (k + 2), (X - C (f i)) = P * (X - C (f (k + 1))) :=
            Finset.prod_range_succ _ (k + 1)
          rw [hstep]
          have hmul_c : ∀ j : ℕ, (P * (X - C (f (k + 1)))).coeff (j + 1) =
              P.coeff j - f (k + 1) * P.coeff (j + 1) := by
            intro j
            rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_comm]
          have hmul_0 : (P * (X - C (f (k + 1)))).coeff 0 = -(f (k + 1)) * P.coeff 0 := by
            rw [Polynomial.mul_coeff_zero]; simp; ring
          refine ⟨?_, ?_, ?_⟩
          · rw [show k + 2 - 1 = k + 1 by omega, hmul_c k, hP_c_k, ← hP_deg, hP_mon.coeff_natDegree,
              hP_deg, Finset.sum_range_succ f (k + 1)]
            ring
          · rw [hmul_0, hP_c_0, show k + 1 + 1 = (k + 1) + 1 from rfl,
              Finset.prod_range_succ f (k + 1), pow_succ (-1 : K) (k + 1)]
            ring
          · rw [hmul_c 0, hP_c_0, hP_c_1,
              Finset.prod_range_succ f (k + 1),
              Finset.sum_range_succ (fun i => (f i)⁻¹) (k + 1),
              pow_succ (-1 : K) (k + 1)]
            have hfk : f (k + 1) ≠ 0 := hfnz (k + 1) (by omega)
            field_simp [hfk]
            ring
    obtain ⟨hc_top, hc_0, hc_1⟩ := hprod_coeffs (fun i => x ^ (p ^ i)) hd₀_pos
      (fun i _ => pow_ne_zero _ hx0)
    have hs1 : ι (polyRootSum π) = frobTrace p d₀ x := by
      unfold polyRootSum
      rw [ite_eq_right (by omega : π.natDegree ≠ 0), map_neg,
        ← Polynomial.coeff_map (f := ι) (p := π), hπ_eq_Q, hπ_deg, hc_top, neg_neg]
      rfl
    have hsneg1 : ι (polyInvRootSum π) = frobTrace p d₀ x⁻¹ := by
      unfold polyInvRootSum
      rw [ite_eq_right (by omega : π.natDegree ≠ 0), map_neg, map_mul, map_inv₀,
        ← Polynomial.coeff_map (f := ι) (p := π) 1,
        ← Polynomial.coeff_map (f := ι) (p := π) 0, hπ_eq_Q, hc_0, hc_1]
      have hprod_ne : (-1 : K) ^ d₀ * ∏ i ∈ Finset.range d₀, x ^ (p ^ i) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hx0)
      rw [neg_mul, neg_neg, mul_assoc, mul_comm (∑ i ∈ Finset.range d₀, (x ^ (p ^ i))⁻¹), ← mul_assoc,
        mul_inv_cancel₀ hprod_ne, one_mul]
      unfold frobTrace
      refine Finset.sum_congr rfl fun i _ => (inv_pow x (p ^ i)).symm
    -- Repeat `frobTrace p d₀` `r / d₀` times to get `frobTrace p r`!
    have hrep : ∀ y : K, y ^ (p ^ d₀) = y →
        frobTrace p r y = ((r / d₀ : ℕ) : K) * frobTrace p d₀ y := by
      intro y hy
      have hr_eq : r = (r / d₀) * d₀ := (Nat.div_mul_cancel hd₀_dvd_r).symm
      have hgen : ∀ k : ℕ, frobTrace p (k * d₀) y = (k : K) * frobTrace p d₀ y := by
        intro k
        induction k with
        | zero => simp [frobTrace]
        | succ k ih =>
          rw [add_mul, one_mul]
          unfold frobTrace at ih ⊢
          rw [Finset.sum_range_add, ih]
          have hshift : ∑ i ∈ Finset.range d₀, y ^ (p ^ (k * d₀ + i)) = ∑ i ∈ Finset.range d₀, y ^ (p ^ i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hyk : y ^ (p ^ (k * d₀)) = y := by
              clear ih
              induction k with
              | zero => simp
              | succ k ihk => rw [add_mul, one_mul, pow_add, pow_mul, ihk, hy]
            rw [pow_add, pow_mul, hyk]
          rw [hshift]
          push_cast
          ring
      conv_lhs => rw [hr_eq]
      exact hgen (r / d₀)
    have htr_val : zmodTrace hcard (aK * x + bK * x⁻¹) =
        ((r / π.natDegree : ℕ) : ZMod p) * (a * polyRootSum π + b * polyInvRootSum π) := by
      rw [zmodTrace_eq_iff, frobTrace_add, frobTrace_zmod_mul, frobTrace_zmod_mul,
        hrep x hd₀_pow, hrep x⁻¹ (by rw [inv_pow, hd₀_pow]), ← hs1, ← hsneg1, hπ_deg]
      simp only [map_mul, map_add, map_natCast]
      ring
    refine ⟨hπ_mem, ?_⟩
    rw [htr_val, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rfl
  -- Partition `K \ {0}` by `minpoly (ZMod p)`!
  let S_div := (irredNzLe p r).filter (fun π => π.natDegree ∣ r)
  have hmaps : ∀ x ∈ (Finset.univ : Finset K).erase 0, minpoly (ZMod p) x ∈ S_div :=
    fun x hx => (hmin_spec x hx).1
  unfold kloostermanSumField
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hconst : ∀ x ∈ ((Finset.univ : Finset K).erase 0).filter (fun x => minpoly (ZMod p) x = π),
      ZMod.stdAddChar (zmodTrace hcard (aK * x + bK * x⁻¹)) = (kloostPsi a b π) ^ (r / π.natDegree) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hx0, rfl⟩
    exact (hmin_spec x hx0).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Show the fiber `{x ∈ K \ {0} : minpoly (ZMod p) x = π}` has exact cardinality `π.natDegree`.
  have hπ_prop := mem_irredNzLe.mp (Finset.mem_filter.mp hπ).1
  have hπ_dvd_r : π.natDegree ∣ r := (Finset.mem_filter.mp hπ).2
  have hπ_mon : π.Monic := hπ_prop.1
  have hπ_irr : Irreducible π := hπ_prop.2.1
  have hπ_0 : π.coeff 0 ≠ 0 := hπ_prop.2.2.2.2
  -- Show `π ∣ X^(p^r) - X` using `AdjoinRoot π` (a finite field of order `p ^ π.natDegree`).
  have hπ_dvd_big : π ∣ (X ^ (p ^ r) - X : (ZMod p)[X]) := by
    let _ : Fact (Irreducible π) := ⟨hπ_irr⟩
    let L := AdjoinRoot π
    let pb := AdjoinRoot.powerBasis hπ_mon.ne_zero
    have hfin_L : Module.finrank (ZMod p) L = π.natDegree := by
      rw [PowerBasis.finrank pb]
      exact AdjoinRoot.powerBasis_dim hπ_mon.ne_zero
    have _ : Module.Finite (ZMod p) L := pb.finite
    have _ : Finite L := Module.finite_of_finite (ZMod p)
    let _ : Fintype L := Fintype.ofFinite L
    have hcard_L : Fintype.card L = p ^ π.natDegree := by
      have h1 := Module.card_eq_pow_finrank (K := ZMod p) (V := L)
      rw [ZMod.card, hfin_L] at h1
      exact h1
    have hrt_d : (AdjoinRoot.root π) ^ (p ^ π.natDegree) = AdjoinRoot.root π := by
      rw [← hcard_L]
      exact FiniteField.pow_card (AdjoinRoot.root π)
    have hrt_r : (AdjoinRoot.root π) ^ (p ^ r) = AdjoinRoot.root π := by
      rcases hπ_dvd_r with ⟨q, hq⟩
      rw [hq]
      clear hq
      induction q with
      | zero => simp
      | succ q ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hrt_d]
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simp only [map_sub, map_pow, aeval_X, hrt_r, sub_self]
  have hfib_eq : ((Finset.univ : Finset K).erase 0).filter (fun x => minpoly (ZMod p) x = π) =
      (Finset.univ : Finset K).filter (fun y => Polynomial.aeval y π = 0) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨_, rfl⟩; exact minpoly.aeval (ZMod p) y
    · intro hroot
      have hy0 : y ≠ 0 := by
        intro h0; subst h0
        have : π.coeff 0 = 0 := by
          have := hroot
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at this
          exact hι_inj (by simpa using this)
        exact hπ_0 this
      refine ⟨hy0, ?_⟩
      exact (minpoly.eq_of_irreducible_of_monic hπ_irr hroot hπ_mon).symm
  have hsplit := hmap_split hπ_mon hπ_dvd_big
  have hcard_eq : ((Finset.univ : Finset K).filter (fun y => Polynomial.aeval y π = 0)).card =
      π.natDegree := by
    have hd := congrArg Polynomial.natDegree hsplit
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)] at hd
    simpa [Polynomial.natDegree_X_sub_C] using hd.symm
  rw [hfib_eq, hcard_eq]

/-! ## Section 4: Unconditional Prime-Modulus Kloosterman Weil Bound -/

/-- The complete Kloosterman sum modulo a prime is real (`(kloostermanSum a b).im = 0`). -/
private lemma kloostermanSum_im_eq_zero {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (kloostermanSum a b).im = 0 := by
  have hstar : star (kloostermanSum a b) = kloostermanSum a b := by
    unfold kloostermanSum
    rw [star_sum]
    refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u _ v _ h; exact neg_inj.mp h
    · intro u _; exact ⟨-u, Finset.mem_univ _, neg_neg u⟩
    · intro u _
      rw [star_stdAddChar]
      congr 1
      have h1 : ((-u : (ZMod p)ˣ) : ZMod p) = -(u : ZMod p) := Units.val_neg u
      have h2 : ((((-u : (ZMod p)ˣ)⁻¹) : (ZMod p)ˣ) : ZMod p) = -((u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        rw [inv_neg, Units.val_neg]
      rw [h1, h2]
      ring
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- **Unconditional Prime-Modulus Kloosterman Weil Bound**:
    Generalizes `DIWeilBranch.norm_kloostermanSum_le_two_mul_sqrt_of_prime_le_seven` from `p <= 7`
    to EVERY prime `p` and all nonzero `a, b : ZMod p`:
    `‖kloostermanSum a b‖ <= 2 * Real.sqrt p`. -/
theorem kloostermanSum_weil_bound_prime {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖kloostermanSum a b‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let S : ℝ := (kloostermanSum a b).re
  have hS_eq : kloostermanSum a b = (S : ℂ) := by
    apply Complex.ext
    · rfl
    · simp [kloostermanSum_im_eq_zero]
  have hnorm_S : ‖kloostermanSum a b‖ = |S| := by
    rw [hS_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_S]
  by_contra hgt
  push Not at hgt
  -- Since `|S| > 2 * sqrt(p)`, the quadratic `T^2 + S*T + p = 0` has two distinct real roots `α, β`
  -- with `max |α| |β| > sqrt(p)`.
  have hdisc_pos : 0 < S ^ 2 - 4 * (p : ℝ) := by
    have hsq : (2 * Real.sqrt (p : ℝ)) ^ 2 < |S| ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    rw [mul_pow, Real.sq_sqrt hp_pos.le, sq_abs] at hsq
    linarith
  let Δ : ℝ := Real.sqrt (S ^ 2 - 4 * (p : ℝ))
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc_pos
  let α : ℝ := (-S + Δ) / 2
  let β : ℝ := (-S - Δ) / 2
  have hsum : (α : ℂ) + (β : ℂ) = -kloostermanSum a b := by
    rw [hS_eq, ← Complex.ofReal_add, ← Complex.ofReal_neg]
    congr 1
    dsimp [α, β]; ring
  have hprod : (α : ℂ) * (β : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul]
    norm_cast
    dsimp [α, β]
    have hΔ2 : Δ ^ 2 = S ^ 2 - 4 * (p : ℝ) := Real.sq_sqrt hdisc_pos.le
    nlinarith [hΔ2]
  -- Pick `ρ = max |α| |β| > sqrt(p)`, so `ρ^2 / p > 1`.
  let ρ : ℝ := max |α| |β|
  have hρ_gt : Real.sqrt (p : ℝ) < ρ := by
    have hge : (|S| + Δ) / 2 ≤ ρ := by
      by_cases hS0 : 0 ≤ S
      · have h1 : |β| = (|S| + Δ) / 2 := by
          rw [abs_of_nonneg hS0, abs_of_neg (by dsimp [β]; linarith)]
          dsimp [β]; ring
        exact h1 ▸ le_max_right |α| |β|
      · have h1 : |α| = (|S| + Δ) / 2 := by
          rw [abs_of_neg (lt_of_not_ge hS0), abs_of_pos (by dsimp [α]; linarith)]
        exact h1 ▸ le_max_left |α| |β|
    linarith
  have hratio_gt1 : 1 < ρ ^ 2 / (p : ℝ) := by
    rw [one_lt_div hp_pos]
    have hsq := pow_lt_pow_left₀ hρ_gt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt hp_pos.le] at hsq
  -- Choose `m >= 3` large enough so `(ρ^2 / p)^m > 5 * p^2`.
  let ε : ℝ := ρ ^ 2 / (p : ℝ) - 1
  have hε_pos : 0 < ε := sub_pos.mpr hratio_gt1
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (5 * (p : ℝ) ^ 2 / ε)
  let m : ℕ := max m₀ 3
  have hm3 : 3 ≤ m := le_max_right m₀ 3
  have hm_big : 5 * (p : ℝ) ^ 2 < (ρ ^ 2 / (p : ℝ)) ^ m := by
    have hbern : 1 + (m : ℝ) * ε ≤ (1 + ε) ^ m := one_add_mul_le_pow (by linarith) m
    have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₀ 3
    have hlt1 : 5 * (p : ℝ) ^ 2 < (m : ℝ) * ε := by
      have h1 := (div_lt_iff₀ hε_pos).mp hm₀
      nlinarith
    have h1ε : 1 + ε = ρ ^ 2 / (p : ℝ) := by dsimp [ε]; ring
    linarith [h1ε ▸ hbern]
  -- Instantiate `K = GaloisField p (2 * m)`!
  let K := GaloisField p (2 * m)
  have h2m_ne : 2 * m ≠ 0 := by omega
  have hcard_nat : Nat.card K = p ^ (2 * m) := GaloisField.card p (2 * m) h2m_ne
  have hfin_K : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard_nat]; exact pow_ne_zero _ hp.ne_zero)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]; exact hcard_nat
  -- Compare Stepanov upper bound and Carlitz exact formula on `K`!
  have hupper := norm_kloostermanSumField_even_le hm3 hcard ha hb
  have hexact : kloostermanSumField hcard a b = -((α : ℂ) ^ (2 * m) + (β : ℂ) ^ (2 * m)) := by
    rw [kloostermanSumField_eq_irred_sum (by omega : 1 ≤ 2 * m) hcard a b]
    exact carlitz_irred_sum_eq_neg_pow_add ha hb (by omega : 1 ≤ 2 * m) hsum hprod
  have hlower : ρ ^ (2 * m) ≤ ‖kloostermanSumField hcard a b‖ := by
    rw [hexact, norm_neg, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs]
    have hα_nn : 0 ≤ α ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg α) m
    have hβ_nn : 0 ≤ β ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg β) m
    rw [abs_of_nonneg (add_nonneg hα_nn hβ_nn)]
    have hα_eq : α ^ (2 * m) = |α| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
    have hβ_eq : β ^ (2 * m) = |β| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
    rcases le_total |α| |β| with hle | hle
    · have hρ : ρ = |β| := max_eq_right hle
      rw [hρ, ← hβ_eq]; linarith
    · have hρ : ρ = |α| := max_eq_left hle
      rw [hρ, ← hα_eq]; linarith
  have hcomb : ρ ^ (2 * m) ≤ 5 * (p : ℝ) ^ 2 * (p : ℝ) ^ m := hlower.trans hupper
  have hdiv : (ρ ^ 2 / (p : ℝ)) ^ m ≤ 5 * (p : ℝ) ^ 2 := by
    rw [div_pow, ← pow_mul, div_le_iff₀ (pow_pos hp_pos m)]
    exact hcomb
  linarith

end KloostermanWeilPrime
end GoldbachCircleToolkit

