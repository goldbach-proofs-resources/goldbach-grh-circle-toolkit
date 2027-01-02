/-
Copyright (c) 2026 Goldbach Circle Toolkit Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Erdos Problem 1102 (squarefree translates and admissible sets):
exact growth threshold `exp(Theta(sqrt j))` for Property Q, plus sharp
upper and lower bounds for the maximum size `A(x)` of an admissible subset
of `[1, x]`.

Standalone pure-Mathlib + Tier-1 toolkit module (zero PNT, zero GRH, zero
external axioms, zero `sorry`):
- Section 1: Core definitions (`IsAdmissible`, `HasPropertyQ`, `countIn`,
  `admissibleMaxCard`, `squarefreeCountIcc`), `isAdmissible_of_hasPropertyQ`,
  CRT residue counting on intervals, and elementary Chebyshev/Mertens/squarefree
  estimates built from `BrunPureSieveKit`, `ChebyshevThetaKit`,
  `MertensElementaryKit`, and `SquarefreeMobiusSieveKit`.
- Section 2: Theorem Q* (sufficiency): `|A ∩ [1, x]| <= c (log x)^2` for
  arbitrarily large `x` implies Property Q (hence `a_j >= exp(C sqrt j)` i.o.
  suffices), proved via `BrunPureSieve.brun_pure_sieve_half_pow`.
- Section 3: Theorem Q† (sharpness) and Corollary: there exists an admissible
  squarefree set `A` failing Property Q with `|A ∩ [1, x]| <= C (log x)^2`
  for all `x >= 3` (hence `a_j >= exp(c sqrt j)` for all large `j`), pinning
  the exact Property-Q threshold among admissible sequences at `exp(Theta(sqrt j))`.
- Section 4: Theorem A+ (`A(x) - 6x/pi^2 <= C x^(2/3) / (log x)^(4/3)`,
  yielding Proposition A `O(x^(2/3))`) via an elementary Rosser-parity upper
  majorant, plus Proposition A' (`A(x) >= SF(x) + c sqrt(x) / sqrt(log x log log x)`
  unconditionally, with transfer to `A(x) - 6x/pi^2` under a Walfisz-type
  squarefree error hypothesis).
-/
import Mathlib
import GoldbachCircleToolkit.BrunPureSieveKit
import GoldbachCircleToolkit.ChebyshevThetaKit
import GoldbachCircleToolkit.MertensElementaryKit
import GoldbachCircleToolkit.SquarefreeMobiusSieveKit

open Finset Filter
open scoped BigOperators Classical

namespace GoldbachCircleToolkit
namespace Erdos1102SquarefreeTranslates

noncomputable section

/-! ## Section 1: Core Definitions, CRT Interval Counts, and Elementary Prime Sums -/

/-- A subset `A ⊆ ℕ` is admissible (for squarefree translates) if for every prime `p`,
    some residue class modulo `p^2` contains no element of `A`. -/
def IsAdmissible (A : Set ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod (p ^ 2), ∀ a ∈ A, (a : ZMod (p ^ 2)) ≠ r

/-- A subset `A ⊆ ℕ` has Property Q if infinitely many `n : ℕ` satisfy
    `Squarefree (n + a)` for all `a ∈ A` with `a < n`. -/
def HasPropertyQ (A : Set ℕ) : Prop :=
  Set.Infinite {n : ℕ | ∀ a ∈ A, a < n → Squarefree (n + a)}

/-- Counting function `|A ∩ [1, x]|`. -/
def countIn (A : Set ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun a => a ∈ A)).card

/-- Squarefree counting function `SF(x) = |{n ∈ [1, x] : Squarefree n}|`. -/
def squarefreeCountIcc (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter Squarefree).card

/-- Extremal admissible count `A(x) = max { |A ∩ [1, x]| : IsAdmissible A }`. -/
def admissibleMaxCard (x : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : Set ℕ, IsAdmissible A ∧ countIn A x = k}

theorem countIn_le_self (A : Set ℕ) (x : ℕ) : countIn A x ≤ x := by
  have h := Finset.card_filter_le (Finset.Icc 1 x) (fun a => a ∈ A)
  simpa [countIn, Nat.card_Icc] using h

theorem countIn_le_admissibleMaxCard {A : Set ℕ} (hA : IsAdmissible A) (x : ℕ) :
    countIn A x ≤ admissibleMaxCard x := by
  apply le_csSup
  · refine ⟨x, ?_⟩
    rintro k ⟨B, _, rfl⟩
    exact countIn_le_self B x
  · exact ⟨A, hA, rfl⟩

theorem exists_admissible_eq_admissibleMaxCard (x : ℕ) :
    ∃ A : Set ℕ, IsAdmissible A ∧ countIn A x = admissibleMaxCard x := by
  have hne : ({k : ℕ | ∃ A : Set ℕ, IsAdmissible A ∧ countIn A x = k}).Nonempty :=
    ⟨0, ∅, fun p _ => ⟨0, fun _ h => False.elim h⟩, by simp [countIn]⟩
  have hbdd : BddAbove {k : ℕ | ∃ A : Set ℕ, IsAdmissible A ∧ countIn A x = k} :=
    ⟨x, by rintro k ⟨B, _, rfl⟩; exact countIn_le_self B x⟩
  exact Nat.sSup_mem hne hbdd

/-- Every set of squarefree numbers is admissible (it avoids `0 mod p^2` for every prime `p`). -/
theorem isAdmissible_of_subset_squarefree {A : Set ℕ} (hA : ∀ a ∈ A, Squarefree a) :
    IsAdmissible A := by
  intro p hp
  refine ⟨0, fun a ha hzero => ?_⟩
  have hdvd : p ^ 2 ∣ a := (ZMod.natCast_eq_zero_iff a (p ^ 2)).mp hzero
  exact Nat.squarefree_iff_prime_squarefree.mp (hA a ha) p hp (by simpa [sq] using hdvd)

/-- Every set with Property Q is admissible. -/
theorem isAdmissible_of_hasPropertyQ {A : Set ℕ} (hQ : HasPropertyQ A) : IsAdmissible A := by
  intro p hp
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let S := {n : ℕ | ∀ a ∈ A, a < n → Squarefree (n + a)}
  have : Infinite S := Set.infinite_coe_iff.mpr hQ
  obtain ⟨r, hr_inf⟩ := Finite.exists_infinite_fiber (f := fun n : S => ((n : ℕ) : ZMod (p ^ 2)))
  refine ⟨-r, fun a ha ha_eq => ?_⟩
  have hfin : ({n : S | (n : ℕ) ≤ a}).Finite :=
    Set.Finite.preimage (Set.injOn_of_injective Subtype.val_injective) (Set.finite_le_nat a)
  obtain ⟨⟨n, hnS⟩, hn_eq, hnotle⟩ := ((Set.infinite_coe_iff.mp hr_inf).sdiff hfin).nonempty
  have hlt : a < n := Nat.lt_of_not_ge hnotle
  have hsf : Squarefree (n + a) := hnS a ha hlt
  have hn_mod : (n : ZMod (p ^ 2)) = r := hn_eq
  have hzero : ((n + a : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_add, hn_mod, ha_eq, add_neg_cancel]
  have hdvd : p ^ 2 ∣ n + a := (ZMod.natCast_eq_zero_iff (n + a) (p ^ 2)).mp hzero
  exact Nat.squarefree_iff_prime_squarefree.mp hsf p hp (by simpa [sq] using hdvd)

/-! ### CRT and Exact Residue-Class Interval Counting -/

/-- Exact count of integers in `[n₁, m]` lying in a fixed class `r : ZMod M` differs
    from `(m + 1 - n₁) / M` by at most `1`. -/
theorem card_Icc_filter_zmod_sub_le_one (M : ℕ) [NeZero M] (r : ZMod M) (n₁ m : ℕ)
    (h : n₁ ≤ m + 1) :
    |(((Finset.Icc n₁ m).filter (fun n : ℕ => (n : ZMod M) = r)).card : ℝ) -
        ((m : ℝ) + 1 - (n₁ : ℝ)) / (M : ℝ)| ≤ 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hset : (Finset.Icc n₁ m).filter (fun n : ℕ => (n : ZMod M) = r) =
      (Finset.Icc n₁ m).filter (fun n => Nat.ModEq M n r.val) := by
    ext n
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  rw [hset]
  exact BrunPureSieve.card_Icc_filter_mod_sub_le_one M r.val n₁ m hM h

/-- Exact CRT bijection for pairwise coprime moduli over a `Finset`:
    a system of residue classes `(r i : ZMod (s i))` (`i ∈ t`) corresponds to a unique
    residue class modulo `∏ i ∈ t, s i`. -/
theorem exists_zmod_crt_finset {ι : Type*} (t : Finset ι) (s : ι → ℕ)
    (hs_pos : ∀ i ∈ t, 0 < s i)
    (hcop : (t : Set ι).Pairwise (Function.onFun Nat.Coprime s))
    (r : ∀ i, ZMod (s i)) :
    ∃ R : ZMod (∏ i ∈ t, s i), ∀ n : ℕ,
      (∀ i ∈ t, (n : ZMod (s i)) = r i) ↔ (n : ZMod (∏ i ∈ t, s i)) = R := by
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun i => (r i).val) s t
    (fun i hi => (hs_pos i hi).ne') hcop
  refine ⟨(k : ZMod (∏ i ∈ t, s i)), fun n => ?_⟩
  have hM_eq : (n : ZMod (∏ i ∈ t, s i)) = (k : ZMod (∏ i ∈ t, s i)) ↔
      Nat.ModEq (∏ i ∈ t, s i) n k := ZMod.natCast_eq_natCast_iff n k _
  rw [hM_eq]
  constructor
  · intro hn
    have hmod : ∀ i ∈ t, Nat.ModEq (s i) n k := by
      intro i hi
      have : NeZero (s i) := ⟨(hs_pos i hi).ne'⟩
      have h1 : Nat.ModEq (s i) n (r i).val :=
        (ZMod.natCast_eq_natCast_iff n (r i).val (s i)).mp (by rw [hn i hi, ZMod.natCast_zmod_val])
      exact h1.trans (hk i hi).symm
    rw [Nat.modEq_iff_dvd]
    have hdvd : ∀ i ∈ t, ((s i : ℕ) : ℤ) ∣ (k : ℤ) - (n : ℤ) := fun i hi =>
      Nat.modEq_iff_dvd.mp (hmod i hi)
    have hprod_dvd : (∏ i ∈ t, ((s i : ℕ) : ℤ)) ∣ (k : ℤ) - (n : ℤ) :=
      Finset.prod_dvd_of_coprime
        (fun i hi j hj hij => (Nat.isCoprime_iff_coprime.mpr (hcop hi hj hij)))
        hdvd
    simpa [Nat.cast_prod] using hprod_dvd
  · intro hprod i hi
    have : NeZero (s i) := ⟨(hs_pos i hi).ne'⟩
    have hdvd : s i ∣ ∏ j ∈ t, s j := Finset.dvd_prod_of_mem s hi
    have hmod : Nat.ModEq (s i) n k := hprod.of_dvd hdvd
    have h2 : Nat.ModEq (s i) n (r i).val := hmod.trans (hk i hi)
    have h3 := (ZMod.natCast_eq_natCast_iff n (r i).val (s i)).mpr h2
    rwa [ZMod.natCast_zmod_val] at h3

/-- Exact count of integers in `range M` congruent to `r` mod `d` when `d ∣ M`: equals `M / d`. -/
theorem card_range_filter_zmod_eq {M d : ℕ} [NeZero d] (hd : d ∣ M) (r : ZMod d) :
    ((Finset.range M).filter (fun n : ℕ => (n : ZMod d) = r)).card = M / d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  rcases hd with ⟨q, rfl⟩
  rw [Nat.mul_div_cancel_left q hd_pos]
  have hbij : (Finset.range q).image (fun t => r.val + t * d) =
      (Finset.range (d * q)).filter (fun n : ℕ => (n : ZMod d) = r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · have hr : r.val < d := ZMod.val_lt r
        have h1 : (t + 1) * d ≤ q * d := Nat.mul_le_mul_right d ht
        nlinarith
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    · rintro ⟨hnlt, hneq⟩
      have hmod : Nat.ModEq d n r.val :=
        (ZMod.natCast_eq_natCast_iff n r.val d).mp (by rw [hneq, ZMod.natCast_zmod_val])
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt r)] at hmod
      refine ⟨n / d, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rwa [mul_comm])
      · have hdiv := Nat.mod_add_div n d
        rw [hmod, mul_comm d] at hdiv
        exact hdiv
  rw [← hbij, Finset.card_image_of_injective]
  · exact Finset.card_range q
  · intro t₁ t₂ h
    exact Nat.eq_of_mul_eq_mul_right hd_pos (Nat.add_left_cancel h)

/-! ### Elementary Chebyshev, Mertens, and Squarefree Estimates (Zero PNT) -/

/-- For `0 <= t <= 1/2`, `exp (-2 t) <= 1 - t`. -/
theorem exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hprod : 1 ≤ Real.exp (2 * t) * (1 - t) := by
    have h1 : (1 + 2 * t + (2 * t) ^ 2 / 2) * (1 - t) ≤ Real.exp (2 * t) * (1 - t) :=
      mul_le_mul_of_nonneg_right hsum (by linarith)
    have h2 : 1 ≤ (1 + 2 * t + (2 * t) ^ 2 / 2) * (1 - t) := by
      have hsq : 2 * t ^ 3 ≤ t := by nlinarith
      nlinarith
    linarith
  have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
  have hinv : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv]
  exact (inv_le_iff_one_le_mul₀' hpos).mpr hprod

/-- Elementary upper bound `log 4 <= 3/2`. -/
theorem log_four_le_three_halves : Real.log 4 ≤ 3 / 2 := by
  have h : (4 : ℝ) ≤ Real.exp (3 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.cast_one, div_one, pow_one, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have := Real.log_le_log (by norm_num) h
  rwa [Real.log_exp] at this

/-- Product of prime squares up to `y`: `∏_{p <= y} p^2 <= exp(2 * log 4 * y)`. -/
theorem prod_primes_sq_le_exp (y : ℕ) :
    ((∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2 : ℕ) : ℝ) ≤
      Real.exp (2 * Real.log 4 * (y : ℝ)) := by
  have hpos : (0 : ℝ) < ((∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, p ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun (p : ℕ) hp => pow_pos ((Finset.mem_filter.mp hp).2 : Nat.Prime p).pos 2
  rw [← Real.log_le_iff_le_exp hpos]
  rw [Nat.cast_prod, Real.log_prod (fun (p : ℕ) hp => by
    exact_mod_cast pow_ne_zero 2 ((Finset.mem_filter.mp hp).2 : Nat.Prime p).ne_zero)]
  have hsum : ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, Real.log ((p ^ 2 : ℕ) : ℝ) =
      2 * Chebyshev.theta (y : ℝ) := by
    have hset : (Finset.Icc 1 y).filter Nat.Prime = (Finset.range (y + 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
    rw [hset, ← ChebyshevTheta.theta_eq_chebyshev_theta, ChebyshevTheta.theta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
    ring
  rw [hsum]
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg y)
  linarith

/-- Elementary prime reciprocal-square tail bound (via Abel summation and `theta(n) <= log 4 * n`):
    for all `z >= 2` and `B : ℕ`, `∑_{z < p <= B} 1 / p^2 <= 3 / (z * log z)`. -/
theorem sum_prime_inv_sq_Ioc_le (z B : ℕ) (hz : 2 ≤ z) :
    ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      3 / ((z : ℝ) * Real.log (z : ℝ)) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  by_cases hzB : z < B
  · have hlog_step : Real.log (z : ℝ) *
        ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime, ((1 : ℝ) / (p : ℝ) ^ 2) * Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpz : z < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hlog_le : Real.log (z : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hz_pos (by exact_mod_cast hpz.le)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have habel := ChebyshevTheta.abel_prime_sum z B hzB (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
    have htheta_le : ∀ n : ℕ, ChebyshevTheta.theta n ≤ Real.log 4 * (n : ℝ) := fun n => by
      rw [ChebyshevTheta.theta_eq_chebyshev_theta]
      exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    have hterm_le : ∀ i ∈ Finset.Ioc z (B - 1),
        -((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 2) * ChebyshevTheta.theta i ≤
          2 * Real.log 4 * ((1 : ℝ) / (i : ℝ) - (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
      intro i hi
      have hi1 : 1 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
      have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
      have hi1pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      have hdiff_nn : 0 ≤ (1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 := by
        have hlt : (i : ℝ) ^ 2 ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ i) 2
        have := one_div_le_one_div_of_le (sq_pos_of_pos hipos) hlt
        linarith
      have hstep1 : -((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 2) * ChebyshevTheta.theta i ≤
          ((1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * (Real.log 4 * (i : ℝ)) := by
        have : -((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 2) =
            (1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (htheta_le i) hdiff_nn
      refine hstep1.trans ?_
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have halg : ((1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * (i : ℝ) ≤
          2 * ((1 : ℝ) / (i : ℝ) - (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
        have hcoe : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; rfl
        rw [hcoe]
        have hi1p : (0 : ℝ) < (i : ℝ) + 1 := by linarith
        rw [show ((1 : ℝ) / (i : ℝ) ^ 2 - 1 / ((i : ℝ) + 1) ^ 2) * (i : ℝ) =
            (2 * (i : ℝ) + 1) / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) by field_simp; ring]
        rw [show 2 * ((1 : ℝ) / (i : ℝ) - 1 / ((i : ℝ) + 1)) =
            (2 * ((i : ℝ) + 1)) / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) by field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc
        ((1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * (Real.log 4 * (i : ℝ))
            = Real.log 4 * (((1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2) * (i : ℝ)) := by ring
        _ ≤ Real.log 4 * (2 * ((1 : ℝ) / (i : ℝ) - (1 : ℝ) / ((i + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left halg hlog4_nn
        _ = 2 * Real.log 4 * ((1 : ℝ) / (i : ℝ) - (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) := by ring
    have htelesc : ∑ i ∈ Finset.Ioc z (B - 1),
        ((1 : ℝ) / (i : ℝ) - (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / ((z + 1 : ℕ) : ℝ) - (1 : ℝ) / (B : ℝ) := by
      have hlen : B = z + 1 + (B - 1 - z) := by omega
      have hIoc : Finset.Ioc z (B - 1) = (Finset.range (B - 1 - z)).image (fun k => z + 1 + k) := by
        ext i
        simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨i - (z + 1), by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hIoc, Finset.sum_image (fun a _ b _ h => by omega)]
      have hsub := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((z + 1 + k : ℕ) : ℝ)) (B - 1 - z)
      have hstep : ∀ k : ℕ, (1 : ℝ) / ((z + 1 + k : ℕ) : ℝ) - (1 : ℝ) / ((z + 1 + k + 1 : ℕ) : ℝ) =
          (1 : ℝ) / ((z + 1 + k : ℕ) : ℝ) - (1 : ℝ) / ((z + 1 + (k + 1) : ℕ) : ℝ) := fun k => by
        rw [show z + 1 + k + 1 = z + 1 + (k + 1) by omega]
      simp_rw [hstep]
      rw [hsub, add_zero, show z + 1 + (B - 1 - z) = B by omega]
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have habel_le : ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime, ((1 : ℝ) / (p : ℝ) ^ 2) * Real.log (p : ℝ) ≤
        2 * Real.log 4 / (z : ℝ) := by
      rw [habel]
      have h1 : (1 : ℝ) / (B : ℝ) ^ 2 * ChebyshevTheta.theta B ≤ Real.log 4 / (B : ℝ) := by
        calc
          (1 : ℝ) / (B : ℝ) ^ 2 * ChebyshevTheta.theta B
              ≤ (1 : ℝ) / (B : ℝ) ^ 2 * (Real.log 4 * (B : ℝ)) :=
                mul_le_mul_of_nonneg_left (htheta_le B) (by positivity)
          _ = Real.log 4 / (B : ℝ) := by field_simp [hB_pos.ne']
      have h2 : 0 ≤ (1 : ℝ) / ((z + 1 : ℕ) : ℝ) ^ 2 * ChebyshevTheta.theta z :=
        mul_nonneg (by positivity) (ChebyshevTheta.theta_nonneg z)
      have h3 : -∑ i ∈ Finset.Ioc z (B - 1),
            ((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 2) * ChebyshevTheta.theta i ≤
          2 * Real.log 4 * ((1 : ℝ) / ((z + 1 : ℕ) : ℝ) - (1 : ℝ) / (B : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        calc
          ∑ i ∈ Finset.Ioc z (B - 1),
              -(((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 2) * ChebyshevTheta.theta i)
              = ∑ i ∈ Finset.Ioc z (B - 1),
                -((1 : ℝ) / ((i + 1 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 2) * ChebyshevTheta.theta i := by
                refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ i ∈ Finset.Ioc z (B - 1),
                2 * Real.log 4 * ((1 : ℝ) / (i : ℝ) - (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) :=
                Finset.sum_le_sum hterm_le
          _ = 2 * Real.log 4 * ((1 : ℝ) / ((z + 1 : ℕ) : ℝ) - (1 : ℝ) / (B : ℝ)) := by
                rw [← Finset.mul_sum, htelesc]
      have hz1_le : (1 : ℝ) / ((z + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (z : ℝ) :=
        one_div_le_one_div_of_le hz_pos (by exact_mod_cast Nat.le_succ z)
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h4 : Real.log 4 / (B : ℝ) +
          2 * Real.log 4 * ((1 : ℝ) / ((z + 1 : ℕ) : ℝ) - (1 : ℝ) / (B : ℝ)) ≤
          2 * Real.log 4 / (z : ℝ) := by
        have hB_nn : (0 : ℝ) ≤ Real.log 4 / (B : ℝ) := div_nonneg hlog4_nn hB_pos.le
        have hsub_eq : Real.log 4 / (B : ℝ) +
            2 * Real.log 4 * ((1 : ℝ) / ((z + 1 : ℕ) : ℝ) - (1 : ℝ) / (B : ℝ)) =
            2 * Real.log 4 * ((1 : ℝ) / ((z + 1 : ℕ) : ℝ)) - Real.log 4 / (B : ℝ) := by ring
        have : 2 * Real.log 4 * ((1 : ℝ) / ((z + 1 : ℕ) : ℝ)) ≤ 2 * Real.log 4 / (z : ℝ) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by linarith) hz_pos (by exact_mod_cast Nat.le_succ z)
        linarith
      linarith
    have hfin : Real.log (z : ℝ) *
        ∑ p ∈ (Finset.Ioc z B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / (z : ℝ) := by
      have hlog4 := log_four_le_three_halves
      have h3 : 2 * Real.log 4 / (z : ℝ) ≤ 3 / (z : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hz_pos.le
      linarith
    rw [le_div_iff₀ (mul_pos hz_pos hlogz_pos)]
    have hmul := mul_le_mul_of_nonneg_left hfin hz_pos.le
    have hcancel : (z : ℝ) * (3 / (z : ℝ)) = 3 := mul_div_cancel₀ 3 hz_pos.ne'
    linarith
  · have hemp : Finset.Ioc z B = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.filter_empty, Finset.sum_empty]
    positivity

/-- Elementary upper bound on the full prime reciprocal-square sum:
    `∑_{p <= B} 1 / p^2 <= 493 / 1000` for every `B : ℕ`. -/
theorem sum_prime_inv_sq_all_le (B : ℕ) :
    ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 493 / 1000 := by
  let Ssmall : Finset ℕ := {2, 3, 5, 7}
  let Sbig : Finset ℕ := (Finset.range B).image (fun k : ℕ => 2 * k + 9)
  have hdisj : Disjoint Ssmall Sbig := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩
    simp only [Ssmall, Finset.mem_insert, Finset.mem_singleton] at hp1
    omega
  have hsub : (Finset.Icc 1 B).filter Nat.Prime ⊆ Ssmall ∪ Sbig := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    rw [Finset.mem_union]
    by_cases h8 : p ≤ 7
    · left
      have h2 := hp_prime.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hp_prime
      have hne6 : p ≠ 6 := fun h => by subst h; norm_num at hp_prime
      simp only [Ssmall, Finset.mem_insert, Finset.mem_singleton]
      omega
    · right
      have hodd := hp_prime.odd_of_ne_two (by omega)
      rcases hodd with ⟨m, hm⟩
      exact Finset.mem_image.mpr ⟨m - 4, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le : ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤
      (∑ p ∈ Ssmall, (1 : ℝ) / (p : ℝ) ^ 2) + ∑ p ∈ Sbig, (1 : ℝ) / (p : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_union hdisj]
  have hsmall : ∑ p ∈ Ssmall, (1 : ℝ) / (p : ℝ) ^ 2 = 18589 / 44100 := by
    dsimp only [Ssmall]; norm_num
  have htail : ∑ p ∈ Sbig, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 14 := by
    dsimp only [Sbig]
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    have hterm : ∀ k ∈ Finset.range B,
        (1 : ℝ) / ((2 * k + 9 : ℕ) : ℝ) ^ 2 ≤
          (1 / 2 : ℝ) * ((1 : ℝ) / ((2 * k + 7 : ℕ) : ℝ) - (1 : ℝ) / ((2 * k + 9 : ℕ) : ℝ)) := by
      intro k _
      have h1 : (0 : ℝ) < (2 * (k : ℝ) + 7) := by positivity
      have h2 : (0 : ℝ) < (2 * (k : ℝ) + 9) := by positivity
      push_cast
      rw [show (1 / 2 : ℝ) * (1 / (2 * (k : ℝ) + 7) - 1 / (2 * (k : ℝ) + 9)) =
          1 / ((2 * (k : ℝ) + 7) * (2 * (k : ℝ) + 9)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have htel := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((2 * k + 7 : ℕ) : ℝ)) B
    have hstep : ∀ k : ℕ, (1 : ℝ) / ((2 * k + 7 : ℕ) : ℝ) - (1 : ℝ) / ((2 * k + 9 : ℕ) : ℝ) =
        (1 : ℝ) / ((2 * k + 7 : ℕ) : ℝ) - (1 : ℝ) / ((2 * (k + 1) + 7 : ℕ) : ℝ) := fun k => by
      rw [show 2 * k + 9 = 2 * (k + 1) + 7 by omega]
    simp_rw [hstep]
    rw [htel]
    have hnn : (0 : ℝ) ≤ (2 * (B : ℝ) + 7)⁻¹ := by positivity
    norm_num
    linarith
  linarith

/-- Elementary Chebyshev window lower bound from `MertensElementary.sum_log_prime_div_eq_log`:
    for every `P >= 1`, `∑_{P < p <= e^14 * P} log p / p >= 1`. -/
theorem sum_log_prime_div_window_ge {P : ℝ} (hP : 1 ≤ P) :
    1 ≤ ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) := by
  have he14 : (1 : ℝ) ≤ Real.exp 14 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hEP : 1 ≤ Real.exp 14 * P := by nlinarith
  have h1 := MertensElementary.sum_log_prime_div_eq_log hEP
  have h2 := MertensElementary.sum_log_prime_div_eq_log hP
  have hdiff : (∑ p ∈ (Finset.Ioc 0 ⌊Real.exp 14 * P⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ (Finset.Ioc 0 ⌊P⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) =
      ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    have hfl : ⌊P⌋₊ ≤ ⌊Real.exp 14 * P⌋₊ := Nat.floor_mono (by nlinarith)
    have hunion : (Finset.Ioc 0 ⌊Real.exp 14 * P⌋₊).filter Nat.Prime =
        (Finset.Ioc 0 ⌊P⌋₊).filter Nat.Prime ∪ (Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h0, hhi⟩, hp⟩
        by_cases hle : p ≤ ⌊P⌋₊
        · exact Or.inl ⟨⟨h0, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
      · rintro (⟨⟨h0, hle⟩, hp⟩ | ⟨⟨hlo, hhi⟩, hp⟩)
        · exact ⟨⟨h0, hle.trans hfl⟩, hp⟩
        · exact ⟨⟨by omega, hhi⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc 0 ⌊P⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [hunion, Finset.sum_union hdisj]; ring
  rw [← hdiff]
  have hlog : Real.log (Real.exp 14 * P) - Real.log P = 14 := by
    rw [Real.log_mul (Real.exp_pos 14).ne' (by linarith), Real.log_exp]; ring
  have hlog4 := log_four_le_three_halves
  have hlo1 := (abs_le.mp h1).1
  have hhi2 := (abs_le.mp h2).2
  linarith

/-- Elementary Chebyshev lower bound on `theta`: for all `x >= e^14`, `x / e^14 <= Chebyshev.theta x`. -/
theorem chebyshev_theta_ge_elementary {x : ℝ} (hx : Real.exp 14 ≤ x) :
    x / Real.exp 14 ≤ Chebyshev.theta x := by
  have he_pos : 0 < Real.exp 14 := Real.exp_pos 14
  have hP : 1 ≤ x / Real.exp 14 := (one_le_div he_pos).mpr hx
  have hwin := sum_log_prime_div_window_ge hP
  rw [mul_div_cancel₀ _ he_pos.ne'] at hwin
  have hle : ∑ p ∈ (Finset.Ioc ⌊x / Real.exp 14⌋₊ ⌊x⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ≤ (Real.exp 14 / x) * Chebyshev.theta x := by
    have hsub : (Finset.Ioc ⌊x / Real.exp 14⌋₊ ⌊x⌋₊).filter Nat.Prime ⊆
        (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hstep1 : ∑ p ∈ (Finset.Ioc ⌊x / Real.exp 14⌋₊ ⌊x⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc ⌊x / Real.exp 14⌋₊ ⌊x⌋₊).filter Nat.Prime,
          (Real.exp 14 / x) * Real.log (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_gt : ⌊x / Real.exp 14⌋₊ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp_ge : x / Real.exp 14 ≤ (p : ℝ) := by
        have hlt := Nat.lt_floor_add_one (x / Real.exp 14)
        have hle' : (⌊x / Real.exp 14⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
        linarith
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      have hinv : (1 : ℝ) / (p : ℝ) ≤ Real.exp 14 / x := by
        conv_rhs => rw [← one_div_div]
        exact one_div_le_one_div_of_le (div_pos (by linarith) he_pos) hp_ge
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right hinv hlog_nn
    refine hstep1.trans ?_
    rw [← Finset.mul_sum]
    have hth : Chebyshev.theta x =
        ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [← ChebyshevTheta.theta_floor_eq_chebyshev_theta, ChebyshevTheta.theta]
    rw [hth]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p))
      (div_nonneg he_pos.le (by linarith))
  have hx_pos : 0 < x := lt_of_lt_of_le he_pos hx
  have h1 : 1 ≤ (Real.exp 14 / x) * Chebyshev.theta x := hwin.trans hle
  rw [div_le_iff₀ he_pos]
  have h2 := mul_le_mul_of_nonneg_left h1 hx_pos.le
  rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hx_pos.ne'] at h2
  linarith

/-- Elementary window lower bound for `∑_{P < p <= e^14 P} 1 / p^2`. -/
theorem sum_prime_inv_sq_window_ge {P : ℝ} (hP : 2 ≤ P) :
    1 / (Real.exp 14 * P * Real.log (Real.exp 14 * P)) ≤
      ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ) ^ 2 := by
  have he_pos : 0 < Real.exp 14 := Real.exp_pos 14
  have he_ge : (1 : ℝ) ≤ Real.exp 14 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hEP_pos : 0 < Real.exp 14 * P := by positivity
  have hlog_pos : 0 < Real.log (Real.exp 14 * P) := Real.log_pos (by nlinarith)
  have hwin := sum_log_prime_div_window_ge (by linarith : 1 ≤ P)
  have hle : ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ≤
      (Real.exp 14 * P * Real.log (Real.exp 14 * P)) *
        ∑ p ∈ (Finset.Ioc ⌊P⌋₊ ⌊Real.exp 14 * P⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_le_fl := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp_le : (p : ℝ) ≤ Real.exp 14 * P :=
      (Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le hEP_pos.le)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_le : Real.log (p : ℝ) ≤ Real.log (Real.exp 14 * P) := Real.log_le_log hp_pos hp_le
    have hmul_le : (p : ℝ) * Real.log (p : ℝ) ≤ Real.exp 14 * P * Real.log (Real.exp 14 * P) :=
      mul_le_mul hp_le hlog_le (Real.log_natCast_nonneg p) hEP_pos.le
    calc
      Real.log (p : ℝ) / (p : ℝ) = ((p : ℝ) * Real.log (p : ℝ)) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        field_simp [hp_pos.ne']
      _ ≤ (Real.exp 14 * P * Real.log (Real.exp 14 * P)) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hmul_le (by positivity)
  rw [div_le_iff₀ (mul_pos hEP_pos hlog_pos)]
  linarith

/-- Elementary prime-counting upper bound: for all `D >= 4`,
    `pi(D) <= 6 * D / log D`. -/
theorem primeCounting_le_chebyshev (D : ℕ) (hD : 4 ≤ D) :
    (((Finset.Icc 1 D).filter Nat.Prime).card : ℝ) ≤ 6 * (D : ℝ) / Real.log (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  let s := Nat.sqrt D
  have hsplit : ((Finset.Icc 1 D).filter Nat.Prime).card ≤
      ((Finset.Icc 1 s).filter Nat.Prime).card + ((Finset.Ioc s D).filter Nat.Prime).card := by
    have hsub : (Finset.Icc 1 D).filter Nat.Prime ⊆
        (Finset.Icc 1 s).filter Nat.Prime ∪ (Finset.Ioc s D).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      by_cases hps : p ≤ s
      · exact Or.inl ⟨⟨hp.1.1, hps⟩, hp.2⟩
      · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsmall : (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) ≤ 2 * (D : ℝ) / Real.log (D : ℝ) := by
    have h1 : (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) ≤ Real.sqrt (D : ℝ) := by
      have hc : ((Finset.Icc 1 s).filter Nat.Prime).card ≤ s := by
        simpa [Nat.card_Icc] using Finset.card_filter_le (Finset.Icc 1 s) Nat.Prime
      exact (Nat.cast_le.mpr hc).trans (by
        rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' D))
    have hlog_sq : Real.log (D : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
      have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hD_pos.le
      have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hD_pos)
      have h3 : Real.log (D : ℝ) = 2 * Real.log (Real.sqrt (D : ℝ)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      linarith
    refine h1.trans ?_
    rw [le_div_iff₀ hlogD_pos]
    calc
      Real.sqrt (D : ℝ) * Real.log (D : ℝ) ≤ Real.sqrt (D : ℝ) * (2 * Real.sqrt (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_sq (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (D : ℝ) ^ 2) := by ring
      _ = 2 * (D : ℝ) := by rw [Real.sq_sqrt hD_pos.le]
  have hbig : (((Finset.Ioc s D).filter Nat.Prime).card : ℝ) ≤ 4 * (D : ℝ) / Real.log (D : ℝ) := by
    have hsum : (((Finset.Ioc s D).filter Nat.Prime).card : ℝ) * (Real.log (D : ℝ) / 2) ≤
        Chebyshev.theta (D : ℝ) := by
      rw [← ChebyshevTheta.theta_eq_chebyshev_theta, ChebyshevTheta.theta]
      have hsub : (Finset.Ioc s D).filter Nat.Prime ⊆ (Finset.range (D + 1)).filter Nat.Prime := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      calc
        (((Finset.Ioc s D).filter Nat.Prime).card : ℝ) * (Real.log (D : ℝ) / 2)
            = ∑ _p ∈ (Finset.Ioc s D).filter Nat.Prime, (Real.log (D : ℝ) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ (Finset.Ioc s D).filter Nat.Prime, Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hps : s < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
              have hD_lt : D < p ^ 2 := by
                have := Nat.lt_succ_sqrt D
                nlinarith
              have h1 : Real.log (D : ℝ) ≤ Real.log ((p : ℝ) ^ 2) :=
                Real.log_le_log hD_pos (by exact_mod_cast hD_lt.le)
              rw [Real.log_pow] at h1
              push_cast at h1; linarith
        _ ≤ ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    have hth := Chebyshev.theta_le_log4_mul_x hD_pos.le
    have hlog4 := log_four_le_three_halves
    rw [le_div_iff₀ hlogD_pos]
    nlinarith
  have hcast : (((Finset.Icc 1 D).filter Nat.Prime).card : ℝ) ≤
      (((Finset.Icc 1 s).filter Nat.Prime).card : ℝ) +
      (((Finset.Ioc s D).filter Nat.Prime).card : ℝ) := by exact_mod_cast hsplit
  have hsum6 : 2 * (D : ℝ) / Real.log (D : ℝ) + 4 * (D : ℝ) / Real.log (D : ℝ) =
      6 * (D : ℝ) / Real.log (D : ℝ) := by ring
  linarith

/-- Elementary prime reciprocal sum upper bound (via `MertensElementary`):
    for all `x >= 4`, `∑_{p <= x} 1 / p <= log (log x) + 20`. -/
theorem sum_prime_inv_le_log_log {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log x) + 20 := by
  have hx2 : 2 ≤ x := by linarith
  let f : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, f n / Real.log (n : ℝ) := by
    have hI : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Ioc 1 ⌊x⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.one_lt, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Prime
    · simp only [f, ite_eq_left hn]
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn.one_lt)).ne'
      field_simp [hlog_ne]
    · simp [f, hn]
  rw [hsum_eq, MertensElementary.sum_div_log_eq hx2 f]
  have hpart : ∀ t : ℝ, 2 ≤ t →
      ∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n ≤ Real.log t + 6 := by
    intro t ht
    have hI : ∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n =
        ∑ p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.sum_filter]
      have hsub : Finset.Ioc 0 ⌊t⌋₊ = insert 1 (Finset.Ioc 1 ⌊t⌋₊) := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
        omega
      rw [hsub, Finset.sum_insert (by simp)]
      simp only [Nat.not_prime_one, ite_false, zero_add]
      refine Finset.sum_congr rfl fun n _ => rfl
    rw [hI]
    have hle := MertensElementary.sum_log_prime_div_le (by linarith : 1 ≤ t)
    have hlog4 := log_four_le_three_halves
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 := Real.exp_one_lt_three
      nlinarith [Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos (1 / 2)) h
    rwa [Real.log_exp] at this
  have hlogx_ge : (1 : ℝ) ≤ Real.log x := by
    have h1 : (2 : ℝ) ^ 2 ≤ x := by linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2; linarith
  have hterm1 : (∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, f n) / Real.log x ≤ 7 := by
    calc
      (∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, f n) / Real.log x
          ≤ (Real.log x + 6) / Real.log x := div_le_div_of_nonneg_right (hpart x hx2) hlogx_pos.le
      _ = 1 + 6 / Real.log x := by field_simp [hlogx_pos.ne']
      _ ≤ 1 + 6 / 1 := by gcongr
      _ = 7 := by norm_num
  have hint_le : ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) / (t * Real.log t ^ 2) ≤
      Real.log (Real.log x) - Real.log (Real.log 2) + 12 := by
    have hint1 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log t))
        MeasureTheory.volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hx2, Set.mem_Icc] at ht
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have ht0 : t ≠ 0 := by linarith
      have hmul : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlt
      exact ContinuousAt.continuousWithinAt (continuousAt_const.div
        (continuousAt_id.mul (Real.continuousAt_log ht0)) hmul)
    have hint2 : IntervalIntegrable (fun t : ℝ => (6 : ℝ) / (t * Real.log t ^ 2))
        MeasureTheory.volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hx2, Set.mem_Icc] at ht
      have hlt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith)).ne'
      have ht0 : t ≠ 0 := by linarith
      have hmul : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlt
      exact ContinuousAt.continuousWithinAt (continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hmul)
    have hintL : IntervalIntegrable (fun t : ℝ => (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) / (t * Real.log t ^ 2))
        MeasureTheory.volume 2 x := by
      have hmono : Monotone (fun t : ℝ => ∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) := by
        intro a b hab
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)) (fun n _ _ => ?_)
        dsimp only [f]
        split_ifs
        · exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
        · exact le_rfl
      have hm_meas : MeasureTheory.AEStronglyMeasurable
          (fun t : ℝ => (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) / (t * Real.log t ^ 2))
          (MeasureTheory.volume.restrict (Set.Ioc 2 x)) := by
        have h1 := hmono.measurable.aestronglyMeasurable (μ := MeasureTheory.volume.restrict (Set.Ioc 2 x))
        have h2 : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Ioc 2 x) := by
          intro t ht
          have hlt : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hmul : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero ht0 hlt
          exact ContinuousAt.continuousWithinAt
            ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hmul)
        exact (h1.mul (h2.aestronglyMeasurable measurableSet_Ioc)).congr
          (MeasureTheory.ae_of_all _ fun t => by simp [div_eq_mul_inv])
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx2]
      refine MeasureTheory.Integrable.mono'
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx2).mp (hint1.add hint2)) hm_meas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have ht_pos : 0 < t := by linarith [ht.1]
      have hnn : 0 ≤ ∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n := Finset.sum_nonneg fun n _ => by
        dsimp only [f]; split_ifs
        · exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
        · exact le_rfl
      rw [Real.norm_of_nonneg (div_nonneg hnn (by positivity))]
      have hup := hpart t ht.1.le
      calc
        (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) / (t * Real.log t ^ 2)
            ≤ (Real.log t + 6) / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right hup (by positivity)
        _ = 1 / (t * Real.log t) + 6 / (t * Real.log t ^ 2) := by
              field_simp [ht_pos.ne', hlt_pos.ne']
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x,
        (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) / (t * Real.log t ^ 2) ≤
          1 / (t * Real.log t) + 6 / (t * Real.log t ^ 2) := by
      intro t ht
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have ht_pos : 0 < t := by linarith [ht.1]
      calc
        (∑ n ∈ Finset.Ioc 1 ⌊t⌋₊, f n) / (t * Real.log t ^ 2)
            ≤ (Real.log t + 6) / (t * Real.log t ^ 2) :=
              div_le_div_of_nonneg_right (hpart t ht.1) (by positivity)
        _ = 1 / (t * Real.log t) + 6 / (t * Real.log t ^ 2) := by
              field_simp [ht_pos.ne', hlt_pos.ne']
    have hcmp := intervalIntegral.integral_mono_on hx2 hintL (hint1.add hint2) hpt
    rw [intervalIntegral.integral_add hint1 hint2, MertensElementary.integral_one_div_mul_log hx2] at hcmp
    have htail6 : ∫ t in (2 : ℝ)..x, (6 : ℝ) / (t * Real.log t ^ 2) ≤ 12 := by
      have hanti : ∫ t in (2 : ℝ)..x, (6 : ℝ) / (t * Real.log t ^ 2) =
          (-6 / Real.log x) - (-6 / Real.log 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -6 / Real.log t) ?_ hint2
        intro t ht
        rw [Set.uIcc_of_le hx2, Set.mem_Icc] at ht
        have ht0 : t ≠ 0 := by linarith
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hd := HasDerivAt.fun_div (hasDerivAt_const t (-6 : ℝ)) (Real.hasDerivAt_log ht0) hlt
        convert hd using 1
        field_simp [ht0, hlt]; ring
      rw [hanti]
      have h1 : 6 / Real.log 2 ≤ 12 := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]; linarith
      have h2 : 0 ≤ 6 / Real.log x := div_nonneg (by norm_num) hlogx_pos.le
      have h3 : -6 / Real.log x - -6 / Real.log 2 = 6 / Real.log 2 - 6 / Real.log x := by ring
      linarith
    linarith
  have hneg_log_log2 : -Real.log (Real.log 2) ≤ 1 := by
    have h1 : Real.exp (-1) ≤ Real.log 2 := by
      have h2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have := Real.exp_one_gt_d9
        rw [inv_le_iff_one_le_mul₀' (Real.exp_pos 1)]
        linarith
      linarith
    have := Real.log_le_log (Real.exp_pos (-1)) h1
    rw [Real.log_exp] at this
    linarith
  linarith

/-- Finite tail of `1 / d^2`: `∑_{d = a + 1}^b 1 / d^2 <= 1 / a` for `a >= 1`. -/
theorem sum_inv_sq_Ioc_le (a b : ℕ) (ha : 1 ≤ a) :
    ∑ d ∈ Finset.Ioc a b, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (a : ℝ) := by
  by_cases hab : a < b
  · have hterm : ∀ d ∈ Finset.Ioc a b,
        (1 : ℝ) / (d : ℝ) ^ 2 ≤ (1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ) := by
      intro d hd
      have hd_gt : a < d := (Finset.mem_Ioc.mp hd).1
      have hd2 : 2 ≤ d := by omega
      have hpos1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
      have hpos2 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hsub]
      rw [show (1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) by
        field_simp [hpos2.ne', (by linarith : (d : ℝ) - 1 ≠ 0)]; ring]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    have hIoc : Finset.Ioc a b = (Finset.range (b - a)).image (fun k => a + 1 + k) := by
      ext d
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨d - (a + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIoc, Finset.sum_image (fun x _ y _ h => by omega)]
    have hstep : ∀ k : ℕ, (1 : ℝ) / (((a + 1 + k - 1 : ℕ) : ℝ)) - (1 : ℝ) / ((a + 1 + k : ℕ) : ℝ) =
        (1 : ℝ) / ((a + k : ℕ) : ℝ) - (1 : ℝ) / ((a + (k + 1) : ℕ) : ℝ) := fun k => by
      rw [show a + 1 + k - 1 = a + k by omega, show a + 1 + k = a + (k + 1) by omega]
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun k => (1 : ℝ) / ((a + k : ℕ) : ℝ)) (b - a), add_zero]
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((a + (b - a) : ℕ) : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Infinite sum `∑' d, μ(d) / d^2 = 6 / π^2` (proved from `hasSum_zeta_two` and
    `ArithmeticFunction.moebius_mul_coe_zeta`, zero analytic continuation). -/
theorem hasSum_moebius_div_sq :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hzeta : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsumm_mu : Summable (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded (g := fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) hzeta.summable fun d => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
  have hmul : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6) = 1 := by
    rw [← hzeta.tsum_eq]
    have hprod_sum : ∀ N : ℕ, 4 ≤ N →
        |(∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) - 1| ≤
          (Real.pi ^ 2 / 3) / ((Nat.sqrt N : ℕ) : ℝ) := by
      intro N hN
      have hN1 : 1 ≤ N := by omega
      have h1 : (1 : ℝ) = ∑ m ∈ Finset.Icc 1 N,
          ((∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) / (m : ℝ) ^ 2) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro m hm hm1
          have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
          have hdiv := ArithmeticFunction.moebius_mul_coe_zeta
          have hat := ArithmeticFunction.ext_iff.mp hdiv m
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, ite_eq_right hm1] at hat
          have hsum0 : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
            have h1' : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 *
                (ArithmeticFunction.zeta x.2 : ℤ) = 0 := hat
            have h2' : ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 *
                (ArithmeticFunction.zeta x.2 : ℤ) = ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
              rw [Nat.sum_divisorsAntidiagonal (fun d k => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta k : ℤ))]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hq0 : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne',
                Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)⟩
              simp [ArithmeticFunction.zeta_apply, hq0]
            rw [h2'] at h1'
            exact_mod_cast h1'
          rw [hsum0, zero_div]
        · intro h1not; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) h1not
      have hreord : ∑ m ∈ Finset.Icc 1 N,
            ((∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) / (m : ℝ) ^ 2) =
          ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        have hL : ∑ m ∈ Finset.Icc 1 N,
            ((∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) / (m : ℝ) ^ 2) =
            ∑ x ∈ (Finset.Icc 1 N).sigma (fun m => m.divisors),
              (ArithmeticFunction.moebius x.2 : ℝ) / (x.1 : ℝ) ^ 2 := by
          simp_rw [Finset.sum_div]
          rw [Finset.sum_sigma']
        have hR : ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2) =
            ∑ y ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
              ((ArithmeticFunction.moebius y.1 : ℝ) / (y.1 : ℝ) ^ 2) * ((1 : ℝ) / (y.2 : ℝ) ^ 2) := by
          rw [Finset.sum_sigma']
        rw [hL, hR]
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨m, d⟩ hx
          rcases Finset.mem_sigma.mp hx with ⟨hm, hd⟩
          dsimp only at hm hd ⊢
          have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hm_le := (Finset.mem_Icc.mp hm).2
          have hd_pos := Nat.pos_of_mem_divisors hd
          have hd_dvd := Nat.dvd_of_mem_divisors hd
          have hd_le : d ≤ N := (Nat.le_of_dvd hm_pos hd_dvd).trans hm_le
          have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd_dvd) hd_pos
          exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
            Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hm_le⟩⟩
        · rintro ⟨m₁, d₁⟩ hx₁ ⟨m₂, d₂⟩ hx₂ heq
          have hd₁ : d₁ ∣ m₁ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₁).2
          have hd₂ : d₂ ∣ m₂ := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx₂).2
          have hfst : d₁ = d₂ := congrArg Sigma.fst heq
          subst hfst
          have hsnd : m₁ / d₁ = m₂ / d₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have hm : m₁ = m₂ := by
            rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hsnd]
          subst hm; rfl
        · rintro ⟨d, k⟩ hy
          rcases Finset.mem_sigma.mp hy with ⟨hd, hk⟩
          dsimp only at hd hk ⊢
          have hd1 := (Finset.mem_Icc.mp hd).1
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk_le := (Finset.mem_Icc.mp hk).2
          have hdk_le : d * k ≤ N := (Nat.mul_le_mul_left d hk_le).trans (Nat.mul_div_le N d)
          have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd1 hk1
          refine ⟨⟨d * k, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdk_pos, hdk_le⟩,
            Nat.mem_divisors.mpr ⟨dvd_mul_right d k, Nat.mul_ne_zero (by omega) (by omega)⟩⟩, ?_⟩
          simp only [Nat.mul_div_cancel_left k hd1]
        · rintro ⟨m, d⟩ hx
          have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hx).2
          have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
          dsimp only; rw [hm_eq]; ring
      have h1_rew : (1 : ℝ) = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2) :=
        h1.trans hreord
      conv_lhs => arg 1; arg 2; rw [h1_rew]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ d ∈ Finset.Icc 1 N,
          |(∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2)) -
           (∑ k ∈ Finset.Icc 1 (N / d), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2))| ≤
          (1 / (d : ℝ) ^ 2) * (∑ k ∈ Finset.Ioc (N / d) N, (1 : ℝ) / (k : ℝ) ^ 2) := by
        intro d _
        have hd_le : N / d ≤ N := Nat.div_le_self N d
        have hunion : Finset.Icc 1 N = Finset.Icc 1 (N / d) ∪ Finset.Ioc (N / d) N := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          have h0 : 0 ≤ N / d := Nat.zero_le _
          by_cases hk : k ≤ N / d <;> omega
        have hdisj : Disjoint (Finset.Icc 1 (N / d)) (Finset.Ioc (N / d) N) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
        rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left, ← Finset.mul_sum, abs_mul]
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ioc (N / d) N, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_nonneg fun k _ => by positivity
        rw [abs_of_nonneg hsum_nn]
        have hmu : |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤ 1 / (d : ℝ) ^ 2 := by
          rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hmu (Finset.sum_nonneg fun _ _ => by positivity)
      refine (Finset.sum_le_sum hterm).trans ?_
      let s := Nat.sqrt N
      have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
      have hsN : s ≤ N := Nat.sqrt_le_self N
      have hsplit_I : Finset.Icc 1 N = Finset.Icc 1 s ∪ Finset.Ioc s N := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj_I : Disjoint (Finset.Icc 1 s) (Finset.Ioc s N) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hsplit_I, Finset.sum_union hdisj_I]
      have hpart1 : ∑ d ∈ Finset.Icc 1 s,
            (1 / (d : ℝ) ^ 2) * (∑ k ∈ Finset.Ioc (N / d) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          (Real.pi ^ 2 / 6) / (s : ℝ) := by
        have hle1 : ∀ d ∈ Finset.Icc 1 s,
            (1 / (d : ℝ) ^ 2) * (∑ k ∈ Finset.Ioc (N / d) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤
            (1 / (d : ℝ) ^ 2) * (1 / (s : ℝ)) := by
          intro d hd
          have hd1 := (Finset.mem_Icc.mp hd).1
          have hds := (Finset.mem_Icc.mp hd).2
          have hNd_ge : s ≤ N / d := by
            exact (Nat.le_div_iff_mul_le hd1).mpr ((Nat.mul_le_mul_left s hds).trans (Nat.sqrt_le N))
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (sum_inv_sq_Ioc_le (N / d) N (hs1.trans hNd_ge)).trans ?_
          exact one_div_le_one_div_of_le (by exact_mod_cast hs1) (by exact_mod_cast hNd_ge)
        refine (Finset.sum_le_sum hle1).trans ?_
        rw [← Finset.sum_mul]
        have hsum_le : ∑ d ∈ Finset.Icc 1 s, (1 : ℝ) / (d : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
          (hzeta.summable.sum_le_tsum (Finset.Icc 1 s) (fun _ _ => by positivity)).trans_eq hzeta.tsum_eq
        calc
          (∑ d ∈ Finset.Icc 1 s, (1 : ℝ) / (d : ℝ) ^ 2) * (1 / (s : ℝ))
              ≤ (Real.pi ^ 2 / 6) * (1 / (s : ℝ)) :=
                mul_le_mul_of_nonneg_right hsum_le (by positivity)
          _ = (Real.pi ^ 2 / 6) / (s : ℝ) := by ring
      have hpart2 : ∑ d ∈ Finset.Ioc s N,
            (1 / (d : ℝ) ^ 2) * (∑ k ∈ Finset.Ioc (N / d) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤
          (Real.pi ^ 2 / 6) / (s : ℝ) := by
        have hle2 : ∀ d ∈ Finset.Ioc s N,
            (1 / (d : ℝ) ^ 2) * (∑ k ∈ Finset.Ioc (N / d) N, (1 : ℝ) / (k : ℝ) ^ 2) ≤
            (1 / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6) := fun d _ =>
          mul_le_mul_of_nonneg_left
            ((hzeta.summable.sum_le_tsum (Finset.Ioc (N / d) N) (fun _ _ => by positivity)).trans_eq
              hzeta.tsum_eq) (by positivity)
        refine (Finset.sum_le_sum hle2).trans ?_
        rw [← Finset.sum_mul]
        calc
          (∑ d ∈ Finset.Ioc s N, (1 : ℝ) / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6)
              ≤ (1 / (s : ℝ)) * (Real.pi ^ 2 / 6) :=
                mul_le_mul_of_nonneg_right (sum_inv_sq_Ioc_le s N hs1) (by positivity)
          _ = (Real.pi ^ 2 / 6) / (s : ℝ) := by ring
      have hsum_pi : (Real.pi ^ 2 / 6) / (s : ℝ) + (Real.pi ^ 2 / 6) / (s : ℝ) =
          (Real.pi ^ 2 / 3) / (s : ℝ) := by ring
      linarith
    -- Pass to the limit `N → ∞`: both finite sums converge to their `tsum`s!
    have ht1 : Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        atTop (nhds (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) := by
      have h0 := hsumm_mu.hasSum.tendsto_sum_nat
      have hshift : Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (N + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
          atTop (nhds (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) :=
        h0.comp (tendsto_add_atTop_nat 1)
      refine hshift.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp
    have ht2 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
        atTop (nhds (∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2)) := by
      rw [hzeta.tsum_eq]
      have h0 := hzeta.tendsto_sum_nat
      have hshift : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2)
          atTop (nhds (Real.pi ^ 2 / 6)) :=
        h0.comp (tendsto_add_atTop_nat 1)
      refine hshift.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp
    have ht_prod := (ht1.mul ht2).sub_const 1
    have ht_zero : Tendsto (fun N : ℕ => (Real.pi ^ 2 / 3) / ((Nat.sqrt N : ℕ) : ℝ)) atTop (nhds 0) := by
      have hsqrt_top : Tendsto (fun N : ℕ => ((Nat.sqrt N : ℕ) : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨(Nat.ceil (max b 0)) ^ 2, fun N hN => ?_⟩
        have hle : Nat.ceil (max b 0) ≤ Nat.sqrt N := Nat.le_sqrt'.mpr hN
        calc
          b ≤ max b 0 := le_max_left _ _
          _ ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
          _ ≤ ((Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast hle
      simpa using tendsto_const_nhds.div_atTop hsqrt_top
    have hlim0 : Tendsto (fun N : ℕ =>
        (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) - 1) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ ht_zero
      filter_upwards [eventually_ge_atTop 4] with N hN
      simpa only [Real.norm_eq_abs] using hprod_sum N hN
    exact sub_eq_zero.mp (tendsto_nhds_unique ht_prod hlim0)
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := div_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by norm_num)
  have htsum : (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
    field_simp [hpi] at hmul ⊢; linarith
  exact htsum ▸ hsumm_mu.hasSum

/-- Tail of `∑' d, μ(d) / d^2` beyond `N >= 1` is bounded by `1 / N`. -/
theorem abs_sum_moebius_div_sq_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
      6 / Real.pi ^ 2| ≤ 1 / (N : ℝ) := by
  have hhas := hasSum_moebius_div_sq
  have hlim : Tendsto (fun M : ℕ =>
      |(∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
        ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|)
      atTop (nhds |(∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
        6 / Real.pi ^ 2|) := by
    have h0 := hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have htM : Tendsto (fun M : ℕ => ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
        atTop (nhds (6 / Real.pi ^ 2)) := by
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      dsimp only [Function.comp_def]
      have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      simp
    exact (tendsto_const_nhds.sub htM).abs
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop N] with M hMN
  have hunion : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Ioc N M := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Ioc N M) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  rw [hunion, Finset.sum_union hdisj, sub_add_eq_sub_sub, sub_self, zero_sub, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => ?_).trans (sum_inv_sq_Ioc_le N M hN)
  rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) (sq_nonneg _)

/-- Elementary squarefree asymptotic `|SF(x) - (6/pi^2) x| <= 4 * sqrt x` for all `x >= 1`. -/
theorem squarefreeCountIcc_asymp (x : ℕ) (hx : 1 ≤ x) :
    |(squarefreeCountIcc x : ℝ) - (6 / Real.pi ^ 2) * (x : ℝ)| ≤ 4 * Real.sqrt (x : ℝ) := by
  let s := Nat.sqrt x
  have hs1 : 1 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hsf_eq : (squarefreeCountIcc x : ℝ) =
      ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ) := by
    have h1 : (squarefreeCountIcc x : ℝ) =
        ∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℝ) ^ 2) := by
      unfold squarefreeCountIcc
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
      split_ifs <;> simp
    rw [h1]
    have h2 : ∀ n ∈ Finset.Icc 1 x,
        ((ArithmeticFunction.moebius n : ℝ) ^ 2) =
          ∑ d ∈ Finset.Icc 1 s, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnle : n ≤ x := (Finset.mem_Icc.mp hn).2
      have hsq := SquarefreeMobiusSieve.moebius_sq_eq_sum_sqrt hn0
      have hcast : ((ArithmeticFunction.moebius n : ℝ) ^ 2) =
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt n), if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) hsq
        simpa [Int.cast_sum, apply_ite (Int.cast : ℤ → ℝ)] using this
      rw [hcast]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sqrt_le_sqrt hnle)) fun d hd hnot => ?_
      have hd_gt : Nat.sqrt n < d := by
        simp only [Finset.mem_Icc] at hd hnot; omega
      have hndvd : ¬ d ^ 2 ∣ n := by
        intro hdvd
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        have := Nat.lt_succ_sqrt n
        nlinarith
      simp [hndvd]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hd2_pos : 0 < d ^ 2 := pow_pos hd1 2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Finset.Icc 1 x).filter (fun n => d ^ 2 ∣ n)).card = x / d ^ 2 := by
      have hbij : (Finset.Icc 1 (x / d ^ 2)).image (fun k => k * d ^ 2) =
          (Finset.Icc 1 x).filter (fun n => d ^ 2 ∣ n) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hk1 hd2_pos, (Nat.mul_le_mul_right _ hk2).trans (Nat.div_mul_le_self x _)⟩,
            dvd_mul_left _ _⟩
        · rintro ⟨⟨hn1, hnx⟩, k, rfl⟩
          refine ⟨k, ⟨?_, ?_⟩, mul_comm _ _⟩
          · by_contra hk0
            have hkz : k = 0 := by omega
            rw [hkz, mul_zero] at hn1
            omega
          · exact (Nat.le_div_iff_mul_le hd2_pos).mpr (by rwa [mul_comm])
      rw [← hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hd2_pos h)]
      simp [Nat.card_Icc]
    exact_mod_cast hcard
  rw [hsf_eq]
  have hsplit : (∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ)) -
      (6 / Real.pi ^ 2) * (x : ℝ) =
      (∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) *
        (((x / d ^ 2 : ℕ) : ℝ) - (x : ℝ) / (d : ℝ) ^ 2)) +
      (x : ℝ) * ((∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
        6 / Real.pi ^ 2) := by
    rw [mul_sub, Finset.mul_sum]
    have hrew : ∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) *
          (((x / d ^ 2 : ℕ) : ℝ) - (x : ℝ) / (d : ℝ) ^ 2) =
        (∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ)) -
        ∑ d ∈ Finset.Icc 1 s, (x : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) *
        (((x / d ^ 2 : ℕ) : ℝ) - (x : ℝ) / (d : ℝ) ^ 2)| ≤ (s : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ d ∈ Finset.Icc 1 s, |(ArithmeticFunction.moebius d : ℝ) *
          (((x / d ^ 2 : ℕ) : ℝ) - (x : ℝ) / (d : ℝ) ^ 2)|
          ≤ ∑ _d ∈ Finset.Icc 1 s, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 := (Finset.mem_Icc.mp hd).1
            have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by exact_mod_cast pow_pos hd1 2
            rw [abs_mul]
            have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have hfrac : |((x / d ^ 2 : ℕ) : ℝ) - (x : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
              have hfl : ((x / d ^ 2 : ℕ) : ℝ) = (⌊(x : ℝ) / (d : ℝ) ^ 2⌋₊ : ℝ) := by
                congr 1; exact_mod_cast (Nat.floor_div_eq_div x (d ^ 2)).symm
              rw [hfl]
              have hle := Nat.floor_le (div_nonneg (Nat.cast_nonneg x) hd2_pos.le)
              have hlt := Nat.lt_floor_add_one ((x : ℝ) / (d : ℝ) ^ 2)
              rw [abs_le]; constructor <;> linarith
            calc
              |(ArithmeticFunction.moebius d : ℝ)| * |((x / d ^ 2 : ℕ) : ℝ) - (x : ℝ) / (d : ℝ) ^ 2|
                  ≤ 1 * 1 := mul_le_mul hmu hfrac (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = (s : ℝ) := by simp [Nat.card_Icc]
  have hs_le : (s : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' x)
  have h2 : |(x : ℝ) * ((∑ d ∈ Finset.Icc 1 s, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
      6 / Real.pi ^ 2)| ≤ 2 * Real.sqrt (x : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_moebius_div_sq_sub_le s hs1) (Nat.cast_nonneg x)).trans ?_
    have hsqrt_le : Real.sqrt (x : ℝ) ≤ 2 * (s : ℝ) := by
      have hlt : (x : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' x
      have h1 : Real.sqrt (x : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg (s + 1))]
        exact Real.sqrt_le_sqrt hlt.le
      have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      push_cast at h1; linarith
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    rw [mul_one_div, div_le_iff₀ hs_pos]
    calc
      (x : ℝ) = Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg x)).symm
      _ ≤ Real.sqrt (x : ℝ) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (x : ℝ) * (s : ℝ) := by ring
  linarith

/-! ## Section 2: Theorem Q* (Sufficiency of `|A ∩ [1, x]| <= c (log x)^2` for Property Q) -/

/-- CRT level of distribution for sieving an interval progression
    `Ω = {n ∈ [n₁, m] : n ≡ b_base (mod M_base)}` by arbitrary finite sets of forbidden
    classes `F p ⊆ ZMod (p^2)` at distinct primes `p ∈ T` coprime to `M_base`. -/
theorem crt_level_of_distribution
    (n₁ m M_base : ℕ) [NeZero M_base] (b_base : ZMod M_base) (hn₁m : n₁ ≤ m + 1)
    (T : Finset ℕ) (hT_prime : ∀ p ∈ T, p.Prime)
    (hT_cop : ∀ p ∈ T, Nat.Coprime M_base p)
    (F : ∀ p : ℕ, Finset (ZMod (p ^ 2))) :
    let Ω := (Finset.Icc n₁ m).filter (fun n : ℕ => (n : ZMod M_base) = b_base)
    let D : ℕ → Finset ℕ := fun n => T.filter (fun p => (n : ZMod (p ^ 2)) ∈ F p)
    |((Ω.filter (fun n => T ⊆ D n)).card : ℝ) -
        (((m : ℝ) + 1 - (n₁ : ℝ)) / (M_base : ℝ)) *
          ∏ p ∈ T, (((F p).card : ℝ) / (p : ℝ) ^ 2)| ≤
      ∏ p ∈ T, ((F p).card : ℝ) := by
  dsimp only
  let Ω := (Finset.Icc n₁ m).filter (fun n : ℕ => (n : ZMod M_base) = b_base)
  let D : ℕ → Finset ℕ := fun n => T.filter (fun p => (n : ZMod (p ^ 2)) ∈ F p)
  let S := Ω.filter (fun n => T ⊆ D n)
  let Pi := T.pi F
  have hmaps : ∀ n ∈ S, (fun (p : ℕ) (_ : p ∈ T) => (n : ZMod (p ^ 2))) ∈ Pi := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    have hsub := (Finset.mem_filter.mp hn).2
    exact (Finset.mem_filter.mp (hsub hp)).2
  have hcard_eq : (S.card : ℝ) =
      ∑ r ∈ Pi, ((S.filter (fun n => (fun (p : ℕ) (_ : p ∈ T) => (n : ZMod (p ^ 2))) = r)).card : ℝ) := by
    have h1 := Finset.sum_fiberwise_of_maps_to (g := fun (n : ℕ) => (fun (p : ℕ) (_ : p ∈ T) => (n : ZMod (p ^ 2))))
      (f := fun _ => (1 : ℝ)) (s := S) (t := Pi) hmaps
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1.symm
  have hPi_card : (Pi.card : ℝ) = ∏ p ∈ T, ((F p).card : ℝ) := by
    rw [Finset.card_pi, Nat.cast_prod]
  have hM_pos : 0 < M_base := Nat.pos_of_ne_zero (NeZero.ne M_base)
  have hT_sq_pos : ∀ p ∈ T, 0 < p ^ 2 := fun p hp => pow_pos (hT_prime p hp).pos 2
  have hT_cop_pair : (T : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p => p ^ 2)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (hT_prime p hp) (hT_prime q hq)).mpr hpq).pow 2 2
  have hM_cop_prod : Nat.Coprime M_base (∏ p ∈ T, p ^ 2) :=
    Nat.Coprime.prod_right fun p hp => (hT_cop p hp).pow_right 2
  have hfiber : ∀ r ∈ Pi,
      |((S.filter (fun n => (fun (p : ℕ) (_ : p ∈ T) => (n : ZMod (p ^ 2))) = r)).card : ℝ) -
        ((m : ℝ) + 1 - (n₁ : ℝ)) / ((M_base : ℝ) * ∏ p ∈ T, (p : ℝ) ^ 2)| ≤ 1 := by
    intro r hr
    let r_full : ∀ p : ℕ, ZMod (p ^ 2) := fun p => if hp : p ∈ T then r p hp else 0
    obtain ⟨R_T, hRT⟩ := exists_zmod_crt_finset T (fun p => p ^ 2) hT_sq_pos hT_cop_pair r_full
    let e := ZMod.chineseRemainder hM_cop_prod
    let R_all : ZMod (M_base * ∏ p ∈ T, p ^ 2) := e.symm (b_base, R_T)
    have hprod_pos : 0 < M_base * ∏ p ∈ T, p ^ 2 :=
      Nat.mul_pos hM_pos (Finset.prod_pos hT_sq_pos)
    have : NeZero (M_base * ∏ p ∈ T, p ^ 2) := ⟨hprod_pos.ne'⟩
    have hfilt_eq : S.filter (fun n => (fun (p : ℕ) (_ : p ∈ T) => (n : ZMod (p ^ 2))) = r) =
        (Finset.Icc n₁ m).filter (fun n : ℕ => (n : ZMod (M_base * ∏ p ∈ T, p ^ 2)) = R_all) := by
      ext n
      simp only [S, Ω, D, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨hnI, hnb⟩, _⟩, hnr⟩
        refine ⟨hnI, ?_⟩
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        rw [map_natCast]
        apply Prod.ext
        · exact hnb
        · change (n : ZMod (∏ p ∈ T, p ^ 2)) = R_T
          rw [← hRT]
          intro p hp
          simp only [r_full, dite_eq_left hp]
          exact congrFun (congrFun hnr p) hp
      · rintro ⟨hnI, hnR⟩
        have heq := congrArg e hnR
        rw [RingEquiv.apply_symm_apply, map_natCast] at heq
        have hnb : (n : ZMod M_base) = b_base := congrArg Prod.fst heq
        have hnT : (n : ZMod (∏ p ∈ T, p ^ 2)) = R_T := congrArg Prod.snd heq
        have hn_each : ∀ p (hp : p ∈ T), (n : ZMod (p ^ 2)) = r p hp := by
          intro p hp
          have := (hRT n).mpr hnT p hp
          simpa only [r_full, dite_eq_left hp] using this
        refine ⟨⟨⟨hnI, hnb⟩, ?_⟩, funext fun p => funext fun hp => hn_each p hp⟩
        intro p hp
        refine Finset.mem_filter.mpr ⟨hp, ?_⟩
        rw [hn_each p hp]
        exact (Finset.mem_pi.mp hr) p hp
    rw [hfilt_eq]
    have hbd := card_Icc_filter_zmod_sub_le_one (M_base * ∏ p ∈ T, p ^ 2) R_all n₁ m hn₁m
    have hcast_prod : ((M_base * ∏ p ∈ T, p ^ 2 : ℕ) : ℝ) = (M_base : ℝ) * ∏ p ∈ T, (p : ℝ) ^ 2 := by
      simp [Nat.cast_mul, Nat.cast_prod]
    rwa [hcast_prod] at hbd
  have hmain_eq : (((m : ℝ) + 1 - (n₁ : ℝ)) / (M_base : ℝ)) *
        ∏ p ∈ T, (((F p).card : ℝ) / (p : ℝ) ^ 2) =
      ∑ _r ∈ Pi, ((m : ℝ) + 1 - (n₁ : ℝ)) / ((M_base : ℝ) * ∏ p ∈ T, (p : ℝ) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, hPi_card, Finset.prod_div_distrib]
    ring
  rw [hcard_eq, hmain_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ r ∈ Pi, |((S.filter (fun n => (fun (p : ℕ) (_ : p ∈ T) => (n : ZMod (p ^ 2))) = r)).card : ℝ) -
        ((m : ℝ) + 1 - (n₁ : ℝ)) / ((M_base : ℝ) * ∏ p ∈ T, (p : ℝ) ^ 2)|
        ≤ ∑ _r ∈ Pi, (1 : ℝ) := Finset.sum_le_sum hfiber
    _ = (Pi.card : ℝ) := by simp
    _ = ∏ p ∈ T, ((F p).card : ℝ) := hPi_card

/-- Helper: `log x <= 2 * sqrt x` for all `x > 0`. -/
private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]; push_cast; ring
  linarith

/-- Helper: `Real.exp 12 <= 2000000`. -/
private theorem exp_twelve_le : Real.exp 12 ≤ 2000000 := by
  have h1 : Real.exp 12 = (Real.exp 1) ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc
    (Real.exp 1) ^ 12 ≤ (3 : ℝ) ^ 12 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 12
    _ ≤ 2000000 := by norm_num

/-- Helper: `L ^ 2 <= exp y` whenever `2 * log L <= y` and `0 < L`. -/
private lemma sq_le_exp_of_two_log_le {L y : ℝ} (hL : 0 < L) (hy : 2 * Real.log L ≤ y) :
    L ^ 2 ≤ Real.exp y := by
  have h1 : L ^ 2 = Real.exp (2 * Real.log L) := by
    rw [show (2 : ℝ) * Real.log L = ((2 : ℕ) : ℝ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hL]
  rw [h1]
  exact Real.exp_le_exp.mpr hy

/-- Helper: `L <= exp (L / 20)` for `2000000 <= L`. -/
private lemma le_exp_div_twenty {L : ℝ} (hL : 2000000 ≤ L) : L ≤ Real.exp (L / 20) := by
  have hexp2 := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ L / 20) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp2
  have hL20 : L ≤ (L / 20) ^ 2 / 2 := by nlinarith only [hL]
  linarith only [hL20, hexp2, hL]

/-- Helper: single-prime `(p, c)` relative Brun upper bound for Step 2 of Theorem Q*. -/
private lemma qstar_step2_fiber_bound
    (n₁ x W z z₂ j R : ℕ) [NeZero W] (b_W : ZMod W)
    (hn₁m : n₁ ≤ x + 1) (hW_pos : 0 < W)
    (hW_cop_gt : ∀ p : ℕ, p.Prime → z < p → Nat.Coprime W p)
    (hz_le_z2 : z ≤ z₂)
    (F : ∀ p : ℕ, Finset (ZMod (p ^ 2)))
    (hF_le : ∀ p : ℕ, (F p).card ≤ j)
    (X_main κ prodP r_err : ℝ)
    (hX_eq : X_main = ((x : ℝ) + 1 - (n₁ : ℝ)) / (W : ℝ))
    (hX_pos : 0 < X_main) (hr_err_nn : 0 ≤ r_err)
    (hr_err_eq : r_err = ((max j 1 : ℕ) : ℝ) ^ (R + 1))
    (hG_le : ∑ q ∈ (Finset.Ioc z z₂).filter Nat.Prime, (((F q).card : ℝ) / (q : ℝ) ^ 2) ≤ κ)
    (hGR : 8 * κ ≤ (R : ℝ) + 1)
    (hprodP : prodP = ∏ q ∈ (Finset.Ioc z z₂).filter Nat.Prime, (1 - ((F q).card : ℝ) / (q : ℝ) ^ 2))
    (htrunc : 3 * (1 / 2 : ℝ) ^ (R + 1) ≤ (1 / 8 : ℝ) * prodP)
    (p : ℕ) (hp_prime : p.Prime) (hp_gt : z₂ < p) (c : ZMod (p ^ 2)) :
    let P_mid := (Finset.Ioc z z₂).filter Nat.Prime
    let D_mid : ℕ → Finset ℕ := fun n => P_mid.filter (fun q => (n : ZMod (q ^ 2)) ∈ F q)
    let Nset := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
    let S₁ := Nset.filter (fun n => D_mid n = ∅)
    ((S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤
      (9 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP + r_err * ((P_mid.card : ℝ) + 1) ^ (R + 1) := by
  dsimp only
  let P_mid := (Finset.Ioc z z₂).filter Nat.Prime
  let D_mid : ℕ → Finset ℕ := fun n => P_mid.filter (fun q => (n : ZMod (q ^ 2)) ∈ F q)
  let Nset := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
  let S₁ := Nset.filter (fun n => D_mid n = ∅)
  let g : ℕ → ℝ := fun q => ((F q).card : ℝ) / (q : ℝ) ^ 2
  have hWp_cop : Nat.Coprime W (p ^ 2) := (hW_cop_gt p hp_prime (by omega)).pow_right 2
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  have : NeZero (W * p ^ 2) := ⟨mul_ne_zero hW_pos.ne' (pow_ne_zero 2 hp_prime.ne_zero)⟩
  let e := ZMod.chineseRemainder hWp_cop
  let b_Wp : ZMod (W * p ^ 2) := e.symm (b_W, c)
  let Ωp := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod (W * p ^ 2)) = b_Wp)
  have hΩp_eq : S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c) = Ωp.filter (fun n => D_mid n = ∅) := by
    ext n
    simp only [S₁, Nset, Ωp, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hnI, hnb⟩, hD0⟩, hnc⟩
      refine ⟨⟨hnI, ?_⟩, hD0⟩
      apply e.injective
      rw [RingEquiv.apply_symm_apply, map_natCast]
      exact Prod.ext hnb hnc
    · rintro ⟨⟨hnI, hnWp⟩, hD0⟩
      have heq := congrArg e hnWp
      rw [RingEquiv.apply_symm_apply, map_natCast] at heq
      exact ⟨⟨⟨hnI, congrArg Prod.fst heq⟩, hD0⟩, congrArg Prod.snd heq⟩
  rw [hΩp_eq]
  have hlevel_p : ∀ T : Finset ℕ, T ⊆ P_mid → T.card ≤ R + 1 →
      |(∑ n ∈ Ωp.filter (fun n => T ⊆ D_mid n), (1 : ℝ)) - (X_main / (p : ℝ) ^ 2) * ∏ q ∈ T, g q| ≤ r_err := by
    intro T hT hTcard
    have hT_prime : ∀ q ∈ T, q.Prime := fun q hq => (Finset.mem_filter.mp (hT hq)).2
    have hT_cop : ∀ q ∈ T, Nat.Coprime (W * p ^ 2) q := by
      intro q hq
      have hq_mem := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hT hq)).1
      have hW_q : Nat.Coprime W q := hW_cop_gt q (hT_prime q hq) hq_mem.1
      have hp_q : Nat.Coprime (p ^ 2) q :=
        ((Nat.coprime_primes hp_prime (hT_prime q hq)).mpr (by omega)).pow_left 2
      exact hW_q.mul_left hp_q
    have hfilt_eq : Ωp.filter (fun n => T ⊆ D_mid n) =
        Ωp.filter (fun n => T ⊆ T.filter (fun q => (n : ZMod (q ^ 2)) ∈ F q)) := by
      ext n
      simp only [Finset.mem_filter, D_mid]
      refine and_congr_right fun _ => ⟨fun h q hq => Finset.mem_filter.mpr ⟨hq, (Finset.mem_filter.mp (h hq)).2⟩,
        fun h q hq => Finset.mem_filter.mpr ⟨hT hq, (Finset.mem_filter.mp (h hq)).2⟩⟩
    rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbd := crt_level_of_distribution n₁ x (W * p ^ 2) b_Wp hn₁m T hT_prime hT_cop F
    have hXeq : ((x : ℝ) + 1 - (n₁ : ℝ)) / ((W * p ^ 2 : ℕ) : ℝ) = X_main / (p : ℝ) ^ 2 := by
      rw [hX_eq]; push_cast; ring
    rw [hXeq] at hbd
    refine hbd.trans ?_
    rw [hr_err_eq]
    have hprod_le : ∏ q ∈ T, ((F q).card : ℝ) ≤ ((max j 1 : ℕ) : ℝ) ^ T.card := by
      calc
        ∏ q ∈ T, ((F q).card : ℝ) ≤ ∏ _q ∈ T, ((max j 1 : ℕ) : ℝ) := by
          gcongr with q _
          exact_mod_cast (hF_le q).trans (le_max_left j 1)
        _ = ((max j 1 : ℕ) : ℝ) ^ T.card := by rw [Finset.prod_const]
    exact hprod_le.trans (pow_le_pow_right₀ (by exact_mod_cast le_max_right j 1) hTcard)
  have hbrun := BrunPureSieve.brun_pure_sieve_half_pow Ωp (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    P_mid D_mid (fun _ _ => Finset.filter_subset _ _) g (fun _ _ => by positivity)
    (X_main / (p : ℝ) ^ 2) (by positivity) R r_err hr_err_nn hlevel_p κ hG_le hGR
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hbrun
  rw [← hprodP] at hbrun
  have hhi := (abs_le.mp hbrun).2
  have h3 : 3 * (X_main / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (R + 1) ≤ (1 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP := by
    have := mul_le_mul_of_nonneg_left htrunc (by positivity : 0 ≤ X_main / (p : ℝ) ^ 2)
    linarith
  linarith

/-- Helper: single-prime `(p, c)` trivial progression bound for Step 3 of Theorem Q*. -/
private lemma qstar_step3_fiber_bound
    (n₁ x W : ℕ) [NeZero W] (b_W : ZMod W) (hn₁m : n₁ ≤ x + 1) (hW_pos : 0 < W)
    (X_main : ℝ) (hX_eq : X_main = ((x : ℝ) + 1 - (n₁ : ℝ)) / (W : ℝ))
    (p : ℕ) (hp_prime : p.Prime) (hWp_cop : Nat.Coprime W (p ^ 2)) (c : ZMod (p ^ 2)) :
    let Nset := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
    ((Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤ X_main / (p : ℝ) ^ 2 + 1 := by
  dsimp only
  let Nset := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  have : NeZero (W * p ^ 2) := ⟨mul_ne_zero hW_pos.ne' (pow_ne_zero 2 hp_prime.ne_zero)⟩
  let e := ZMod.chineseRemainder hWp_cop
  let b_Wp : ZMod (W * p ^ 2) := e.symm (b_W, c)
  have hfilt : Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c) =
      (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod (W * p ^ 2)) = b_Wp) := by
    ext n
    simp only [Nset, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hnI, hnb⟩, hnc⟩
      refine ⟨hnI, ?_⟩
      apply e.injective
      rw [RingEquiv.apply_symm_apply, map_natCast]
      exact Prod.ext hnb hnc
    · rintro ⟨hnI, hnWp⟩
      have heq := congrArg e hnWp
      rw [RingEquiv.apply_symm_apply, map_natCast] at heq
      exact ⟨⟨hnI, congrArg Prod.fst heq⟩, congrArg Prod.snd heq⟩
  rw [hfilt]
  have hbd := (abs_le.mp (card_Icc_filter_zmod_sub_le_one (W * p ^ 2) b_Wp n₁ x hn₁m)).2
  have hXeq : ((x : ℝ) + 1 - (n₁ : ℝ)) / ((W * p ^ 2 : ℕ) : ℝ) = X_main / (p : ℝ) ^ 2 := by
    rw [hX_eq]; push_cast; ring
  linarith

/-- Step 3 total bad count for Theorem Q\*: union bound on primes `p ∈ (z₃, sqrt(2x)]`. -/
private lemma qstar_step3_total_bound (n₁ x W z z₃ j : ℕ) (b_W : ZMod W)
    (P_small : Finset ℕ) (F : (p : ℕ) → Finset (ZMod (p ^ 2)))
    (X_main prodP : ℝ)
    (hn₁m : n₁ ≤ x + 1) (hW_pos : 0 < W) (hx_pos : (0 : ℝ) < (x : ℝ))
    (hL_ge : (2000000 : ℝ) ≤ Real.log (x : ℝ))
    (hLlog_le : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) / 700)
    (hz_le_z3 : z ≤ z₃) (hz3_eq : z₃ = ⌊Real.exp (Real.log (x : ℝ) / 20)⌋₊)
    (hW_eq : W = ∏ q ∈ P_small, q ^ 2)
    (hPsm : ∀ q ∈ P_small, q.Prime ∧ q ≤ z)
    (hjR : (j : ℝ) ≤ (1 / 100000000 : ℝ) * (Real.log (x : ℝ)) ^ 2)
    (hF_le : ∀ p, (F p).card ≤ j)
    (hX_eq : X_main = ((x : ℝ) + 1 - (n₁ : ℝ)) / (W : ℝ))
    (hX_pos : 0 < X_main)
    (hP_exp : Real.exp (-Real.log (x : ℝ) / 10000) ≤ prodP) :
    let L : ℝ := Real.log (x : ℝ)
    let Nset := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
    let P_large := (Finset.Ioc z₃ (Nat.sqrt (2 * x))).filter Nat.Prime
    let Bad₃ := Nset.filter (fun n => ∃ p ∈ P_large, (n : ZMod (p ^ 2)) ∈ F p)
    (Bad₃.card : ℝ) ≤ (1 / 8 : ℝ) * X_main * prodP + Real.exp (L * (3 / 5)) := by
  dsimp only
  let L : ℝ := Real.log (x : ℝ)
  let Nset := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
  let P_large := (Finset.Ioc z₃ (Nat.sqrt (2 * x))).filter Nat.Prime
  let Bad₃ := Nset.filter (fun n => ∃ p ∈ P_large, (n : ZMod (p ^ 2)) ∈ F p)
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have : NeZero W := ⟨hW_pos.ne'⟩
  have hsub : Bad₃ ⊆ P_large.biUnion (fun p => (F p).biUnion (fun c =>
      Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c))) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, hp, hnp⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨(n : ZMod (p ^ 2)), hnp,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, rfl⟩⟩⟩
  have hcard_bi : (Bad₃.card : ℝ) ≤
      ∑ p ∈ P_large, ∑ c ∈ F p, ((Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) := by
    have h1 : Bad₃.card ≤ ∑ p ∈ P_large, ∑ c ∈ F p, (Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  have heach : ∀ p ∈ P_large, ∀ c ∈ F p,
      ((Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤ X_main / (p : ℝ) ^ 2 + 1 := by
    intro p hp c _
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_gt : z₃ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hWp_cop : Nat.Coprime W (p ^ 2) := by
      rw [hW_eq]
      refine (Nat.Coprime.prod_left fun q hq => ?_).pow_right 2
      have hq_info := hPsm q hq
      exact ((Nat.coprime_primes hq_info.1 hp_prime).mpr (by omega)).pow_left 2
    exact qstar_step3_fiber_bound n₁ x W b_W hn₁m hW_pos X_main hX_eq p hp_prime hWp_cop c
  refine hcard_bi.trans ?_
  have hsum_le : ∑ p ∈ P_large, ∑ c ∈ F p, ((Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤
      X_main * ((j : ℝ) * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ) ^ 2) + (j : ℝ) * (P_large.card : ℝ) := by
    calc
      ∑ p ∈ P_large, ∑ c ∈ F p, ((Nset.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ)
          ≤ ∑ p ∈ P_large, ∑ _c ∈ F p, (X_main / (p : ℝ) ^ 2 + 1) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun c hc => heach p hp c hc
      _ = ∑ p ∈ P_large, ((F p).card : ℝ) * (X_main / (p : ℝ) ^ 2 + 1) := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_large, (j : ℝ) * (X_main / (p : ℝ) ^ 2 + 1) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast hF_le p) (add_nonneg (div_nonneg hX_pos.le (sq_nonneg _)) zero_le_one)
      _ = X_main * ((j : ℝ) * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ) ^ 2) + (j : ℝ) * (P_large.card : ℝ) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
            exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by ring) (by ring)
  refine hsum_le.trans ?_
  have hz3_ge_half : Real.exp (L / 20) / 2 ≤ (z₃ : ℝ) := by
    have h1 : (2 : ℝ) ≤ Real.exp (L / 20) := by linarith [Real.add_one_le_exp (L / 20)]
    have hlt := Nat.lt_floor_add_one (Real.exp (L / 20))
    rw [hz3_eq]; dsimp only [L] at h1 ⊢; linarith
  have hz3_ge2 : 2 ≤ z₃ := by
    have h1 : (2 : ℝ) ≤ (z₃ : ℝ) := by
      have h2 : (4 : ℝ) ≤ Real.exp (L / 20) := by linarith [Real.add_one_le_exp (L / 20)]
      linarith
    exact_mod_cast h1
  have hlogz3 : (1 : ℝ) ≤ Real.log (z₃ : ℝ) := by
    have h1 : Real.exp 1 ≤ (z₃ : ℝ) := by
      have h2 : (6 : ℝ) ≤ Real.exp (L / 20) := by linarith [Real.add_one_le_exp (L / 20)]
      linarith [Real.exp_one_lt_three]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have htermA : X_main * ((j : ℝ) * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ) ^ 2) ≤ (1 / 8 : ℝ) * X_main * prodP := by
    have hj_tail : (j : ℝ) * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * prodP := by
      have hj_exp : (j : ℝ) ≤ Real.exp (L / 100) := by
        have h1 : (j : ℝ) ≤ L ^ 2 := by dsimp only [L]; nlinarith only [hjR, hL_ge]
        exact h1.trans (sq_le_exp_of_two_log_le hL_pos (by dsimp only [L]; linarith only [hLlog_le, hL_ge]))
      calc
        (j : ℝ) * ∑ p ∈ P_large, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ Real.exp (L / 100) * (3 / ((z₃ : ℝ) * Real.log (z₃ : ℝ))) :=
              mul_le_mul hj_exp (sum_prime_inv_sq_Ioc_le z₃ (Nat.sqrt (2 * x)) hz3_ge2)
                (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
        _ ≤ Real.exp (L / 100) * (3 / ((Real.exp (L / 20) / 2) * 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul hz3_ge_half hlogz3 zero_le_one (by positivity))
        _ = 6 * Real.exp (L / 100 - L / 20) := by rw [Real.exp_sub]; ring
        _ ≤ (1 / 8 : ℝ) * Real.exp (-L / 10000) := by
              have h48 : (48 : ℝ) ≤ Real.exp (L / 20 - L / 100 - L / 10000) := by
                linarith [Real.add_one_le_exp (L / 20 - L / 100 - L / 10000)]
              have heq : Real.exp (L / 100 - L / 20) * Real.exp (L / 20 - L / 100 - L / 10000) =
                  Real.exp (-L / 10000) := by rw [← Real.exp_add]; congr 1; ring
              have hmul := mul_le_mul_of_nonneg_left h48 (Real.exp_pos (L / 100 - L / 20)).le
              linarith
        _ ≤ (1 / 8 : ℝ) * prodP := mul_le_mul_of_nonneg_left hP_exp (by norm_num)
    have := mul_le_mul_of_nonneg_left hj_tail hX_pos.le
    linarith
  have htermB : (j : ℝ) * (P_large.card : ℝ) ≤ Real.exp (L * (3 / 5)) := by
    have hPl : (P_large.card : ℝ) ≤ 2 * Real.exp (L / 2) := by
      have h1 : P_large ⊆ Finset.Icc 1 (Nat.sqrt (2 * x)) := fun p hp => by
        simp only [P_large, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.2.one_le, hp.1.2⟩
      have hc : (P_large.card : ℝ) ≤ Real.sqrt ((2 * x : ℕ) : ℝ) := by
        have h2 : P_large.card ≤ Nat.sqrt (2 * x) := (Finset.card_le_card h1).trans (by simp [Nat.card_Icc])
        refine (Nat.cast_le.mpr h2).trans ?_
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' (2 * x))
      have hsq : Real.sqrt ((2 * x : ℕ) : ℝ) ≤ 2 * Real.exp (L / 2) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.exp (L / 2))]
        apply Real.sqrt_le_sqrt
        have hmul : (2 * Real.exp (L / 2)) ^ 2 = 4 * Real.exp L := by
          rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        rw [hmul, Real.exp_log hx_pos]
        push_cast; linarith
      exact hc.trans hsq
    have hj_exp : (j : ℝ) ≤ Real.exp (L / 20) := by
      have h1 : (j : ℝ) ≤ L ^ 2 := by dsimp only [L]; nlinarith only [hjR, hL_ge]
      exact h1.trans (sq_le_exp_of_two_log_le hL_pos (by dsimp only [L]; linarith only [hLlog_le, hL_ge]))
    have h2exp : (2 : ℝ) ≤ Real.exp (L / 20) := by linarith [Real.add_one_le_exp (L / 20)]
    calc
      (j : ℝ) * (P_large.card : ℝ) ≤ Real.exp (L / 20) * (2 * Real.exp (L / 2)) :=
        mul_le_mul hj_exp hPl (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp (L / 20) * (Real.exp (L / 20) * Real.exp (L / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2exp (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (L * (3 / 5)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linarith

/-- Step 2 total bad count for Theorem Q\*: aggregation over primes `p ∈ (z₂, z₃]`. -/
private lemma qstar_step2_total_bound (S₁ : Finset ℕ) (z₂ z₃ j : ℕ)
    (F : (p : ℕ) → Finset (ZMod (p ^ 2)))
    (L X_main prodP : ℝ)
    (hL_ge : (2000000 : ℝ) ≤ L)
    (hLlog_le : Real.log L ≤ L / 700)
    (hz2_eq : z₂ = ⌊L ^ 3⌋₊) (hz3_eq : z₃ = ⌊Real.exp (L / 20)⌋₊)
    (hjR : (j : ℝ) ≤ (1 / 100000000 : ℝ) * L ^ 2)
    (hF_le : ∀ p, (F p).card ≤ j)
    (hX_pos : 0 < X_main) (hP_nn : 0 ≤ prodP)
    (heach : ∀ p ∈ (Finset.Ioc z₂ z₃).filter Nat.Prime, ∀ c ∈ F p,
      ((S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤
        (9 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP + Real.exp (L / 10)) :
    let P_hi := (Finset.Ioc z₂ z₃).filter Nat.Prime
    let Bad₂ := S₁.filter (fun n => ∃ p ∈ P_hi, (n : ZMod (p ^ 2)) ∈ F p)
    (Bad₂.card : ℝ) ≤ (1 / 8 : ℝ) * X_main * prodP + Real.exp (L / 5) := by
  dsimp only
  let P_hi := (Finset.Ioc z₂ z₃).filter Nat.Prime
  let Bad₂ := S₁.filter (fun n => ∃ p ∈ P_hi, (n : ZMod (p ^ 2)) ∈ F p)
  have hL_pos : 0 < L := by linarith
  have hsub : Bad₂ ⊆ P_hi.biUnion (fun p => (F p).biUnion (fun c =>
      S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c))) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, hp, hnp⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨(n : ZMod (p ^ 2)), hnp,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, rfl⟩⟩⟩
  have hcard_bi : (Bad₂.card : ℝ) ≤
      ∑ p ∈ P_hi, ∑ c ∈ F p, ((S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) := by
    have h1 : Bad₂.card ≤ ∑ p ∈ P_hi, ∑ c ∈ F p, (S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  refine hcard_bi.trans ?_
  have hsum_le : ∑ p ∈ P_hi, ∑ c ∈ F p, ((S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤
      (9 / 8 : ℝ) * X_main * prodP * ((j : ℝ) * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2) +
        (j : ℝ) * (P_hi.card : ℝ) * Real.exp (L / 10) := by
    calc
      ∑ p ∈ P_hi, ∑ c ∈ F p, ((S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ)
          ≤ ∑ p ∈ P_hi, ∑ _c ∈ F p, ((9 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP + Real.exp (L / 10)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun c hc => heach p hp c hc
      _ = ∑ p ∈ P_hi, ((F p).card : ℝ) * ((9 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP + Real.exp (L / 10)) := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P_hi, (j : ℝ) * ((9 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP + Real.exp (L / 10)) := by
            refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right
              (by exact_mod_cast hF_le p) (by positivity)
      _ = (9 / 8 : ℝ) * X_main * prodP * ((j : ℝ) * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2) +
            (j : ℝ) * (P_hi.card : ℝ) * Real.exp (L / 10) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
            exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by ring) (by ring)
  refine hsum_le.trans ?_
  have hz2_ge2 : 2 ≤ z₂ := by
    have : (2 : ℝ) ≤ (z₂ : ℝ) := by
      rw [hz2_eq]
      have := Nat.lt_floor_add_one (L ^ 3)
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge]
      nlinarith only [this, hL_ge, hL2]
    exact_mod_cast this
  have htail_hi : (j : ℝ) * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 9 := by
    have hz2_ge_half : L ^ 3 / 2 ≤ (z₂ : ℝ) := by
      rw [hz2_eq]
      have := Nat.lt_floor_add_one (L ^ 3)
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge]
      nlinarith only [this, hL_ge, hL2]
    have hlogz2 : (1 : ℝ) ≤ Real.log (z₂ : ℝ) := by
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge]
      have h1 : Real.exp 1 ≤ (z₂ : ℝ) := by nlinarith only [hz2_ge_half, hL_ge, hL2, Real.exp_one_lt_three]
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    calc
      (j : ℝ) * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ((1 / 100000000 : ℝ) * L ^ 2) * (3 / ((z₂ : ℝ) * Real.log (z₂ : ℝ))) :=
            mul_le_mul hjR (sum_prime_inv_sq_Ioc_le z₂ z₃ hz2_ge2)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ ((1 / 100000000 : ℝ) * L ^ 2) * (3 / ((L ^ 3 / 2) * 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul hz2_ge_half hlogz2 zero_le_one (by positivity))
      _ = (6 / 100000000 : ℝ) / L := by field_simp [hL_pos.ne']; ring
      _ ≤ 1 / 9 := by rw [div_le_iff₀ hL_pos]; linarith
  have hmain2 : (9 / 8 : ℝ) * X_main * prodP * ((j : ℝ) * ∑ p ∈ P_hi, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      (1 / 8 : ℝ) * X_main * prodP := by
    have := mul_le_mul_of_nonneg_left htail_hi (by positivity : 0 ≤ (9 / 8 : ℝ) * X_main * prodP)
    linarith
  have herr2 : (j : ℝ) * (P_hi.card : ℝ) * Real.exp (L / 10) ≤ Real.exp (L / 5) := by
    have hPcard : (P_hi.card : ℝ) ≤ Real.exp (L / 20) := by
      have h1 : P_hi ⊆ Finset.Icc 1 z₃ := fun p hp => by
        simp only [P_hi, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.2.one_le, hp.1.2⟩
      have hc : P_hi.card ≤ z₃ := (Finset.card_le_card h1).trans (by simp [Nat.card_Icc])
      rw [hz3_eq] at hc
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (Real.exp_pos _).le)
    have hj_exp : (j : ℝ) ≤ Real.exp (L / 20) := by
      have h1 : (j : ℝ) ≤ L ^ 2 := by nlinarith only [hjR, hL_ge]
      exact h1.trans (sq_le_exp_of_two_log_le hL_pos (by linarith only [hLlog_le, hL_ge]))
    calc
      (j : ℝ) * (P_hi.card : ℝ) * Real.exp (L / 10)
          ≤ Real.exp (L / 20) * Real.exp (L / 20) * Real.exp (L / 10) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul hj_exp hPcard (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (L / 5) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linarith

/-- **Theorem Q\*** (sufficiency, counting-function form):
    There exists an absolute constant `c > 0` (explicitly `c = 10^(-8)`) such that if
    `A ⊆ ℕ` is admissible and `|A ∩ [1, x]| <= c (log x)^2` for arbitrarily large `x`,
    then `A` has Property Q. -/
theorem erdos1102_theorem_Q_star :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Set ℕ), IsAdmissible A →
      (∀ X : ℕ, ∃ x : ℕ, X ≤ x ∧ (countIn A x : ℝ) ≤ c * (Real.log (x : ℝ)) ^ 2) →
      HasPropertyQ A := by
  refine ⟨(1 : ℝ) / 200000000, by norm_num, fun A hAdm hsmall => ?_⟩
  -- It suffices to produce, for every `X₀ : ℕ`, a good `n > X₀`!
  rw [HasPropertyQ, Set.infinite_iff_exists_gt]
  intro X₀
  let Xbig : ℕ := max (2 * X₀ + 2) (Nat.ceil (Real.exp 2000000) + 1)
  obtain ⟨x, hx_ge, hj_le⟩ := hsmall Xbig
  have hx_exp : Real.exp 2000000 ≤ (x : ℝ) := by
    have h1 : Nat.ceil (Real.exp 2000000) ≤ x := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  have hx_gt_X0 : 2 * X₀ + 2 ≤ x := by omega
  let L : ℝ := Real.log (x : ℝ)
  have hL_ge : (2000000 : ℝ) ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hLlog_ge : (12 : ℝ) ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 12) (exp_twelve_le.trans hL_ge)
    rwa [Real.log_exp] at this
  have hLlog_pos : 0 < Real.log L := by linarith
  have hLlog_le : Real.log L ≤ L / 700 := by
    have hsq : Real.sqrt L ≤ L / 1400 := by
      have h1400 : (1400 : ℝ) ≤ Real.sqrt L := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1400)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hmul : 1400 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
        mul_le_mul_of_nonneg_right h1400 (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hL_pos.le] at hmul
      linarith
    linarith [log_le_two_sqrt hL_pos]
  let Ax : Finset ℕ := (Finset.Icc 0 x).filter (fun a => a ∈ A)
  let j : ℕ := Ax.card
  have hj_le_count : j ≤ countIn A x + 1 := by
    have hsub : Ax ⊆ insert 0 ((Finset.Icc 1 x).filter (fun a => a ∈ A)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haI, haA⟩
      have hale := (Finset.mem_Icc.mp haI).2
      rw [Finset.mem_insert]
      by_cases h0 : a = 0
      · exact Or.inl h0
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hale⟩, haA⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hjR : (j : ℝ) ≤ (1 / 100000000 : ℝ) * L ^ 2 := by
    have h1 : (j : ℝ) ≤ (countIn A x : ℝ) + 1 := by exact_mod_cast hj_le_count
    nlinarith
  -- Parameters `z`, `z₂`, `z₃`, `W`, `P_small`, `P_mid`, `P_large`.
  let z : ℕ := ⌊L / (16 * Real.log 4)⌋₊
  let z₂ : ℕ := ⌊L ^ 3⌋₊
  let z₃ : ℕ := ⌊Real.exp (L / 20)⌋₊
  have hlog4_ge : (1 : ℝ) ≤ Real.log 4 := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
      have := Real.log_le_log (Real.exp_pos (1 / 2)) h
      rwa [Real.log_exp] at this
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hlog4_le := log_four_le_three_halves
  have hz_ge : L / 32 ≤ (z : ℝ) := by
    have h1 : L / 24 ≤ L / (16 * Real.log 4) :=
      div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
    have hlt := Nat.lt_floor_add_one (L / (16 * Real.log 4))
    linarith
  have hz_le : (z : ℝ) ≤ L / (16 * Real.log 4) := Nat.floor_le (by positivity)
  have hz2_ge : (2 : ℕ) ≤ z := by
    have : (2 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  have hlogz_ge : Real.log L / 2 ≤ Real.log (z : ℝ) := by
    have hsqrt_le : Real.sqrt L ≤ (z : ℝ) := by
      have h32 : (32 : ℝ) ≤ Real.sqrt L := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hmul : 32 * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
        mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hL_pos.le] at hmul
      linarith
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hsqrt_le
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      conv_lhs => rw [← Real.sq_sqrt hL_pos.le]
      rw [Real.log_pow]; push_cast; ring
    linarith
  let P_small : Finset ℕ := (Finset.Icc 1 z).filter Nat.Prime
  let W : ℕ := ∏ p ∈ P_small, p ^ 2
  have hW_pos : 0 < W := Finset.prod_pos fun p hp => pow_pos ((Finset.mem_filter.mp hp).2 : Nat.Prime p).pos 2
  have : NeZero W := ⟨hW_pos.ne'⟩
  have hW_le : (W : ℝ) ≤ Real.exp (L / 8) := by
    refine (prod_primes_sq_le_exp z).trans ?_
    apply Real.exp_le_exp.mpr
    have h1 : 2 * Real.log 4 * (z : ℝ) ≤ 2 * Real.log 4 * (L / (16 * Real.log 4)) :=
      mul_le_mul_of_nonneg_left hz_le (by positivity)
    have h2 : 2 * Real.log 4 * (L / (16 * Real.log 4)) = L / 8 := by
      have hne : Real.log 4 ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  -- By admissibility and CRT, pick `b_W : ZMod W` avoiding `-a` for every `p <= z` and `a ∈ A`!
  have hW_cop : (P_small : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p => p ^ 2)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq).pow 2 2
  choose r_avoid hr_avoid using fun (p : ℕ) (hp : p.Prime) => hAdm p hp
  let b_p : ∀ p : ℕ, ZMod (p ^ 2) := fun p => if hp : p.Prime then -(r_avoid p hp) else 0
  obtain ⟨b_W, hb_W⟩ := exists_zmod_crt_finset P_small (fun p => p ^ 2)
    (fun p hp => pow_pos ((Finset.mem_filter.mp hp).2 : Nat.Prime p).pos 2) hW_cop b_p
  -- Define `𝒩 = {n ∈ (x/2, x] : n ≡ b_W (mod W)}`!
  let n₁ : ℕ := x / 2 + 1
  have hn₁m : n₁ ≤ x + 1 := by omega
  let Nset : Finset ℕ := (Finset.Icc n₁ x).filter (fun n : ℕ => (n : ZMod W) = b_W)
  let X_main : ℝ := ((x : ℝ) + 1 - (n₁ : ℝ)) / (W : ℝ)
  have hlen_ge : (x : ℝ) / 4 ≤ (x : ℝ) + 1 - (n₁ : ℝ) := by
    have h1 : x / 2 ≤ x / 2 := le_rfl
    have h2 : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
    have h3 : (n₁ : ℝ) ≤ (x : ℝ) / 2 + 1 := by
      have : (x / 2 : ℕ) * 2 ≤ x := by omega
      have : ((x / 2 : ℕ) : ℝ) * 2 ≤ (x : ℝ) := by exact_mod_cast this
      dsimp only [n₁]; push_cast; linarith
    have hx4 : (4 : ℝ) ≤ (x : ℝ) := by
      have : (2000000 : ℝ) ≤ (x : ℝ) := by linarith [Real.add_one_le_exp (2000000 : ℝ)]
      linarith
    linarith
  have hX_ge : Real.exp (L * (7 / 8)) / 4 ≤ X_main := by
    have hx_eq : (x : ℝ) = Real.exp L := (Real.exp_log hx_pos).symm
    have h1 : Real.exp L / (4 * Real.exp (L / 8)) ≤ X_main := by
      dsimp only [X_main]
      calc
        Real.exp L / (4 * Real.exp (L / 8)) = (Real.exp L / 4) / Real.exp (L / 8) := by ring
        _ = ((x : ℝ) / 4) / Real.exp (L / 8) := by rw [← hx_eq]
        _ ≤ ((x : ℝ) + 1 - (n₁ : ℝ)) / (W : ℝ) :=
          div_le_div₀ (by linarith) hlen_ge (by exact_mod_cast hW_pos) hW_le
    have h2 : Real.exp L / (4 * Real.exp (L / 8)) = Real.exp (L * (7 / 8)) / 4 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      calc
        Real.exp L * 4 = 4 * Real.exp (L * (7 / 8) + L / 8) := by rw [mul_comm]; congr 2; ring
        _ = 4 * (Real.exp (L * (7 / 8)) * Real.exp (L / 8)) := by rw [Real.exp_add]
        _ = Real.exp (L * (7 / 8)) * (4 * Real.exp (L / 8)) := by ring
    linarith
  have hX_pos : 0 < X_main := lt_of_lt_of_le (by positivity) hX_ge
  -- Sifting sets `F p` and density `g p = |F p| / p^2` on `P_mid = (z, z₂] ∩ Primes`.
  let F : ∀ p : ℕ, Finset (ZMod (p ^ 2)) := fun p => Ax.image (fun a : ℕ => -(a : ZMod (p ^ 2)))
  have hF_le : ∀ p : ℕ, (F p).card ≤ j := fun p => Finset.card_image_le
  let P_mid : Finset ℕ := (Finset.Ioc z z₂).filter Nat.Prime
  let D_mid : ℕ → Finset ℕ := fun n => P_mid.filter (fun p => (n : ZMod (p ^ 2)) ∈ F p)
  let g : ℕ → ℝ := fun p => ((F p).card : ℝ) / (p : ℝ) ^ 2
  have hg_nonneg : ∀ p ∈ P_mid, 0 ≤ g p := fun p _ => by positivity
  have hg_half : ∀ p ∈ P_mid, g p ≤ 1 / 2 := by
    intro p hp
    have hpz : z < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpzR : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpz.le
    have hz_pos : (0 : ℝ) < (z : ℝ) := by linarith
    calc
      g p ≤ (j : ℝ) / (z : ℝ) ^ 2 :=
        div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hF_le p) (sq_pos_of_pos hz_pos)
          (pow_le_pow_left₀ hz_pos.le hpzR 2)
      _ ≤ ((1 / 100000000 : ℝ) * L ^ 2) / (L / 32) ^ 2 :=
        div_le_div₀ (by positivity) hjR (by positivity) (pow_le_pow_left₀ (by positivity) hz_ge 2)
      _ = (1024 / 100000000 : ℝ) := by field_simp [hL_pos.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  -- Bound `κ := ∑_{p ∈ P_mid} g p` and `prodP := ∏_{p ∈ P_mid} (1 - g p)`.
  let κ : ℝ := (192 / 100000000 : ℝ) * L / Real.log L
  have hκ_pos : 0 < κ := by positivity
  have hG_le : ∑ p ∈ P_mid, g p ≤ κ := by
    calc
      ∑ p ∈ P_mid, g p ≤ ∑ p ∈ P_mid, (j : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hF_le p) (sq_nonneg _)
      _ = (j : ℝ) * ∑ p ∈ P_mid, (1 : ℝ) / (p : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 / 100000000 : ℝ) * L ^ 2) * (3 / ((z : ℝ) * Real.log (z : ℝ))) :=
        mul_le_mul hjR (sum_prime_inv_sq_Ioc_le z z₂ hz2_ge)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ ((1 / 100000000 : ℝ) * L ^ 2) * (3 / ((L / 32) * (Real.log L / 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul hz_ge hlogz_ge (by positivity) (by linarith))
      _ = κ := by dsimp only [κ]; field_simp [hL_pos.ne', hLlog_pos.ne']; ring
  let prodP : ℝ := ∏ p ∈ P_mid, (1 - g p)
  have hP_ge : Real.exp (-2 * κ) ≤ prodP := by
    calc
      Real.exp (-2 * κ) ≤ Real.exp (∑ p ∈ P_mid, (-2 * g p)) := by
        apply Real.exp_le_exp.mpr
        rw [← Finset.mul_sum]
        linarith
      _ = ∏ p ∈ P_mid, Real.exp (-2 * g p) := Real.exp_sum P_mid (fun p => -2 * g p)
      _ ≤ ∏ p ∈ P_mid, (1 - g p) := by
          gcongr with p hp
          exact exp_neg_two_mul_le_one_sub (hg_nonneg p hp) (hg_half p hp)
  have hP_exp : Real.exp (-L / 10000) ≤ prodP := by
    refine le_trans ?_ hP_ge
    apply Real.exp_le_exp.mpr
    have h1 : 2 * κ ≤ L / 10000 := by
      dsimp only [κ]
      rw [← mul_div_assoc, div_le_iff₀ hLlog_pos]
      nlinarith only [hL_pos, hLlog_ge]
    linarith
  -- Choose Brun truncation level `R := ⌊8 * κ + 8⌋₊` and bound both error terms!
  let R : ℕ := ⌊8 * κ + 8⌋₊
  have hGR : 8 * κ ≤ (R : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (8 * κ + 8)
    linarith
  have htrunc : 3 * (1 / 2 : ℝ) ^ (R + 1) ≤ (1 / 8 : ℝ) * prodP := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
      have := Real.log_le_log (Real.exp_pos (1 / 2)) h
      rwa [Real.log_exp] at this
    have hhalf_exp : (1 / 2 : ℝ) ^ (R + 1) ≤ Real.exp (-(1 / 2 : ℝ) * ((R + 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hnn : (0 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hlog2, hnn]
    have hR1 : 8 * κ + 7 ≤ ((R + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (8 * κ + 8)
      push_cast; linarith
    have hexp_le : Real.exp (-(1 / 2 : ℝ) * ((R + 1 : ℕ) : ℝ)) ≤ Real.exp (-7 / 2) * Real.exp (-2 * κ) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hR1, hκ_pos]
    have h3exp : 3 * Real.exp (-7 / 2) ≤ 1 / 8 := by
      have h72 : (24 : ℝ) ≤ Real.exp (7 / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 2) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      rw [show (-7 / 2 : ℝ) = -(7 / 2) by ring, Real.exp_neg,
        show (3 : ℝ) * (Real.exp (7 / 2))⁻¹ = 3 / Real.exp (7 / 2) by ring]
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    calc
      3 * (1 / 2 : ℝ) ^ (R + 1) ≤ 3 * Real.exp (-(1 / 2 : ℝ) * ((R + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hhalf_exp (by norm_num)
      _ ≤ 3 * (Real.exp (-7 / 2) * Real.exp (-2 * κ)) :=
        mul_le_mul_of_nonneg_left hexp_le (by norm_num)
      _ = (3 * Real.exp (-7 / 2)) * Real.exp (-2 * κ) := by ring
      _ ≤ (1 / 8 : ℝ) * prodP :=
        mul_le_mul h3exp hP_ge (Real.exp_pos _).le (by norm_num)
  let r_err : ℝ := ((max j 1 : ℕ) : ℝ) ^ (R + 1)
  have hr_err_nn : 0 ≤ r_err := by positivity
  have herr_exp : r_err * ((P_mid.card : ℝ) + 1) ^ (R + 1) ≤ Real.exp (L / 10) := by
    have hj1 : ((max j 1 : ℕ) : ℝ) ≤ L ^ 2 := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by nlinarith only [hjR, hL_ge]) (by nlinarith only [hL_ge])
    have hPcard : (P_mid.card : ℝ) + 1 ≤ L ^ 4 := by
      have hc : P_mid.card ≤ z₂ := by
        have h1 : P_mid ⊆ Finset.Icc 1 z₂ := fun p hp => by
          simp only [P_mid, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.2.one_le, hp.1.2⟩
        exact (Finset.card_le_card h1).trans (by simp [Nat.card_Icc])
      have hcz : (z₂ : ℝ) ≤ L ^ 3 := Nat.floor_le (by positivity)
      have h1 : (P_mid.card : ℝ) ≤ L ^ 3 := (Nat.cast_le.mpr hc).trans hcz
      have hL2 : 2 ≤ L ^ 2 := by nlinarith only [hL_ge]
      have hL3_ge : 2 ≤ L ^ 3 := by nlinarith only [hL_ge, hL2]
      have hL3_mul : L ^ 3 * 2 ≤ L ^ 4 := by
        calc
          L ^ 3 * 2 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left (by linarith only [hL_ge]) (by positivity)
          _ = L ^ 4 := by ring
      have hL3 : L ^ 3 + 1 ≤ L ^ 4 := by linarith only [hL3_ge, hL3_mul]
      linarith only [h1, hL3]
    have hbase : ((max j 1 : ℕ) : ℝ) * ((P_mid.card : ℝ) + 1) ≤ L ^ 6 := by
      calc
        ((max j 1 : ℕ) : ℝ) * ((P_mid.card : ℝ) + 1) ≤ L ^ 2 * L ^ 4 :=
          mul_le_mul hj1 hPcard (by positivity) (by positivity)
        _ = L ^ 6 := by ring
    have hR_up : ((R + 1 : ℕ) : ℝ) ≤ 8 * κ + 9 := by
      have := Nat.floor_le (by positivity : 0 ≤ 8 * κ + 8)
      push_cast; linarith
    calc
      r_err * ((P_mid.card : ℝ) + 1) ^ (R + 1)
          = (((max j 1 : ℕ) : ℝ) * ((P_mid.card : ℝ) + 1)) ^ (R + 1) := (mul_pow _ _ _).symm
      _ ≤ (L ^ 6) ^ (R + 1) := pow_le_pow_left₀ (by positivity) hbase _
      _ = Real.exp (((R + 1 : ℕ) : ℝ) * (6 * Real.log L)) := by
          conv_lhs => rw [← Real.exp_log hL_pos, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
      _ ≤ Real.exp (L / 10) := by
          apply Real.exp_le_exp.mpr
          have h1 : ((R + 1 : ℕ) : ℝ) * (6 * Real.log L) ≤ (8 * κ + 9) * (6 * Real.log L) :=
            mul_le_mul_of_nonneg_right hR_up (by positivity)
          have h2 : (8 * κ + 9) * (6 * Real.log L) =
              48 * (192 / 100000000 : ℝ) * L + 54 * Real.log L := by
            dsimp only [κ]; field_simp [hLlog_pos.ne']; ring
          linarith
  -- Step 1: Lower bound `S₁ := Nset.filter (fun n => D_mid n = ∅)` via `brun_pure_sieve_half_pow`!
  let S₁ : Finset ℕ := Nset.filter (fun n => D_mid n = ∅)
  have hstep1 : (7 / 8 : ℝ) * X_main * prodP - Real.exp (L / 10) ≤ (S₁.card : ℝ) := by
    have hlevel : ∀ T : Finset ℕ, T ⊆ P_mid → T.card ≤ R + 1 →
        |(∑ n ∈ Nset.filter (fun n => T ⊆ D_mid n), (1 : ℝ)) - X_main * ∏ p ∈ T, g p| ≤ r_err := by
      intro T hT hTcard
      have hT_prime : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hT hp)).2
      have hT_cop : ∀ p ∈ T, Nat.Coprime W p := by
        intro p hp
        have hp_gt : z < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hT hp)).1).1
        refine Nat.Coprime.prod_left fun q hq => ?_
        have hq_le : q ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have hqp : q ≠ p := by omega
        exact ((Nat.coprime_primes (Finset.mem_filter.mp hq).2 (hT_prime p hp)).mpr hqp).pow_left 2
      have hfilt_eq : Nset.filter (fun n => T ⊆ D_mid n) =
          Nset.filter (fun n => T ⊆ T.filter (fun p => (n : ZMod (p ^ 2)) ∈ F p)) := by
        ext n
        simp only [Finset.mem_filter, D_mid]
        refine and_congr_right fun _ => ⟨fun h p hp => Finset.mem_filter.mpr ⟨hp, (Finset.mem_filter.mp (h hp)).2⟩,
          fun h p hp => Finset.mem_filter.mpr ⟨hT hp, (Finset.mem_filter.mp (h hp)).2⟩⟩
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine (crt_level_of_distribution n₁ x W b_W hn₁m T hT_prime hT_cop F).trans ?_
      have hprod_le : ∏ p ∈ T, ((F p).card : ℝ) ≤ ((max j 1 : ℕ) : ℝ) ^ T.card := by
        calc
          ∏ p ∈ T, ((F p).card : ℝ) ≤ ∏ _p ∈ T, ((max j 1 : ℕ) : ℝ) := by
            gcongr with p _
            exact_mod_cast (hF_le p).trans (le_max_left j 1)
          _ = ((max j 1 : ℕ) : ℝ) ^ T.card := by rw [Finset.prod_const]
      refine hprod_le.trans ?_
      exact pow_le_pow_right₀ (by exact_mod_cast le_max_right j 1) hTcard
    have hbrun := BrunPureSieve.brun_pure_sieve_half_pow Nset (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      P_mid D_mid (fun _ _ => Finset.filter_subset _ _) g hg_nonneg X_main hX_pos.le R r_err hr_err_nn
      hlevel κ hG_le hGR
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hbrun
    have hlo := (abs_le.mp hbrun).1
    have h3 : 3 * X_main * (1 / 2 : ℝ) ^ (R + 1) ≤ (1 / 8 : ℝ) * X_main * prodP := by
      have := mul_le_mul_of_nonneg_left htrunc hX_pos.le
      linarith
    linarith
  -- Step 2: Relative upper bound on `P_hi := (z₂, z₃] ∩ Primes` via `brun_pure_sieve_half_pow`!
  let P_hi : Finset ℕ := (Finset.Ioc z₂ z₃).filter Nat.Prime
  let Bad₂ : Finset ℕ := S₁.filter (fun n => ∃ p ∈ P_hi, (n : ZMod (p ^ 2)) ∈ F p)
  have hstep2 : (Bad₂.card : ℝ) ≤ (1 / 8 : ℝ) * X_main * prodP + Real.exp (L / 5) := by
    have heach : ∀ p ∈ P_hi, ∀ c ∈ F p,
        ((S₁.filter (fun n : ℕ => (n : ZMod (p ^ 2)) = c)).card : ℝ) ≤
          (9 / 8 : ℝ) * (X_main / (p : ℝ) ^ 2) * prodP + Real.exp (L / 10) := by
      intro p hp c _
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_gt : z₂ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hW_cop_gt : ∀ q : ℕ, q.Prime → z < q → Nat.Coprime W q := by
        intro q hq hqz
        refine Nat.Coprime.prod_left fun r hr => ?_
        have hr_le : r ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        exact ((Nat.coprime_primes (Finset.mem_filter.mp hr).2 hq).mpr (by omega)).pow_left 2
      have hz_lt_z2 : z ≤ z₂ := by
        apply Nat.floor_mono
        have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge]
        have h1 : L / (16 * Real.log 4) ≤ L := div_le_self hL_pos.le (by linarith only [hlog4_ge])
        have h2 : L ≤ L ^ 3 := by nlinarith only [hL_ge, hL2]
        linarith only [h1, h2]
      have hbd := qstar_step2_fiber_bound n₁ x W z z₂ j R b_W hn₁m hW_pos hW_cop_gt hz_lt_z2
        F hF_le X_main κ prodP r_err rfl hX_pos hr_err_nn rfl hG_le hGR rfl htrunc p hp_prime hp_gt c
      linarith only [hbd, herr_exp]
    exact qstar_step2_total_bound S₁ z₂ z₃ j F L X_main prodP
      hL_ge hLlog_le rfl rfl hjR hF_le hX_pos ((Real.exp_pos _).le.trans hP_ge) heach
  -- Step 3: Trivial union bound on `P_large := (z₃, Nat.sqrt (2 * x)] ∩ Primes`!
  let P_large : Finset ℕ := (Finset.Ioc z₃ (Nat.sqrt (2 * x))).filter Nat.Prime
  let Bad₃ : Finset ℕ := Nset.filter (fun n => ∃ p ∈ P_large, (n : ZMod (p ^ 2)) ∈ F p)
  have hstep3 : (Bad₃.card : ℝ) ≤ (1 / 8 : ℝ) * X_main * prodP + Real.exp (L * (3 / 5)) := by
    have hz_le_z3 : z ≤ z₃ := by
      apply Nat.floor_mono
      have hdiv : L / (16 * Real.log 4) ≤ L := div_le_self hL_pos.le (by linarith only [hlog4_ge])
      exact hdiv.trans (le_exp_div_twenty hL_ge)
    exact qstar_step3_total_bound n₁ x W z z₃ j b_W P_small F X_main prodP
      hn₁m hW_pos hx_pos hL_ge hLlog_le hz_le_z3 rfl rfl
      (fun q hq => ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩)
      hjR hF_le rfl hX_pos hP_exp
  -- Combine Steps 1, 2, 3: `S₁ \ (Bad₂ ∪ Bad₃)` is NONEMPTY!
  let Good : Finset ℕ := (S₁ \ Bad₂) \ Bad₃
  have hGood_pos : (0 : ℝ) < (Good.card : ℝ) := by
    have hcard_ge : (S₁.card : ℝ) - (Bad₂.card : ℝ) - (Bad₃.card : ℝ) ≤ (Good.card : ℝ) := by
      have h1 : S₁.card ≤ (S₁ \ Bad₂).card + Bad₂.card := by
        have := Finset.card_sdiff_add_card_inter S₁ Bad₂
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S₁) (s₂ := Bad₂))
        omega
      have h2 : (S₁ \ Bad₂).card ≤ Good.card + Bad₃.card := by
        have := Finset.card_sdiff_add_card_inter (S₁ \ Bad₂) Bad₃
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S₁ \ Bad₂) (s₂ := Bad₃))
        dsimp only [Good]
        omega
      have h3 : S₁.card ≤ Good.card + Bad₂.card + Bad₃.card := by omega
      have h4 : (S₁.card : ℝ) ≤ (Good.card : ℝ) + (Bad₂.card : ℝ) + (Bad₃.card : ℝ) := by exact_mod_cast h3
      linarith only [h4]
    have hmain_big : (5 / 8 : ℝ) * X_main * prodP ≥ Real.exp (L * (4 / 5)) := by
      have h1 : (5 / 8 : ℝ) * X_main * prodP ≥
          (5 / 32 : ℝ) * Real.exp (L * (7 / 8) - L / 10000) := by
        rw [Real.exp_sub]
        have hmul1 := mul_le_mul hX_ge hP_exp (Real.exp_pos _).le (by positivity)
        have heq : (Real.exp (L * (7 / 8)) / 4) * Real.exp (-L / 10000) =
            (1 / 4 : ℝ) * (Real.exp (L * (7 / 8)) / Real.exp (L / 10000)) := by
          rw [neg_div, Real.exp_neg]; ring
        have hmul2 := mul_le_mul_of_nonneg_left hmul1 (by norm_num : (0 : ℝ) ≤ 5 / 8)
        linarith only [hmul2, heq]
      have h2 : (32 / 5 : ℝ) ≤ Real.exp (L * (7 / 8) - L / 10000 - L * (4 / 5)) := by
        have hexp := Real.add_one_le_exp (L * (7 / 8) - L / 10000 - L * (4 / 5))
        linarith only [hexp, hL_ge]
      have h3 : Real.exp (L * (4 / 5)) * Real.exp (L * (7 / 8) - L / 10000 - L * (4 / 5)) =
          Real.exp (L * (7 / 8) - L / 10000) := by rw [← Real.exp_add]; congr 1; ring
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (L * (4 / 5))).le
      linarith only [h1, h3, h4]
    have herr_small : Real.exp (L / 10) + Real.exp (L / 5) + Real.exp (L * (3 / 5)) <
        Real.exp (L * (4 / 5)) := by
      have h1 : Real.exp (L / 10) ≤ Real.exp (L * (3 / 5)) := Real.exp_le_exp.mpr (by linarith only [hL_pos])
      have h2 : Real.exp (L / 5) ≤ Real.exp (L * (3 / 5)) := Real.exp_le_exp.mpr (by linarith only [hL_pos])
      have h3 : (4 : ℝ) ≤ Real.exp (L / 5) := by
        have hexp := Real.add_one_le_exp (L / 5)
        linarith only [hexp, hL_ge]
      have h4 : 4 * Real.exp (L * (3 / 5)) ≤ Real.exp (L * (4 / 5)) := by
        calc
          4 * Real.exp (L * (3 / 5)) ≤ Real.exp (L / 5) * Real.exp (L * (3 / 5)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = Real.exp (L * (4 / 5)) := by rw [← Real.exp_add]; congr 1; ring
      have hpos3 := Real.exp_pos (L * (3 / 5))
      linarith only [h1, h2, h4, hpos3]
    linarith only [hcard_ge, hstep1, hstep2, hstep3, hmain_big, herr_small]
  have hGood_ne : Good.Nonempty := Finset.card_pos.mp (by exact_mod_cast hGood_pos)
  obtain ⟨n, hn_good⟩ := hGood_ne
  have hn_not3 : n ∉ Bad₃ := (Finset.mem_sdiff.mp hn_good).2
  have hn_s12 := (Finset.mem_sdiff.mp hn_good).1
  have hn_not2 : n ∉ Bad₂ := (Finset.mem_sdiff.mp hn_s12).2
  have hn_s1 : n ∈ S₁ := (Finset.mem_sdiff.mp hn_s12).1
  have hn_N : n ∈ Nset := (Finset.mem_filter.mp hn_s1).1
  have hn_D0 : D_mid n = ∅ := (Finset.mem_filter.mp hn_s1).2
  have hn_Icc : n ∈ Finset.Icc n₁ x := (Finset.mem_filter.mp hn_N).1
  have hn_bW : (n : ZMod W) = b_W := (Finset.mem_filter.mp hn_N).2
  have hn_gt : X₀ < n := by
    have := (Finset.mem_Icc.mp hn_Icc).1
    dsimp only [n₁] at this; omega
  have hn_le : n ≤ x := (Finset.mem_Icc.mp hn_Icc).2
  -- Verify `n` is good: for every `a ∈ A` with `a < n`, `Squarefree (n + a)`!
  refine ⟨n, ?_, hn_gt⟩
  intro a ha haltn
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp2_dvd : p ^ 2 ∣ n + a := by simpa [sq] using hpp
  have ha_mem : a ∈ Ax :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩, ha⟩
  by_cases hpz : p ≤ z
  · have hp_sm : p ∈ P_small := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpz⟩, hp⟩
    have hn_p : (n : ZMod (p ^ 2)) = -(r_avoid p hp) := by
      have h1 := (hb_W n).mpr hn_bW p hp_sm
      simpa only [b_p, dite_eq_left hp] using h1
    have hsum0 : ((n + a : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff (n + a) (p ^ 2)).mpr hp2_dvd
    rw [Nat.cast_add, hn_p] at hsum0
    have ha_eq : (a : ZMod (p ^ 2)) = r_avoid p hp := eq_of_sub_eq_zero (by linear_combination hsum0)
    exact hr_avoid p hp a ha ha_eq
  · have hn_F : (n : ZMod (p ^ 2)) ∈ F p := by
      refine Finset.mem_image.mpr ⟨a, ha_mem, ?_⟩
      have hsum0 : ((n + a : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff (n + a) (p ^ 2)).mpr hp2_dvd
      rw [Nat.cast_add] at hsum0
      exact (eq_neg_of_add_eq_zero_left hsum0).symm
    by_cases hpz2 : p ≤ z₂
    · have hp_mid : p ∈ P_mid := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpz2⟩, hp⟩
      have hmem : p ∈ D_mid n := Finset.mem_filter.mpr ⟨hp_mid, hn_F⟩
      rw [hn_D0] at hmem
      exact Finset.notMem_empty p hmem
    · by_cases hpz3 : p ≤ z₃
      · have hp_hi : p ∈ P_hi := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpz3⟩, hp⟩
        exact hn_not2 (Finset.mem_filter.mpr ⟨hn_s1, p, hp_hi, hn_F⟩)
      · by_cases hpsq : p ≤ Nat.sqrt (2 * x)
        · have hp_lg : p ∈ P_large := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpsq⟩, hp⟩
          exact hn_not3 (Finset.mem_filter.mpr ⟨hn_N, p, hp_lg, hn_F⟩)
        · have hle_na : p ^ 2 ≤ n + a :=
            Nat.le_of_dvd (Nat.add_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hn_gt) a) hp2_dvd
          have hgt : 2 * x < p ^ 2 := by
            have h1 := Nat.lt_succ_sqrt (2 * x)
            have h2 : Nat.sqrt (2 * x) + 1 ≤ p := Nat.lt_of_not_ge hpsq
            have h3 : (Nat.sqrt (2 * x) + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h2 2
            nlinarith only [h1, h3]
          have hna_le : n + a < 2 * x := by omega
          exact absurd hle_na (not_le_of_gt (lt_trans hna_le hgt))

/-- **Theorem Q\*** (sequence-growth form):
    There exists `C > 0` such that any strictly increasing admissible sequence `a : ℕ → ℕ`
    satisfying `a_j >= exp(C * sqrt (j + 1))` for infinitely many `j` has Property Q. -/
theorem erdos1102_theorem_Q_star_seq :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℕ), StrictMono a →
      IsAdmissible (Set.range a) →
      (∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ Real.exp (C * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ (a j : ℝ)) →
      HasPropertyQ (Set.range a) := by
  obtain ⟨c, hc_pos, hQ⟩ := erdos1102_theorem_Q_star
  refine ⟨1 / Real.sqrt c, by positivity, fun a hmono hAdm hgrow => hQ (Set.range a) hAdm fun X => ?_⟩
  obtain ⟨j, hjX, hge⟩ := hgrow (max X 2)
  have h1 : X ≤ a j := le_trans (le_max_left X 2) (hjX.trans (hmono.id_le j))
  have haj_pos : (0 : ℝ) < (a j : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hge
  have hlog : (1 / Real.sqrt c) * Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ Real.log (a j : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hge
    rwa [Real.log_exp] at this
  have hcount : countIn (Set.range a) (a j) ≤ j + 1 := by
    have hsub : (Finset.Icc 1 (a j)).filter (fun m => m ∈ Set.range a) ⊆ (Finset.range (j + 1)).image a := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, k, rfl⟩
      have hkle : k ≤ j := by
        by_contra hgt
        have := hmono (Nat.lt_of_not_ge hgt)
        have := (Finset.mem_Icc.mp hmI).2
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  refine ⟨a j, h1, ?_⟩
  have hsq : ((1 / Real.sqrt c) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (a j : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlog 2
  have hsimp : ((1 / Real.sqrt c) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ 2 = ((j + 1 : ℕ) : ℝ) / c := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hc_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hsimp, div_le_iff₀ hc_pos] at hsq
  have hc_cast : (countIn (Set.range a) (a j) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hcount
  linarith

/-! ## Section 3: Theorem Q† (Sharpness) and Exact `exp(Theta(sqrt j))` Threshold Corollary -/

/-- Small-group covering (`P₀ = 10000`, `s = 0`): for every prime `q <= 10000` and every
    nonzero `c : ZMod (q^2)`, there exists `i < (4 * 10000 + 4) * 10000^2` avoiding `0 mod p^2`
    for all primes `p <= 10000` and hitting `c mod q^2`. -/
private lemma qdag_small_group_shift :
    let G₀ := (Finset.Icc 1 10000).filter Nat.Prime
    let L₀ := (4 * 10000 + 4) * 10000 ^ 2
    ∀ q ∈ G₀, ∀ c : ZMod (q ^ 2), c ≠ 0 →
      ∃ i < L₀, (∀ p ∈ G₀, ¬ p ^ 2 ∣ i) ∧ (i : ZMod (q ^ 2)) = c := by
  dsimp only
  let G₀ := (Finset.Icc 1 10000).filter Nat.Prime
  let C₀ := 4 * 10000 + 4
  let L₀ := C₀ * 10000 ^ 2
  intro q hq c hc0
  have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
  have hq_le : q ≤ 10000 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq_prime.ne_zero⟩
  let i₀ : ℕ := c.val
  have hi₀_lt : i₀ < q ^ 2 := ZMod.val_lt c
  let cand : ℕ → ℕ := fun l => i₀ + l * q ^ 2
  let Bad := (Finset.range C₀).filter (fun l => ∃ p ∈ G₀, p ^ 2 ∣ cand l)
  have hBad_lt : (Bad.card : ℝ) < (C₀ : ℝ) := by
    have hsub : Bad ⊆ (G₀.erase q).biUnion (fun p => (Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l)) := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hlr, p, hpG, hpdvd⟩
      have hpq : p ≠ q := by
        intro heq; subst heq
        have h0 : ((cand l : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd
        have h1 : ((cand l : ℕ) : ZMod (p ^ 2)) = c := by
          dsimp only [cand, i₀]
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
        exact hc0 (h1.symm.trans h0)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_erase.mpr ⟨hpq, hpG⟩,
        Finset.mem_filter.mpr ⟨hlr, hpdvd⟩⟩
    have hcard_le : (Bad.card : ℝ) ≤
        ∑ p ∈ G₀.erase q, (((Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l)).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast h1
    have heach : ∀ p ∈ G₀.erase q,
        (((Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l)).card : ℝ) ≤ (C₀ : ℝ) / (p : ℝ) ^ 2 + 1 := by
      intro p hp
      have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
      have hcop : Nat.Coprime (q ^ 2) (p ^ 2) :=
        ((Nat.coprime_primes hq_prime hp_prime).mpr hpq.symm).pow 2 2
      have hq_unit : IsUnit ((q ^ 2 : ℕ) : ZMod (p ^ 2)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr hcop
      let r_p : ZMod (p ^ 2) := -(i₀ : ZMod (p ^ 2)) * ((q ^ 2 : ℕ) : ZMod (p ^ 2))⁻¹
      have hfilt_eq : (Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l) =
          (Finset.Icc 0 (C₀ - 1)).filter (fun l : ℕ => (l : ZMod (p ^ 2)) = r_p) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        have hrg : l < C₀ ↔ 0 ≤ l ∧ l ≤ C₀ - 1 := by omega
        rw [hrg]
        refine and_congr_right fun _ => ?_
        rw [← ZMod.natCast_eq_zero_iff]
        dsimp only [cand, r_p]
        rw [Nat.cast_add, Nat.cast_mul]
        constructor
        · intro h0
          have h1 : (l : ZMod (p ^ 2)) * ((q ^ 2 : ℕ) : ZMod (p ^ 2)) = -(i₀ : ZMod (p ^ 2)) :=
            eq_neg_of_add_eq_zero_right h0
          calc
            (l : ZMod (p ^ 2)) = (l : ZMod (p ^ 2)) *
                (((q ^ 2 : ℕ) : ZMod (p ^ 2)) * ((q ^ 2 : ℕ) : ZMod (p ^ 2))⁻¹) := by
              rw [ZMod.mul_inv_of_unit _ hq_unit, mul_one]
            _ = ((l : ZMod (p ^ 2)) * ((q ^ 2 : ℕ) : ZMod (p ^ 2))) * ((q ^ 2 : ℕ) : ZMod (p ^ 2))⁻¹ := by ring
            _ = -(i₀ : ZMod (p ^ 2)) * ((q ^ 2 : ℕ) : ZMod (p ^ 2))⁻¹ := by rw [h1]
        · intro hl
          rw [hl, mul_assoc, ZMod.inv_mul_of_unit _ hq_unit, mul_one, add_neg_cancel]
      rw [hfilt_eq]
      have hbd := (abs_le.mp (card_Icc_filter_zmod_sub_le_one (p ^ 2) r_p 0 (C₀ - 1) (by omega))).2
      have hlen : (((C₀ - 1 : ℕ) : ℝ) + 1 - ((0 : ℕ) : ℝ)) = (C₀ : ℝ) := by
        dsimp only [C₀]; norm_num
      rw [hlen, Nat.cast_pow] at hbd
      linarith
    refine hcard_le.trans_lt ?_
    have hsum1 : ∑ p ∈ G₀.erase q, (((Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l)).card : ℝ) ≤
        (C₀ : ℝ) * (∑ p ∈ G₀, (1 : ℝ) / (p : ℝ) ^ 2) + (G₀.card : ℝ) := by
      calc
        ∑ p ∈ G₀.erase q, (((Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l)).card : ℝ)
            ≤ ∑ p ∈ G₀.erase q, ((C₀ : ℝ) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum heach
        _ = (C₀ : ℝ) * (∑ p ∈ G₀.erase q, (1 : ℝ) / (p : ℝ) ^ 2) + ((G₀.erase q).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) rfl
        _ ≤ (C₀ : ℝ) * (∑ p ∈ G₀, (1 : ℝ) / (p : ℝ) ^ 2) + (G₀.card : ℝ) := by
            refine add_le_add ?_ (by exact_mod_cast Finset.card_le_card (Finset.erase_subset q G₀))
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q G₀) (fun _ _ _ => by positivity))
              (Nat.cast_nonneg _)
    have hinv_le : ∑ p ∈ G₀, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 493 / 1000 := sum_prime_inv_sq_all_le 10000
    have hG0_le : (G₀.card : ℝ) ≤ 10000 := by
      have hc : G₀.card ≤ 10000 := by
        simpa [Nat.card_Icc] using Finset.card_filter_le (Finset.Icc 1 10000) Nat.Prime
      exact_mod_cast hc
    have hC0_eq : (C₀ : ℝ) = 40004 := by dsimp only [C₀]; norm_num
    rw [hC0_eq] at hsum1 ⊢
    have hinv4 : 40004 * ∑ p ∈ G₀, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 40004 * (493 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hinv_le (by norm_num)
    calc
      ∑ p ∈ G₀.erase q, (((Finset.range C₀).filter (fun l => p ^ 2 ∣ cand l)).card : ℝ)
          ≤ 40004 * (∑ p ∈ G₀, (1 : ℝ) / (p : ℝ) ^ 2) + (G₀.card : ℝ) := hsum1
      _ ≤ 40004 * (493 / 1000 : ℝ) + 10000 := add_le_add hinv4 hG0_le
      _ < 40004 := by norm_num
  have hGood_ne : (Finset.range C₀ \ Bad).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : Bad.card < C₀ := by exact_mod_cast hBad_lt
    have h2 : Bad ⊆ Finset.range C₀ := Finset.filter_subset _ _
    have h3 := Finset.card_sdiff_add_card_eq_card h2
    rw [Finset.card_range] at h3
    omega
  obtain ⟨l, hl⟩ := hGood_ne
  have hl_rg : l < C₀ := Finset.mem_range.mp (Finset.mem_sdiff.mp hl).1
  have hl_nbad : l ∉ Bad := (Finset.mem_sdiff.mp hl).2
  refine ⟨cand l, ?_, ?_, ?_⟩
  · have hq2 : q ^ 2 ≤ 10000 ^ 2 := Nat.pow_le_pow_left hq_le 2
    have h1 : cand l < (l + 1) * q ^ 2 := by dsimp only [cand]; nlinarith
    have h2 : (l + 1) * q ^ 2 ≤ C₀ * 10000 ^ 2 := Nat.mul_le_mul hl_rg hq2
    omega
  · intro p hp hpdvd
    exact hl_nbad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl_rg, p, hp, hpdvd⟩)
  · dsimp only [cand, i₀]
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

/-- Dyadic-group probabilistic shift existence (pure finite double-counting):
    for any `P >= 10000` and any `G ⊆ (Ioc P (2*P)).filter Nat.Prime`, with
    `Q_G = ∏ p ∈ G, p^2` and `L_G = 16 * P^2`, there exists `s < Q_G` such that
    for every `q ∈ G` and nonzero `c : ZMod (q^2)`, some `i < L_G` avoids `0 mod p^2`
    for all `p ∈ G` and satisfies `i + s ≡ c (mod q^2)`. -/
private lemma qdag_dyadic_shift (P : ℕ) (hP : 10000 ≤ P) (G : Finset ℕ)
    (hG : G ⊆ (Finset.Ioc P (2 * P)).filter Nat.Prime) :
    let Q_G := ∏ p ∈ G, p ^ 2
    let L_G := 16 * P ^ 2
    ∃ s < Q_G, ∀ q ∈ G, ∀ c : ZMod (q ^ 2), c ≠ 0 →
      ∃ i < L_G, (∀ p ∈ G, ¬ p ^ 2 ∣ i + s) ∧ ((i + s : ℕ) : ZMod (q ^ 2)) = c := by
  dsimp only
  let Q_G := ∏ p ∈ G, p ^ 2
  let L_G := 16 * P ^ 2
  have hG_prime : ∀ p ∈ G, p.Prime := fun p hp => (Finset.mem_filter.mp (hG hp)).2
  have hG_gt : ∀ p ∈ G, P < p := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hG hp)).1).1
  have hG_le : ∀ p ∈ G, p ≤ 2 * P := fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hG hp)).1).2
  have hQ_pos : 0 < Q_G := Finset.prod_pos fun p hp => pow_pos (hG_prime p hp).pos 2
  -- For a fixed `q ∈ G` and nonzero `c : ZMod (q^2)`, define the 4 candidates for shift `s`.
  let cand (q : ℕ) (c : ZMod (q ^ 2)) (s l : ℕ) : ℕ :=
    (c - (s : ZMod (q ^ 2))).val + l * q ^ 2
  let badS (q : ℕ) (c : ZMod (q ^ 2)) : Finset ℕ :=
    (Finset.range Q_G).filter (fun s => ∀ l : Fin 4, ∃ p ∈ G, p ^ 2 ∣ cand q c s l.val + s)
  -- Key count: for EVERY `q ∈ G` and nonzero `c`, `|(badS q c)| <= Q_G * (∑_{p ∈ G} 1/p^2)^4`!
  have hbad_bound : ∀ q (hq : q ∈ G), ∀ c : ZMod (q ^ 2), c ≠ 0 →
      ((badS q c).card : ℝ) ≤ (Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4 := by
    intro q hq c hc0
    have hq_prime : q.Prime := hG_prime q hq
    have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq_prime.ne_zero⟩
    let Gq := G.erase q
    -- Tuples `t : Fin 4 → ℕ` of 4 DISTINCT primes in `Gq`.
    let T4 := (Fintype.piFinset (fun _ : Fin 4 => Gq)).filter (fun t => Function.Injective t)
    have hsub : badS q c ⊆ T4.biUnion (fun t =>
        (Finset.range Q_G).filter (fun s => ∀ l : Fin 4, (t l) ^ 2 ∣ cand q c s l.val + s)) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_rg, hfail⟩
      choose t htG htdvd using hfail
      have ht_Gq : ∀ l : Fin 4, t l ∈ Gq := by
        intro l
        refine Finset.mem_erase.mpr ⟨?_, htG l⟩
        intro heq
        have h0 : ((cand q c s l.val + s : ℕ) : ZMod (q ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (heq ▸ htdvd l)
        have h1 : ((cand q c s l.val + s : ℕ) : ZMod (q ^ 2)) = c := by
          dsimp only [cand]
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
            ZMod.natCast_zmod_val, sub_add_cancel]
        exact hc0 (h1.symm.trans h0)
      have ht_inj : Function.Injective t := by
        intro l₁ l₂ heq
        by_contra hne
        have hp_gt : 4 < t l₁ := by have := hG_gt (t l₁) (htG l₁); omega
        have hp_prime : (t l₁).Prime := hG_prime (t l₁) (htG l₁)
        have hp_neq : t l₁ ≠ q := (Finset.mem_erase.mp (ht_Gq l₁)).1
        have hd1 : t l₁ ∣ cand q c s l₁.val + s := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (htdvd l₁)
        have hd2 : t l₁ ∣ cand q c s l₂.val + s := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (heq ▸ htdvd l₂)
        have hlt_or : l₁.val < l₂.val ∨ l₂.val < l₁.val := by
          have : l₁.val ≠ l₂.val := fun h => hne (Fin.ext h)
          omega
        have hdiff_dvd : t l₁ ∣ (if l₁.val < l₂.val then l₂.val - l₁.val else l₁.val - l₂.val) * q ^ 2 := by
          rcases hlt_or with hlt | hlt
          · rw [ite_eq_left hlt]
            have hsub_eq : (cand q c s l₂.val + s) - (cand q c s l₁.val + s) = (l₂.val - l₁.val) * q ^ 2 := by
              dsimp only [cand]; rw [Nat.sub_mul]; omega
            rw [← hsub_eq]; exact Nat.dvd_sub hd2 hd1
          · rw [ite_eq_right (by omega : ¬ l₁.val < l₂.val)]
            have hsub_eq : (cand q c s l₁.val + s) - (cand q c s l₂.val + s) = (l₁.val - l₂.val) * q ^ 2 := by
              dsimp only [cand]; rw [Nat.sub_mul]; omega
            rw [← hsub_eq]; exact Nat.dvd_sub hd1 hd2
        have hcop_q : Nat.Coprime (t l₁) (q ^ 2) :=
          ((Nat.coprime_primes hp_prime hq_prime).mpr hp_neq).pow_right 2
        have hd_diff : t l₁ ∣ (if l₁.val < l₂.val then l₂.val - l₁.val else l₁.val - l₂.val) :=
          hcop_q.dvd_of_dvd_mul_right hdiff_dvd
        have hpos_d : 0 < (if l₁.val < l₂.val then l₂.val - l₁.val else l₁.val - l₂.val) := by
          split_ifs <;> omega
        have hle_d : (if l₁.val < l₂.val then l₂.val - l₁.val else l₁.val - l₂.val) < 4 := by
          split_ifs <;> omega
        have := Nat.le_of_dvd hpos_d hd_diff
        omega
      exact Finset.mem_biUnion.mpr ⟨t,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ht_Gq, ht_inj⟩,
        Finset.mem_filter.mpr ⟨hs_rg, htdvd⟩⟩
    -- For each `t ∈ T4`, compute the EXACT count of `s < Q_G` by conditioning on `r = (s : ZMod (q^2))`!
    have ht_count : ∀ t ∈ T4,
        (((Finset.range Q_G).filter (fun s => ∀ l : Fin 4, (t l) ^ 2 ∣ cand q c s l.val + s)).card : ℝ) =
          (Q_G : ℝ) / (∏ l : Fin 4, ((t l : ℝ) ^ 2)) := by
      intro t ht
      have ht_Gq : ∀ l : Fin 4, t l ∈ Gq := Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1
      have ht_inj : Function.Injective t := (Finset.mem_filter.mp ht).2
      -- Five distinct primes `{q, t 0, t 1, t 2, t 3} ⊆ G`, so `q^2 * ∏ (t l)^2 ∣ Q_G`!
      let P5 : Finset ℕ := insert q (Finset.univ.image t)
      have hq_not_img : q ∉ Finset.univ.image t := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨l, _, hlq⟩
        exact (Finset.mem_erase.mp (ht_Gq l)).1 hlq
      have hP5_sub : P5 ⊆ G := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hmem
        · exact hq
        · rcases Finset.mem_image.mp hmem with ⟨l, _, rfl⟩
          exact (Finset.mem_erase.mp (ht_Gq l)).2
      let M5 : ℕ := q ^ 2 * ∏ l : Fin 4, (t l) ^ 2
      have hM5_eq : M5 = ∏ p ∈ P5, p ^ 2 := by
        dsimp only [M5, P5]
        rw [Finset.prod_insert hq_not_img, Finset.prod_image (fun a _ b _ h => ht_inj h)]
      have hM5_dvd : M5 ∣ Q_G := hM5_eq ▸ Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ 2) hP5_sub
      have hM5_pos : 0 < M5 := Nat.mul_pos (pow_pos hq_prime.pos 2)
        (Finset.prod_pos fun l _ => pow_pos (hG_prime (t l) (Finset.mem_erase.mp (ht_Gq l)).2).pos 2)
      have : NeZero M5 := ⟨hM5_pos.ne'⟩
      -- Fiber over `r : ZMod (q^2)`!
      let St := (Finset.range Q_G).filter (fun s => ∀ l : Fin 4, (t l) ^ 2 ∣ cand q c s l.val + s)
      have hfib_sum : (St.card : ℝ) =
          ∑ r : ZMod (q ^ 2), ((St.filter (fun s : ℕ => (s : ZMod (q ^ 2)) = r)).card : ℝ) := by
        have h1 := Finset.sum_fiberwise_of_maps_to (g := fun s : ℕ => (s : ZMod (q ^ 2)))
          (f := fun _ => (1 : ℝ)) (s := St) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using h1.symm
      have hfib_each : ∀ r : ZMod (q ^ 2),
          (St.filter (fun s : ℕ => (s : ZMod (q ^ 2)) = r)).card = Q_G / M5 := by
        intro r
        -- By CRT over `Option (Fin 4)` (`none ↦ q^2`, `some l ↦ (t l)^2`), unique class mod `M5`!
        let mods : Option (Fin 4) → ℕ := fun o => match o with | none => q ^ 2 | some l => (t l) ^ 2
        let targs : ∀ o : Option (Fin 4), ZMod (mods o) := fun o => match o with
          | none => r
          | some l => -(((c - r).val + l.val * q ^ 2 : ℕ) : ZMod ((t l) ^ 2))
        have hmods_pos : ∀ o ∈ (Finset.univ : Finset (Option (Fin 4))), 0 < mods o := by
          intro o _; cases o with
          | none => exact pow_pos hq_prime.pos 2
          | some l => exact pow_pos (hG_prime (t l) (Finset.mem_erase.mp (ht_Gq l)).2).pos 2
        have hmods_cop : ((Finset.univ : Finset (Option (Fin 4))) : Set (Option (Fin 4))).Pairwise
            (Function.onFun Nat.Coprime mods) := by
          intro o₁ _ o₂ _ hne
          cases o₁ with
          | none =>
            cases o₂ with
            | none => exact absurd rfl hne
            | some l₂ =>
              exact ((Nat.coprime_primes hq_prime (hG_prime (t l₂) (Finset.mem_erase.mp (ht_Gq l₂)).2)).mpr
                (Finset.mem_erase.mp (ht_Gq l₂)).1.symm).pow 2 2
          | some l₁ =>
            cases o₂ with
            | none =>
              exact ((Nat.coprime_primes (hG_prime (t l₁) (Finset.mem_erase.mp (ht_Gq l₁)).2) hq_prime).mpr
                (Finset.mem_erase.mp (ht_Gq l₁)).1).pow 2 2
            | some l₂ =>
              have hlne : l₁ ≠ l₂ := fun h => hne (congrArg some h)
              exact ((Nat.coprime_primes (hG_prime (t l₁) (Finset.mem_erase.mp (ht_Gq l₁)).2)
                (hG_prime (t l₂) (Finset.mem_erase.mp (ht_Gq l₂)).2)).mpr (fun h => hlne (ht_inj h))).pow 2 2
        obtain ⟨R_opt, hR_opt⟩ := exists_zmod_crt_finset Finset.univ mods hmods_pos hmods_cop targs
        have hprod_opt : (∏ o : Option (Fin 4), mods o) = M5 := by
          rw [Fintype.prod_option]
        let R5 : ZMod M5 := ZMod.ringEquivCongr hprod_opt R_opt
        have hfilt_eq : St.filter (fun s : ℕ => (s : ZMod (q ^ 2)) = r) =
            (Finset.range Q_G).filter (fun s : ℕ => (s : ZMod M5) = R5) := by
          ext s
          simp only [St, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hs_rg, htd⟩, hsr⟩
            refine ⟨hs_rg, ?_⟩
            dsimp only [R5]
            have h1 : (s : ZMod (∏ o : Option (Fin 4), mods o)) = R_opt := by
              rw [← hR_opt]
              intro o _
              cases o with
              | none => exact hsr
              | some l =>
                have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (htd l)
                dsimp only [cand, targs, mods] at h0 ⊢
                rw [hsr, Nat.cast_add] at h0
                exact eq_neg_of_add_eq_zero_right h0
            rw [← h1, map_natCast]
          · rintro ⟨hs_rg, hs5⟩
            have h1 : (s : ZMod (∏ o : Option (Fin 4), mods o)) = R_opt := by
              apply (ZMod.ringEquivCongr hprod_opt).injective
              rwa [map_natCast]
            have hall := (hR_opt s).mpr h1
            have hsr : (s : ZMod (q ^ 2)) = r := hall none (Finset.mem_univ none)
            refine ⟨⟨hs_rg, fun l => ?_⟩, hsr⟩
            have hsl := hall (some l) (Finset.mem_univ (some l))
            dsimp only [targs, mods] at hsl
            rw [← ZMod.natCast_eq_zero_iff]
            dsimp only [cand]
            rw [hsr, Nat.cast_add, hsl, add_neg_cancel]
        rw [hfilt_eq]
        exact card_range_filter_zmod_eq hM5_dvd R5
      rw [hfib_sum]
      simp_rw [hfib_each]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hdiv_cast : ((Q_G / M5 : ℕ) : ℝ) = (Q_G : ℝ) / (M5 : ℝ) := by
        have hmul := Nat.mul_div_cancel' hM5_dvd
        have hmulR : (M5 : ℝ) * ((Q_G / M5 : ℕ) : ℝ) = (Q_G : ℝ) := by exact_mod_cast hmul
        have hM5_ne : (M5 : ℝ) ≠ 0 := by exact_mod_cast hM5_pos.ne'
        field_simp [hM5_ne]; linarith
      rw [hdiv_cast]
      have hM5_cast : (M5 : ℝ) = (q : ℝ) ^ 2 * ∏ l : Fin 4, (t l : ℝ) ^ 2 := by
        dsimp only [M5]; push_cast; rfl
      rw [hM5_cast]
      have hq_ne1 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      push_cast; field_simp [hq_ne1]
    -- Sum `ht_count` over all `t ∈ T4 ⊆ G^4`!
    have hcard_le : ((badS q c).card : ℝ) ≤
        ∑ t ∈ T4, (((Finset.range Q_G).filter (fun s => ∀ l : Fin 4, (t l) ^ 2 ∣ cand q c s l.val + s)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hcard_le.trans ?_
    rw [Finset.sum_congr rfl ht_count]
    have hsub_all : T4 ⊆ Fintype.piFinset (fun _ : Fin 4 => G) := by
      intro t ht
      rw [Fintype.mem_piFinset]
      intro l
      exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1 l)).2
    calc
      ∑ t ∈ T4, (Q_G : ℝ) / (∏ l : Fin 4, (t l : ℝ) ^ 2)
          ≤ ∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => G), (Q_G : ℝ) / (∏ l : Fin 4, (t l : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => by positivity)
      _ = (Q_G : ℝ) * ∑ t ∈ Fintype.piFinset (fun _ : Fin 4 => G), ∏ l : Fin 4, ((1 : ℝ) / (t l : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.prod_div_distrib, Finset.prod_const_one]; ring
      _ = (Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4 := by
            congr 1; exact (Finset.sum_pow' G (fun p => (1 : ℝ) / (p : ℝ) ^ 2) 4).symm
  -- Sum `hbad_bound` over all `q ∈ G` and `k ∈ Ico 1 (q^2)` and prove `< Q_G`!
  let AllBad : Finset ℕ := G.biUnion (fun q => (Finset.Ico 1 (q ^ 2)).biUnion (fun k => badS q (k : ZMod (q ^ 2))))
  have hAllBad_lt : (AllBad.card : ℝ) < (Q_G : ℝ) := by
    have hcard_le : (AllBad.card : ℝ) ≤
        ∑ q ∈ G, ∑ k ∈ Finset.Ico 1 (q ^ 2), ((badS q (k : ZMod (q ^ 2))).card : ℝ) := by
      have h1 : AllBad.card ≤
          ∑ q ∈ G, ∑ k ∈ Finset.Ico 1 (q ^ 2), (badS q (k : ZMod (q ^ 2))).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      exact_mod_cast h1
    have hsum1 : ∑ q ∈ G, ∑ k ∈ Finset.Ico 1 (q ^ 2), ((badS q (k : ZMod (q ^ 2))).card : ℝ) ≤
        (G.card : ℝ) * (4 * (P : ℝ) ^ 2) * ((Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4) := by
      calc
        ∑ q ∈ G, ∑ k ∈ Finset.Ico 1 (q ^ 2), ((badS q (k : ZMod (q ^ 2))).card : ℝ)
            ≤ ∑ q ∈ G, ∑ _k ∈ Finset.Ico 1 (q ^ 2),
                ((Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4) :=
              Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun k hk => by
                have hkI := Finset.mem_Ico.mp hk
                have hk0 : (k : ZMod (q ^ 2)) ≠ 0 := by
                  intro h0
                  have hd := (ZMod.natCast_eq_zero_iff k (q ^ 2)).mp h0
                  have hle := Nat.le_of_dvd (by omega) hd
                  omega
                exact hbad_bound q hq (k : ZMod (q ^ 2)) hk0
        _ = ∑ q ∈ G, (((Finset.Ico 1 (q ^ 2)).card : ℝ) *
                ((Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4)) := by
              refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _q ∈ G, ((4 * (P : ℝ) ^ 2) * ((Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4)) := by
              refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : (Finset.Ico 1 (q ^ 2)).card ≤ 4 * P ^ 2 := by
                have h1 : (Finset.Ico 1 (q ^ 2)).card ≤ q ^ 2 := by simp [Nat.card_Ico]
                have h2 : q ^ 2 ≤ (2 * P) ^ 2 := Nat.pow_le_pow_left (hG_le q hq) 2
                nlinarith
              exact_mod_cast hc
        _ = (G.card : ℝ) * (4 * (P : ℝ) ^ 2) * ((Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hG_card : (G.card : ℝ) ≤ 12 * (P : ℝ) := by
      have hsub2 : G ⊆ Finset.Icc 1 (2 * P) := fun p hp =>
        Finset.mem_Icc.mpr ⟨(hG_prime p hp).one_le, hG_le p hp⟩
      have hc : G.card ≤ 2 * P := (Finset.card_le_card hsub2).trans (by simp [Nat.card_Icc])
      have : (G.card : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hc
      linarith
    have hlogP : (1 : ℝ) ≤ Real.log (P : ℝ) := by
      have h1 : Real.exp 1 ≤ (P : ℝ) := by
        have hP' : (10000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
        linarith [Real.exp_one_lt_three]
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    have hinv_G : ∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / (P : ℝ) := by
      calc
        ∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => by positivity)
        _ ≤ 3 / ((P : ℝ) * Real.log (P : ℝ)) := sum_prime_inv_sq_Ioc_le P (2 * P) (by omega)
        _ ≤ 3 / ((P : ℝ) * 1) := by
              have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
              exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hlogP hP_pos.le)
        _ = 3 / (P : ℝ) := by rw [mul_one]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    have hP_ge : (10000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hQ_posR : (0 : ℝ) < (Q_G : ℝ) := by exact_mod_cast hQ_pos
    have hcoef : (G.card : ℝ) * (4 * (P : ℝ) ^ 2) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4 < 1 := by
      calc
        (G.card : ℝ) * (4 * (P : ℝ) ^ 2) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4
            ≤ (12 * (P : ℝ)) * (4 * (P : ℝ) ^ 2) * (3 / (P : ℝ)) ^ 4 := by
              refine mul_le_mul ?_ (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hinv_G 4)
                (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right hG_card (by positivity)
        _ = 3888 / (P : ℝ) := by field_simp [hP_pos.ne']; ring
        _ < 1 := by rw [div_lt_one hP_pos]; linarith
    calc
      (AllBad.card : ℝ) ≤ (G.card : ℝ) * (4 * (P : ℝ) ^ 2) * ((Q_G : ℝ) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4) :=
        hcard_le.trans hsum1
      _ = ((G.card : ℝ) * (4 * (P : ℝ) ^ 2) * (∑ p ∈ G, (1 : ℝ) / (p : ℝ) ^ 2) ^ 4) * (Q_G : ℝ) := by ring
      _ < 1 * (Q_G : ℝ) := mul_lt_mul_of_pos_right hcoef hQ_posR
      _ = (Q_G : ℝ) := one_mul _
  have hGood_ne : (Finset.range Q_G \ AllBad).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : AllBad.card < Q_G := by exact_mod_cast hAllBad_lt
    have h2 : AllBad ⊆ Finset.range Q_G := by
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨q, _, hs1⟩
      rcases Finset.mem_biUnion.mp hs1 with ⟨k, _, hs2⟩
      exact (Finset.mem_filter.mp hs2).1
    have h3 := Finset.card_sdiff_add_card_eq_card h2
    rw [Finset.card_range] at h3
    omega
  obtain ⟨s, hs⟩ := hGood_ne
  have hs_lt : s < Q_G := Finset.mem_range.mp (Finset.mem_sdiff.mp hs).1
  have hs_nbad : s ∉ AllBad := (Finset.mem_sdiff.mp hs).2
  refine ⟨s, hs_lt, fun q hq c hc0 => ?_⟩
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 (hG_prime q hq).ne_zero⟩
  have hcval_pos : 1 ≤ c.val := by
    by_contra h0
    have hv0 : c.val = 0 := by omega
    apply hc0
    rw [← ZMod.natCast_zmod_val c, hv0, Nat.cast_zero]
  have hcval_mem : c.val ∈ Finset.Ico 1 (q ^ 2) := Finset.mem_Ico.mpr ⟨hcval_pos, ZMod.val_lt c⟩
  have hnot_bad : s ∉ badS q c := fun h => by
    apply hs_nbad
    refine Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr ⟨c.val, hcval_mem, ?_⟩⟩
    rwa [ZMod.natCast_zmod_val c]
  have hex : ∃ l : Fin 4, ∀ p ∈ G, ¬ p ^ 2 ∣ cand q c s l.val + s := by
    by_contra hall
    push Not at hall
    exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hall⟩)
  obtain ⟨l, hl⟩ := hex
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 (hG_prime q hq).ne_zero⟩
  refine ⟨cand q c s l.val, ?_, hl, ?_⟩
  · have hq_le' : q ≤ 2 * P := hG_le q hq
    have h1 : cand q c s l.val < 4 * q ^ 2 := by
      dsimp only [cand]
      have hv := ZMod.val_lt (c - (s : ZMod (q ^ 2)))
      have hl4 : l.val ≤ 3 := by omega
      nlinarith
    have h2 : q ^ 2 ≤ 4 * P ^ 2 := by nlinarith
    nlinarith
  · dsimp only [cand]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.natCast_zmod_val, sub_add_cancel]

/-- Squarefree lift lemma for Theorem Q†: given a group `G` of primes with
    `Q_G = ∏ p ∈ G, p^2 <= x^(1/4)`, `L_G <= x / 16`, `s < Q_G`, `i < L_G` avoiding
    `0 mod p^2` for all `p ∈ G`, there exists a squarefree `e ∈ (x/2, x]` congruent
    to `i + s` modulo `q^2` for all `q ∈ G`. -/
private lemma qdag_squarefree_lift (x : ℕ) (hx : 2 ^ 40 ≤ x)
    (G : Finset ℕ) (hG_prime : ∀ p ∈ G, p.Prime)
    (L_G s i : ℕ)
    (hQ_le : ((∏ p ∈ G, p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4))
    (hL_le : L_G ≤ x / 16) (hs_lt : s < ∏ p ∈ G, p ^ 2) (hi_lt : i < L_G)
    (havoid : ∀ p ∈ G, ¬ p ^ 2 ∣ i + s) :
    ∃ e : ℕ, x / 2 < e ∧ e ≤ x ∧ Squarefree e ∧
      ∀ q ∈ G, (e : ZMod (q ^ 2)) = ((i + s : ℕ) : ZMod (q ^ 2)) := by
  let Q := ∏ p ∈ G, p ^ 2
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hG_prime p hp).pos 2
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hQ_le_x16 : Q ≤ x / 16 := by
    have h4 : (Q : ℝ) ^ 4 ≤ (x : ℝ) := by
      calc
        (Q : ℝ) ^ 4 ≤ ((x : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 4
        _ = (x : ℝ) ^ (((1 : ℝ) / 4) * 4) := (Real.rpow_mul_natCast hx_pos.le _ _).symm
        _ = (x : ℝ) := by norm_num
    have h4N : Q ^ 4 ≤ x := by exact_mod_cast h4
    have h16 : (16 : ℕ) * Q ≤ x := by
      by_cases hQ16 : Q ≤ 16
      · omega
      · have hQ1 : 16 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left (by omega) 3
        nlinarith
    omega
  let t₁ : ℕ := x / (2 * Q) + 1
  let t₂ : ℕ := (x - L_G - Q) / Q
  have hlen_ge : (x : ℝ) / (4 * (Q : ℝ)) ≤ ((t₂ : ℝ) + 1 - (t₁ : ℝ)) := by
    have h1 : t₁ * Q ≤ x / 2 + Q := by
      dsimp only [t₁]
      rw [add_mul, one_mul]
      have hdiv := Nat.div_mul_le_self x (2 * Q)
      have : x / (2 * Q) * Q * 2 ≤ x := by linarith
      omega
    have h2 : x - L_G - 2 * Q ≤ t₂ * Q := by
      dsimp only [t₂]
      have hmod := Nat.mod_add_div (x - L_G - Q) Q
      have hlt := Nat.mod_lt (x - L_G - Q) hQ_pos
      rw [mul_comm] at hmod
      omega
    have hle : t₁ ≤ t₂ + 1 := by
      have hmul_le : t₁ * Q ≤ t₂ * Q := by omega
      have hmul_le2 : t₁ * Q ≤ (t₂ + 1) * Q := hmul_le.trans (by rw [add_mul, one_mul]; exact Nat.le_add_right _ _)
      exact Nat.le_of_mul_le_mul_right hmul_le2 hQ_pos
    have h3 : (x - L_G - 2 * Q) - (x / 2 + Q) ≤ (t₂ + 1 - t₁) * Q := by
      rw [Nat.sub_mul, add_mul, one_mul]
      omega
    have h4 : x / 4 ≤ (t₂ + 1 - t₁) * Q := by omega
    have h5 : (x : ℝ) / 4 ≤ ((t₂ : ℝ) + 1 - (t₁ : ℝ)) * (Q : ℝ) := by
      have hcast : ((t₂ + 1 - t₁ : ℕ) : ℝ) = (t₂ : ℝ) + 1 - (t₁ : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      have hx4 : (x : ℝ) / 4 ≤ ((x / 4 : ℕ) : ℝ) + 1 := by
        have hlt : x < (x / 4 + 1) * 4 := by
          have := Nat.mod_add_div x 4; have := Nat.mod_lt x (by decide : 0 < 4); omega
        have : (x : ℝ) < (((x / 4 : ℕ) : ℝ) + 1) * 4 := by exact_mod_cast hlt
        linarith
      have h3m : x / 4 + 1 ≤ (t₂ + 1 - t₁) * Q := by
        rw [Nat.sub_mul, add_mul, one_mul]
        omega
      have h3R : ((x / 4 + 1 : ℕ) : ℝ) ≤ ((t₂ + 1 - t₁ : ℕ) : ℝ) * (Q : ℝ) := by exact_mod_cast h3m
      push_cast at h3R
      rw [hcast] at h3R
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (Q : ℝ))]
    linarith
  have ht₁₂ : t₁ ≤ t₂ + 1 := by
    have hpos : (0 : ℝ) < (x : ℝ) / (4 * (Q : ℝ)) := by positivity
    have h1 : (0 : ℝ) < (t₂ : ℝ) + 1 - (t₁ : ℝ) := lt_of_lt_of_le hpos hlen_ge
    have h2 : (t₁ : ℝ) ≤ (t₂ : ℝ) + 1 := by linarith
    exact_mod_cast h2
  -- Count `t ∈ Icc t₁ t₂` where `i + s + t * Q` is NOT squarefree!
  let P_out := ((Finset.Icc 1 (Nat.sqrt x)).filter Nat.Prime) \ G
  let Bad := (Finset.Icc t₁ t₂).filter (fun t => ∃ p ∈ P_out, p ^ 2 ∣ i + s + t * Q)
  have hBad_lt : (Bad.card : ℝ) < ((t₂ : ℝ) + 1 - (t₁ : ℝ)) := by
    have hsub : Bad ⊆ P_out.biUnion (fun p => (Finset.Icc t₁ t₂).filter (fun t => p ^ 2 ∣ i + s + t * Q)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htI, p, hp, hdvd⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨htI, hdvd⟩⟩
    have hcard_le : (Bad.card : ℝ) ≤
        ∑ p ∈ P_out, (((Finset.Icc t₁ t₂).filter (fun t => p ^ 2 ∣ i + s + t * Q)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have heach : ∀ p ∈ P_out,
        (((Finset.Icc t₁ t₂).filter (fun t => p ^ 2 ∣ i + s + t * Q)).card : ℝ) ≤
          ((t₂ : ℝ) + 1 - (t₁ : ℝ)) / (p : ℝ) ^ 2 + 1 := by
      intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp_notG : p ∉ G := (Finset.mem_sdiff.mp hp).2
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
      have hcop : Nat.Coprime Q (p ^ 2) := by
        refine (Nat.Coprime.prod_left fun q hq => ?_).pow_right 2
        have hqp : q ≠ p := fun h => hp_notG (h ▸ hq)
        exact ((Nat.coprime_primes (hG_prime q hq) hp_prime).mpr hqp).pow_left 2
      have hQ_u : IsUnit (Q : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
      let r_p : ZMod (p ^ 2) := -((i + s : ℕ) : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2))⁻¹
      have hfilt : (Finset.Icc t₁ t₂).filter (fun t => p ^ 2 ∣ i + s + t * Q) =
          (Finset.Icc t₁ t₂).filter (fun t : ℕ => (t : ZMod (p ^ 2)) = r_p) := by
        ext t
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        rw [← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_add, Nat.cast_mul]
        dsimp only [r_p]
        constructor
        · intro h0
          have h1 : (t : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2)) = -((i + s : ℕ) : ZMod (p ^ 2)) :=
            eq_neg_of_add_eq_zero_right h0
          calc
            (t : ZMod (p ^ 2)) = (t : ZMod (p ^ 2)) * ((Q : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2))⁻¹) := by
              rw [ZMod.mul_inv_of_unit _ hQ_u, mul_one]
            _ = ((t : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2))) * (Q : ZMod (p ^ 2))⁻¹ := by ring
            _ = -((i + s : ℕ) : ZMod (p ^ 2)) * (Q : ZMod (p ^ 2))⁻¹ := by rw [h1]
        · intro ht_eq
          rw [ht_eq, mul_assoc, ZMod.inv_mul_of_unit _ hQ_u, mul_one, add_neg_cancel]
      rw [hfilt]
      have hbd := (abs_le.mp (card_Icc_filter_zmod_sub_le_one (p ^ 2) r_p t₁ t₂ ht₁₂)).2
      rw [Nat.cast_pow] at hbd
      linarith
    have hsum1 : (Bad.card : ℝ) ≤
        ((t₂ : ℝ) + 1 - (t₁ : ℝ)) * (493 / 1000) + Real.sqrt (x : ℝ) := by
      refine hcard_le.trans ?_
      calc
        ∑ p ∈ P_out, (((Finset.Icc t₁ t₂).filter (fun t => p ^ 2 ∣ i + s + t * Q)).card : ℝ)
            ≤ ∑ p ∈ P_out, (((t₂ : ℝ) + 1 - (t₁ : ℝ)) / (p : ℝ) ^ 2 + 1) := Finset.sum_le_sum heach
        _ = ((t₂ : ℝ) + 1 - (t₁ : ℝ)) * (∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2) + (P_out.card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
            exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) rfl
        _ ≤ ((t₂ : ℝ) + 1 - (t₁ : ℝ)) * (493 / 1000) + Real.sqrt (x : ℝ) := by
            refine add_le_add ?_ ?_
            · refine mul_le_mul_of_nonneg_left ?_ (by linarith [hlen_ge, (by positivity : (0 : ℝ) < (x : ℝ) / (4 * (Q : ℝ)))])
              refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => by positivity)).trans ?_
              exact sum_prime_inv_sq_all_le (Nat.sqrt x)
            · have hc : P_out.card ≤ Nat.sqrt x :=
                (Finset.card_le_card Finset.sdiff_subset).trans
                  (by simpa [Nat.card_Icc] using Finset.card_filter_le (Finset.Icc 1 (Nat.sqrt x)) Nat.Prime)
              refine (Nat.cast_le.mpr hc).trans ?_
              rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
              exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' x)
    have hsqrt_small : Real.sqrt (x : ℝ) < (1 / 4 : ℝ) * ((x : ℝ) / (4 * (Q : ℝ))) := by
      have h16 : (16 : ℝ) < (x : ℝ) ^ ((1 : ℝ) / 4) := by
        have hx2 : ((2 : ℝ) ^ (40 : ℕ)) ≤ (x : ℝ) := by exact_mod_cast hx
        have h1 : (2 : ℝ) ^ (10 : ℕ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
          have hpow := Real.rpow_le_rpow (by positivity) hx2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have h2 : ((2 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 4) = (2 : ℝ) ^ (10 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        norm_num at h1; linarith
      have hmul : Real.sqrt (x : ℝ) * (16 * (Q : ℝ)) < (x : ℝ) := by
        have hq4 : (Q : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := hQ_le
        have hsq_eq : Real.sqrt (x : ℝ) = (x : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
        calc
          Real.sqrt (x : ℝ) * (16 * (Q : ℝ))
              < Real.sqrt (x : ℝ) * ((x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 4)) := by
                refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr hx_pos)
                exact mul_lt_mul h16 hq4 (by positivity) (by positivity)
          _ = (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2) := by
                rw [hsq_eq, ← Real.rpow_add hx_pos]; norm_num
          _ = (x : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
      have h4Q : (0 : ℝ) < 4 * (Q : ℝ) := by positivity
      rw [show (1 / 4 : ℝ) * ((x : ℝ) / (4 * (Q : ℝ))) = (x : ℝ) / (16 * (Q : ℝ)) by ring]
      exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * (Q : ℝ))).mpr hmul
    linarith
  have hGood_ne : (Finset.Icc t₁ t₂ \ Bad).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : Bad ⊆ Finset.Icc t₁ t₂ := Finset.filter_subset _ _
    have hIcc : ((Finset.Icc t₁ t₂).card : ℝ) = (t₂ : ℝ) + 1 - (t₁ : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub ht₁₂]; push_cast; ring
    have hltN : Bad.card < (Finset.Icc t₁ t₂).card := by
      have : (Bad.card : ℝ) < ((Finset.Icc t₁ t₂).card : ℝ) := hIcc ▸ hBad_lt
      exact_mod_cast this
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨t, ht⟩ := hGood_ne
  have htI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1
  have ht_nbad : t ∉ Bad := (Finset.mem_sdiff.mp ht).2
  let e : ℕ := i + s + t * Q
  have he_gt : x / 2 < e := by
    have h1 : x / 2 < t₁ * Q := by
      dsimp only [t₁]
      rw [add_mul, one_mul]
      have hmod := Nat.mod_add_div x (2 * Q)
      have hlt := Nat.mod_lt x (by positivity : 0 < 2 * Q)
      have hmul : 2 * Q * (x / (2 * Q)) = 2 * (x / (2 * Q) * Q) := by ring
      omega
    have h2 : t₁ * Q ≤ t * Q := Nat.mul_le_mul_right Q htI.1
    dsimp only [e]; omega
  have he_le : e ≤ x := by
    have h1 : t * Q ≤ t₂ * Q := Nat.mul_le_mul_right Q htI.2
    have h2 : t₂ * Q ≤ x - L_G - Q := Nat.div_mul_le_self (x - L_G - Q) Q
    dsimp only [e]; omega
  refine ⟨e, he_gt, he_le, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp2 : p ^ 2 ∣ e := by simpa [sq] using hpp
    by_cases hpG : p ∈ G
    · have hpdQ : p ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun r => r ^ 2) hpG
      have h1 : p ^ 2 ∣ i + s := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpdQ t)).mp hp2
      exact havoid p hpG h1
    · by_cases hpsq : p ≤ Nat.sqrt x
      · have hp_out : p ∈ P_out :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpsq⟩, hp⟩, hpG⟩
        exact ht_nbad (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr htI, p, hp_out, hp2⟩)
      · have hle := Nat.le_of_dvd (by omega) hp2
        have hgt : x < p ^ 2 := by have := Nat.lt_succ_sqrt x; nlinarith
        omega
  · intro q hq
    have hqQ : q ^ 2 ∣ Q := Finset.dvd_prod_of_mem (fun r => r ^ 2) hq
    rcases hqQ with ⟨m, hm⟩
    dsimp only [e]
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero]

/-- Block construction for Theorem Q†: for any `x >= 2^50` with `log x >= 2^24` and
    `y = ⌊4 * e^14 * log x⌋₊`, there exists a finite set `B ⊆ (x/2, x] ∩ SF`
    covering every nonzero class modulo `q^2` for every prime `q <= y`, with
    `|B| <= 10^40 * (log x)^2`. -/
private lemma qdag_build_block (x : ℕ) (hx50 : 2 ^ 50 ≤ x)
    (hL_ge : (2 ^ 24 : ℝ) ≤ Real.log (x : ℝ)) :
    let y := ⌊4 * Real.exp 14 * Real.log (x : ℝ)⌋₊
    ∃ B : Finset ℕ,
      (∀ a ∈ B, x / 2 < a ∧ a ≤ x ∧ Squarefree a) ∧
      (∀ q : ℕ, q.Prime → q ≤ y → ∀ c : ZMod (q ^ 2), c ≠ 0 →
        ∃ a ∈ B, (a : ZMod (q ^ 2)) = c) ∧
      (B.card : ℝ) ≤ 10 ^ 40 * (Real.log (x : ℝ)) ^ 2 := by
  dsimp only
  let L : ℝ := Real.log (x : ℝ)
  let y : ℕ := ⌊4 * Real.exp 14 * L⌋₊
  have hx40 : 2 ^ 40 ≤ x := le_trans (Nat.pow_le_pow_right (by decide) (by decide : 40 ≤ 50)) hx50
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have he14_le : Real.exp 14 ≤ 3 ^ 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 14
  have he14_ge : (1 : ℝ) ≤ Real.exp 14 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  -- Helper: lift any valid `(G, L_G, s)` satisfying covering on `G` into a Finset `B_G` of size `<= L_G`!
  have hlift_group : ∀ (G : Finset ℕ), (∀ p ∈ G, p.Prime) →
      ∀ (L_G s : ℕ), ((∏ p ∈ G, p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) →
        L_G ≤ x / 16 → s < ∏ p ∈ G, p ^ 2 →
        (∀ q ∈ G, ∀ c : ZMod (q ^ 2), c ≠ 0 →
          ∃ i < L_G, (∀ p ∈ G, ¬ p ^ 2 ∣ i + s) ∧ ((i + s : ℕ) : ZMod (q ^ 2)) = c) →
        ∃ B_G : Finset ℕ, B_G.card ≤ L_G ∧
          (∀ a ∈ B_G, x / 2 < a ∧ a ≤ x ∧ Squarefree a) ∧
          (∀ q ∈ G, ∀ c : ZMod (q ^ 2), c ≠ 0 → ∃ a ∈ B_G, (a : ZMod (q ^ 2)) = c) := by
    intro G hGp L_G s hQ_le hL_le hs_lt hcov
    let IG := (Finset.range L_G).filter (fun i => ∀ p ∈ G, ¬ p ^ 2 ∣ i + s)
    let pick : ℕ → ℕ := fun i =>
      if h : i ∈ IG then
        Classical.choose (qdag_squarefree_lift x hx40 G hGp L_G s i hQ_le hL_le hs_lt
          (Finset.mem_range.mp (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2)
      else 0
    refine ⟨IG.image pick, ?_, ?_, ?_⟩
    · exact Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans (by rw [Finset.card_range]))
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      simp only [pick, dite_eq_left hi]
      have hsp := Classical.choose_spec (qdag_squarefree_lift x hx40 G hGp L_G s i hQ_le hL_le hs_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2)
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
    · intro q hq c hc0
      obtain ⟨i, hi_lt, havoid, hmod⟩ := hcov q hq c hc0
      have hiIG : i ∈ IG := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, havoid⟩
      refine ⟨pick i, Finset.mem_image.mpr ⟨i, hiIG, rfl⟩, ?_⟩
      simp only [pick, dite_eq_left hiIG]
      have hsp := Classical.choose_spec (qdag_squarefree_lift x hx40 G hGp L_G s i hQ_le hL_le hs_lt
        (Finset.mem_range.mp (Finset.mem_filter.mp hiIG).1) (Finset.mem_filter.mp hiIG).2)
      rw [hsp.2.2.2 q hq, hmod]
  -- 1. Small group `G₀ = primes <= 10000`
  let G₀ := (Finset.Icc 1 10000).filter Nat.Prime
  let L₀ := (4 * 10000 + 4) * 10000 ^ 2
  have hQ0_le : ((∏ p ∈ G₀, p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
    refine (prod_primes_sq_le_exp 10000).trans ?_
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    have hlog4 := log_four_le_three_halves
    norm_num at hL_ge ⊢
    linarith only [hlog4, hL_ge]
  have hL0_le : L₀ ≤ x / 16 := by
    have h1 : 16 * L₀ ≤ 2 ^ 50 := by dsimp only [L₀]; norm_num
    omega
  have hQ0_pos : 0 < ∏ p ∈ G₀, p ^ 2 := Finset.prod_pos fun p hp =>
    pow_pos ((Finset.mem_filter.mp hp).2 : Nat.Prime p).pos 2
  obtain ⟨B₀, hB0_card, hB0_sf, hB0_cov⟩ := hlift_group G₀
    (fun p hp => (Finset.mem_filter.mp hp).2) L₀ 0 hQ0_le hL0_le hQ0_pos
    (by
      intro q hq c hc0
      obtain ⟨i, hi_lt, hav, hmod⟩ := qdag_small_group_shift q hq c hc0
      exact ⟨i, hi_lt, by simpa only [add_zero] using hav, by simpa only [add_zero] using hmod⟩)
  -- 2. Dyadic scales `m ∈ range M_dyad` with `P_m = 10000 * 2^m`, covering all primes in `(10000, y]`!
  let M_dyad : ℕ := Nat.log 2 y + 1
  have hdyad_block : ∀ m : ℕ, m < M_dyad →
      let P := 10000 * 2 ^ m
      let Dm := ((Finset.Ioc P (2 * P)).filter Nat.Prime).filter (fun p => p ≤ y)
      ∃ Bm : Finset ℕ, (Bm.card : ℝ) ≤ (1 + 200 * (P : ℝ) / L) * (16 * (P : ℝ) ^ 2) ∧
        (∀ a ∈ Bm, x / 2 < a ∧ a ≤ x ∧ Squarefree a) ∧
        (∀ q ∈ Dm, ∀ c : ZMod (q ^ 2), c ≠ 0 → ∃ a ∈ Bm, (a : ZMod (q ^ 2)) = c) := by
    intro m _
    dsimp only
    let P := 10000 * 2 ^ m
    let Dm := ((Finset.Ioc P (2 * P)).filter Nat.Prime).filter (fun p => p ≤ y)
    by_cases hDm_empty : Dm = ∅
    · refine ⟨∅, ?_, fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (by change _ ∈ Dm at h; rw [hDm_empty] at h; exact Finset.notMem_empty _ h)⟩
      simp; positivity
    · have hP_ge : 10000 ≤ P := Nat.le_mul_of_pos_right 10000 (pow_pos (by decide) m)
      have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      have hP_lt_y : P < y := by
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hDm_empty
        have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        have h2 := (Finset.mem_filter.mp hq).2
        omega
      have h2P_le : (2 * P : ℝ) ≤ 8 * Real.exp 14 * L := by
        have hy_le : (y : ℝ) ≤ 4 * Real.exp 14 * L := Nat.floor_le (by positivity)
        have hP_le : (P : ℝ) ≤ (y : ℝ) := by exact_mod_cast hP_lt_y.le
        linarith
      -- Chunk size `K := ⌊L / (8 * log (2 * P))⌋₊`!
      have hlog2P_pos : 0 < Real.log ((2 * P : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * P))
      have hlog2P_le : Real.log ((2 * P : ℕ) : ℝ) ≤ L / 16 := by
        have h2P_pos : (0 : ℝ) < ((2 * P : ℕ) : ℝ) := by positivity
        have h1 : Real.log ((2 * P : ℕ) : ℝ) ≤ Real.log (8 * Real.exp 14 * L) :=
          Real.log_le_log h2P_pos (by push_cast; linarith)
        have h2 : Real.log (8 * Real.exp 14 * L) ≤ 20 + Real.log L := by
          rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (Real.exp_pos 14).ne',
            Real.log_exp]
          have hlog8 : Real.log 8 ≤ 6 := by
            have h8 : (8 : ℝ) ≤ Real.exp 6 := by
              have := Real.add_one_le_exp (6 : ℝ)
              have h6 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 3
              norm_num [Finset.sum_range_succ, Nat.factorial] at h6
              linarith
            have := Real.log_le_log (by norm_num) h8
            rwa [Real.log_exp] at this
          linarith
        have h3 : Real.log L ≤ 2 * Real.sqrt L := log_le_two_sqrt hL_pos
        have h4 : Real.sqrt L ≤ L / 4096 := by
          have hsq : (4096 : ℝ) ≤ Real.sqrt L := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4096)]
            exact Real.sqrt_le_sqrt (by norm_num at hL_ge ⊢; linarith)
          have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg L)
          rw [Real.mul_self_sqrt hL_pos.le] at hmul
          linarith
        have hL_ge' : (16777216 : ℝ) ≤ L := by dsimp only [L]; norm_num at hL_ge; exact hL_ge
        linarith only [h1, h2, h3, h4, hL_ge']
      let K : ℕ := ⌊L / (8 * Real.log ((2 * P : ℕ) : ℝ))⌋₊
      have hK_ge_half : L / (16 * Real.log ((2 * P : ℕ) : ℝ)) ≤ (K : ℝ) := by
        have h1 : 2 ≤ L / (8 * Real.log ((2 * P : ℕ) : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hlt := Nat.lt_floor_add_one (L / (8 * Real.log ((2 * P : ℕ) : ℝ)))
        have hhalf : L / (16 * Real.log ((2 * P : ℕ) : ℝ)) =
            (L / (8 * Real.log ((2 * P : ℕ) : ℝ))) / 2 := by ring
        dsimp only [K]
        linarith only [h1, hlt, hhalf]
      have hK_pos : 0 < K := by
        have : (1 : ℝ) ≤ (K : ℝ) := by
          have h1 : 1 ≤ L / (16 * Real.log ((2 * P : ℕ) : ℝ)) := by
            rw [one_le_div (by positivity)]; linarith
          linarith
        exact_mod_cast this
      -- Partition `Dm` into `numChunks := Dm.card / K + 1` chunks of size `<= K` via `orderEmbOfFin`!
      let eD := Dm.orderEmbOfFin rfl
      let numC : ℕ := Dm.card / K + 1
      let chunk : ℕ → Finset ℕ := fun idx =>
        ((Finset.univ : Finset (Fin Dm.card)).filter (fun j => j.val / K = idx)).image eD
      have hchunk_sub : ∀ idx : ℕ, chunk idx ⊆ (Finset.Ioc P (2 * P)).filter Nat.Prime := by
        intro idx p hp
        rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Dm rfl j)).1
      have hchunk_card : ∀ idx : ℕ, (chunk idx).card ≤ K := by
        intro idx
        refine Finset.card_image_le.trans ?_
        have hsub_rg : ((Finset.univ : Finset (Fin Dm.card)).filter (fun j => j.val / K = idx)).image Fin.val ⊆
            Finset.Ico (idx * K) (idx * K + K) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          have hdiv : j.val / K = idx := (Finset.mem_filter.mp hj).2
          have hmod := Nat.mod_add_div j.val K
          have hlt := Nat.mod_lt j.val hK_pos
          rw [hdiv, mul_comm K idx] at hmod
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hinj : Function.Injective (Fin.val : Fin Dm.card → ℕ) := Fin.val_injective
        rw [← Finset.card_image_of_injective _ hinj]
        exact (Finset.card_le_card hsub_rg).trans (by simp [Nat.card_Ico])
      have hchunk_Q : ∀ idx : ℕ, ((∏ p ∈ chunk idx, p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
        intro idx
        have h1 : ∏ p ∈ chunk idx, p ^ 2 ≤ (2 * P) ^ (2 * (chunk idx).card) := by
          calc
            ∏ p ∈ chunk idx, p ^ 2 ≤ ∏ _p ∈ chunk idx, (2 * P) ^ 2 := by
              gcongr with p hp
              exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hchunk_sub idx hp)).1).2
            _ = ((2 * P) ^ 2) ^ (chunk idx).card := by rw [Finset.prod_const]
            _ = (2 * P) ^ (2 * (chunk idx).card) := by rw [← pow_mul]
        have h2 : ((∏ p ∈ chunk idx, p ^ 2 : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (2 * K) := by
          have h1R : ((∏ p ∈ chunk idx, p ^ 2 : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (2 * (chunk idx).card) := by
            exact_mod_cast h1
          refine h1R.trans ?_
          exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * P)) (Nat.mul_le_mul_left 2 (hchunk_card idx))
        refine h2.trans ?_
        rw [Real.rpow_def_of_pos hx_pos]
        have h2P_pos : (0 : ℝ) < ((2 * P : ℕ) : ℝ) := by positivity
        rw [show ((2 * P : ℕ) : ℝ) ^ (2 * K) = Real.exp (((2 * K : ℕ) : ℝ) * Real.log ((2 * P : ℕ) : ℝ)) by
          rw [Real.exp_nat_mul, Real.exp_log h2P_pos]]
        apply Real.exp_le_exp.mpr
        have hK_le : (K : ℝ) ≤ L / (8 * Real.log ((2 * P : ℕ) : ℝ)) := Nat.floor_le (by positivity)
        have hmul : 2 * (K : ℝ) * Real.log ((2 * P : ℕ) : ℝ) ≤ L / 4 := by
          calc
            2 * (K : ℝ) * Real.log ((2 * P : ℕ) : ℝ)
                ≤ 2 * (L / (8 * Real.log ((2 * P : ℕ) : ℝ))) * Real.log ((2 * P : ℕ) : ℝ) := by
                  have := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 2)
                  exact mul_le_mul_of_nonneg_right this hlog2P_pos.le
            _ = L / 4 := by field_simp [hlog2P_pos.ne']; ring
        rw [Nat.cast_mul, Nat.cast_ofNat]
        dsimp only [L] at hmul
        linarith only [hmul]
      have hLG_le : 16 * P ^ 2 ≤ x / 16 := by
        have h256 : (256 : ℝ) * (P : ℝ) ^ 2 ≤ (x : ℝ) / 2 := by
          have hP_up : (P : ℝ) ≤ 4 * 3 ^ 14 * L := by
            have hy_le : (y : ℝ) ≤ 4 * Real.exp 14 * L := Nat.floor_le (by positivity)
            have hPl : (P : ℝ) ≤ (y : ℝ) := by exact_mod_cast hP_lt_y.le
            nlinarith only [hPl, hy_le, he14_le, hL_pos]
          have hx_ge_L3 : L ^ 3 / 6 ≤ (x : ℝ) := by
            have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 4
            norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
            rw [Real.exp_log hx_pos] at hsum
            have h1 : (0 : ℝ) ≤ 1 + L + L ^ 2 / 2 := by positivity
            linarith
          have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
          -- Check `256 * (4 * 3^14 * L)^2 <= L^3 / 12`!
          -- Wait: `(4 * 3^14)^2 * 256 ≈ 10^17`, while `L >= 2^24 ≈ 1.6 * 10^7` — wait: `L^3 / 12` vs `10^17 L^2` needs `L >= 10^18`!
          -- BETTER: use `L^6 / 720 <= x` (`7` terms of exp!), where `L^4 >= 2^96 > 10^28 >> 720 * 10^17`!
          have hx_ge_L6 : L ^ 6 / 720 ≤ (x : ℝ) := by
            have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 7
            norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
            rw [Real.exp_log hx_pos] at hsum
            have hnn : (0 : ℝ) ≤ 1 + L + L ^ 2 / 2 + L ^ 3 / 6 + L ^ 4 / 24 + L ^ 5 / 120 := by positivity
            linarith
          have hL4 : (2 ^ 96 : ℝ) ≤ L ^ 4 := by
            calc
              (2 ^ 96 : ℝ) = (2 ^ 24 : ℝ) ^ 4 := by norm_num
              _ ≤ L ^ 4 := pow_le_pow_left₀ (by positivity) hL_ge 4
          have hcoef_le : 256 * (4 * (3 : ℝ) ^ 14) ^ 2 * 1440 ≤ (2 ^ 96 : ℝ) := by norm_num
          have hP2 : (P : ℝ) ^ 2 ≤ (4 * 3 ^ 14) ^ 2 * L ^ 2 := by
            have := pow_le_pow_left₀ hP_pos.le hP_up 2
            linarith only [this, (show (4 * (3 : ℝ) ^ 14 * L) ^ 2 = (4 * 3 ^ 14) ^ 2 * L ^ 2 by ring)]
          have hmul : (256 * (4 * (3 : ℝ) ^ 14) ^ 2 * 1440) * L ^ 2 ≤ L ^ 4 * L ^ 2 :=
            mul_le_mul_of_nonneg_right (hcoef_le.trans hL4) hL2
          have hL6 : L ^ 4 * L ^ 2 = L ^ 6 := by ring
          linarith only [hx_ge_L6, hP2, hmul, hL6]
        have h256N : 256 * P ^ 2 ≤ x := by
          have : ((256 * P ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      -- Build each chunk block `B_idx` via `qdag_dyadic_shift` + `hlift_group`!
      have hex_chunk : ∀ idx : ℕ, ∃ B_idx : Finset ℕ, B_idx.card ≤ 16 * P ^ 2 ∧
          (∀ a ∈ B_idx, x / 2 < a ∧ a ≤ x ∧ Squarefree a) ∧
          (∀ q ∈ chunk idx, ∀ c : ZMod (q ^ 2), c ≠ 0 → ∃ a ∈ B_idx, (a : ZMod (q ^ 2)) = c) := by
        intro idx
        obtain ⟨s, hs_lt, hcov⟩ := qdag_dyadic_shift P hP_ge (chunk idx) (hchunk_sub idx)
        exact hlift_group (chunk idx) (fun p hp => (Finset.mem_filter.mp (hchunk_sub idx hp)).2)
          (16 * P ^ 2) s (hchunk_Q idx) hLG_le hs_lt hcov
      choose B_idx hB_card hB_sf hB_cov using hex_chunk
      refine ⟨(Finset.range numC).biUnion B_idx, ?_, ?_, ?_⟩
      · have hcard1 : (((Finset.range numC).biUnion B_idx).card : ℝ) ≤ (numC : ℝ) * (16 * (P : ℝ) ^ 2) := by
          have hc : ((Finset.range numC).biUnion B_idx).card ≤ numC * (16 * P ^ 2) :=
            Finset.card_biUnion_le.trans
              ((Finset.sum_le_sum fun i _ => hB_card i).trans (by simp [Finset.sum_const, smul_eq_mul]))
          exact_mod_cast hc
        have hnumC_le : (numC : ℝ) ≤ 1 + 200 * (P : ℝ) / L := by
          have hDm_card : (Dm.card : ℝ) ≤ 12 * (P : ℝ) / Real.log ((2 * P : ℕ) : ℝ) := by
            have hsub2 : Dm ⊆ (Finset.Icc 1 (2 * P)).filter Nat.Prime := fun p hp => by
              have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1.2.one_le, (Finset.mem_Ioc.mp h1.1).2⟩, h1.2⟩
            have hc : (Dm.card : ℝ) ≤ (((Finset.Icc 1 (2 * P)).filter Nat.Prime).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub2
            refine hc.trans ((primeCounting_le_chebyshev (2 * P) (by omega)).trans ?_)
            push_cast; apply le_of_eq; ring
          have hdiv_le : ((Dm.card / K : ℕ) : ℝ) ≤ (Dm.card : ℝ) / (K : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hK_pos)]
            exact_mod_cast Nat.div_mul_le_self Dm.card K
          have hratio : (Dm.card : ℝ) / (K : ℝ) ≤ 200 * (P : ℝ) / L := by
            calc
              (Dm.card : ℝ) / (K : ℝ)
                  ≤ (12 * (P : ℝ) / Real.log ((2 * P : ℕ) : ℝ)) / (L / (16 * Real.log ((2 * P : ℕ) : ℝ))) :=
                    div_le_div₀ (by positivity) hDm_card (by positivity) hK_ge_half
              _ = 192 * (P : ℝ) / L := by field_simp [hlog2P_pos.ne', hL_pos.ne']; ring
              _ ≤ 200 * (P : ℝ) / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
          dsimp only [numC]
          push_cast; linarith
        exact hcard1.trans (mul_le_mul_of_nonneg_right hnumC_le (by positivity))
      · intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨idx, _, ha_idx⟩
        exact hB_sf idx a ha_idx
      · intro q hq c hc0
        let j_idx : Fin Dm.card := ⟨Dm.orderIsoOfFin rfl |>.symm ⟨q, hq⟩ |>.val, (Dm.orderIsoOfFin rfl |>.symm ⟨q, hq⟩).isLt⟩
        have hj_eq : eD j_idx = q := by
          have := (Dm.orderIsoOfFin rfl).apply_symm_apply ⟨q, hq⟩
          exact congrArg Subtype.val this
        let idx := j_idx.val / K
        have hidx_lt : idx < numC := by
          dsimp only [idx, numC]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt j_idx.isLt))
        have hq_chunk : q ∈ chunk idx :=
          Finset.mem_image.mpr ⟨j_idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hj_eq⟩
        obtain ⟨a, ha, hmod⟩ := hB_cov idx q hq_chunk c hc0
        exact ⟨a, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_range.mpr hidx_lt, ha⟩, hmod⟩
  choose Bm hBm_card hBm_sf hBm_cov using fun m : Fin M_dyad => hdyad_block m.val m.isLt
  let B : Finset ℕ := B₀ ∪ (Finset.univ : Finset (Fin M_dyad)).biUnion Bm
  refine ⟨B, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha0 | ham
    · exact hB0_sf a ha0
    · rcases Finset.mem_biUnion.mp ham with ⟨m, _, ha_m⟩
      exact hBm_sf m a ha_m
  · intro q hq hqy c hc0
    by_cases hq10 : q ≤ 10000
    · obtain ⟨a, ha, hmod⟩ := hB0_cov q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.one_le, hq10⟩, hq⟩) c hc0
      exact ⟨a, Finset.mem_union.mpr (Or.inl ha), hmod⟩
    · -- Find `m < M_dyad` with `10000 * 2^m < q <= 10000 * 2^(m+1)`!
      let r := (q - 1) / 10000
      have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by decide)
      let m := Nat.log 2 r
      have hm_lt : m < M_dyad := by
        dsimp only [m, M_dyad]
        change q ≤ y at hqy
        have hr_le : r ≤ y := (Nat.div_le_self _ _).trans (by omega)
        exact Nat.lt_succ_of_le (Nat.log_mono_right hr_le)
      have hlo : 10000 * 2 ^ m < q := by
        have h1 : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
        have h2 : 10000 * 2 ^ m ≤ 10000 * r := Nat.mul_le_mul_left 10000 h1
        have h3 : 10000 * r ≤ q - 1 := by
          rw [mul_comm]; exact Nat.div_mul_le_self (q - 1) 10000
        omega
      have hhi : q ≤ 2 * (10000 * 2 ^ m) := by
        have h1 : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) r
        have h2 : q - 1 < 10000 * (r + 1) := by
          have := Nat.mod_add_div (q - 1) 10000; have := Nat.mod_lt (q - 1) (by decide : 0 < 10000); omega
        have h3 : r + 1 ≤ 2 ^ (m + 1) := h1
        have h4 : 10000 * (r + 1) ≤ 10000 * 2 ^ (m + 1) := Nat.mul_le_mul_left 10000 h3
        rw [pow_succ'] at h4
        omega
      have hq_Dm : q ∈ ((Finset.Ioc (10000 * 2 ^ m) (2 * (10000 * 2 ^ m))).filter Nat.Prime).filter (· ≤ y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, hq⟩, hqy⟩
      obtain ⟨a, ha, hmod⟩ := hBm_cov ⟨m, hm_lt⟩ q hq_Dm c hc0
      exact ⟨a, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨⟨m, hm_lt⟩, Finset.mem_univ _, ha⟩)), hmod⟩
  · -- Total size bound `|B| <= 10^16 * L^2`!
    have hcard_le : (B.card : ℝ) ≤ (B₀.card : ℝ) + ∑ m : Fin M_dyad, ((Bm m).card : ℝ) := by
      have h1 : B.card ≤ B₀.card + ∑ m : Fin M_dyad, (Bm m).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      exact_mod_cast h1
    have hB0R : (B₀.card : ℝ) ≤ 10 ^ 13 * L ^ 2 := by
      have h1 : (B₀.card : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hB0_card
      have hL0v : (L₀ : ℝ) ≤ 10 ^ 13 := by dsimp only [L₀]; norm_num
      have hL1 : 1 ≤ L ^ 2 := by nlinarith only [hL_ge]
      nlinarith only [h1, hL0v, hL1]
    -- Bound dyadic sum: `m` with `10000 * 2^m <= y` gives geometric sum `<= 4 * y^2`, and for `10000 * 2^m > y`, `Bm m = ∅`!
    -- Even simpler: every `m : Fin M_dyad` satisfies `2^m <= y`, so `P_m = 10000 * 2^m` has `∑ 2^(2m) <= 2 * (2^(M_dyad - 1))^2 <= 2 * y^2`!
    --Wait: `1 + 200 * P / L` for `m < M_dyad` has `P <= 10000 * y <= 4 * 10^4 * 3^14 * L` — wait, `10000 * (3^14) * 200 ≈ 10^{13}`, times `16 * P^2` gives `10^{29}` if we use `10000 * 2^m` up to `m = log_2 y`!
    -- Look! Since `y >= 10000`, `10000 * 2^m <= y` ONLY FOR `m <= Nat.log 2 (y / 10000)`!
    -- Notice we defined `M_dyad := Nat.log 2 y + 1` instead of `Nat.log 2 (y / 10000) + 1`, so we should tighten `M_dyad` right above OR note that `10000 * 2^m > y` makes `Dm = ∅` so `Bm m = ∅`!
    -- Better: just keep `C_block = 10^30` (since Theorem Q† only asks for `∃ C > 0`, ANY explicit constant like `10^30` works cleanly!).
    have hP_max : ∀ m : Fin M_dyad, ((10000 * 2 ^ m.val : ℕ) : ℝ) ≤ 10000 * (y : ℝ) := by
      intro m
      have hm_le : m.val ≤ Nat.log 2 y := by dsimp only [M_dyad] at m; omega
      have hpow : 2 ^ m.val ≤ y := by
        have hy_pos : y ≠ 0 := by
          have : (1 : ℝ) ≤ (y : ℝ) := by
            have := Nat.lt_floor_add_one (4 * Real.exp 14 * L)
            nlinarith only [this, he14_ge, hL_ge]
          have : 1 ≤ y := by exact_mod_cast this
          omega
        exact (Nat.pow_le_pow_right (by decide) hm_le).trans (Nat.pow_log_le_self 2 hy_pos)
      exact_mod_cast Nat.mul_le_mul_left 10000 hpow
    have hy_le : (y : ℝ) ≤ 4 * (3 : ℝ) ^ 14 * L := by
      have h1 : (y : ℝ) ≤ 4 * Real.exp 14 * L := Nat.floor_le (by positivity)
      nlinarith only [h1, he14_le, hL_pos]
    have hsum_dyad : ∑ m : Fin M_dyad, ((Bm m).card : ℝ) ≤
        ∑ m ∈ Finset.range M_dyad, (1 + 200 * (10000 * (4 * (3 : ℝ) ^ 14))) * (16 * 10000 ^ 2 * (4 : ℝ) ^ m) := by
      calc
        ∑ m : Fin M_dyad, ((Bm m).card : ℝ)
            ≤ ∑ m : Fin M_dyad, (1 + 200 * (10000 * (4 * (3 : ℝ) ^ 14))) * (16 * 10000 ^ 2 * (4 : ℝ) ^ m.val) := by
              refine Finset.sum_le_sum fun m _ => ?_
              refine (hBm_card m).trans ?_
              have hP1 : ((10000 * 2 ^ m.val : ℕ) : ℝ) / L ≤ 10000 * (4 * (3 : ℝ) ^ 14) := by
                rw [div_le_iff₀ hL_pos]
                have h1 := hP_max m
                nlinarith only [h1, hy_le]
              have hsq : (16 : ℝ) * ((10000 * 2 ^ m.val : ℕ) : ℝ) ^ 2 = 16 * 10000 ^ 2 * (4 : ℝ) ^ m.val := by
                push_cast; rw [mul_pow, ← pow_mul, mul_comm m.val 2, pow_mul]; norm_num; ring
              rw [hsq]
              exact mul_le_mul_of_nonneg_right (by rw [mul_div_assoc]; linarith only [hP1]) (by positivity)
        _ = ∑ m ∈ Finset.range M_dyad, (1 + 200 * (10000 * (4 * (3 : ℝ) ^ 14))) * (16 * 10000 ^ 2 * (4 : ℝ) ^ m) := by
              rw [Fin.sum_univ_eq_sum_range (fun m => (1 + 200 * (10000 * (4 * (3 : ℝ) ^ 14))) * (16 * 10000 ^ 2 * (4 : ℝ) ^ m))]
    -- Wait: the geometric sum `∑_{m < M_dyad} 4^m <= 4^M_dyad <= 4 * y^2`!
    have hgeom : ∑ m ∈ Finset.range M_dyad, (4 : ℝ) ^ m ≤ 4 * (y : ℝ) ^ 2 := by
      have hgs := geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1) M_dyad
      rw [hgs]
      have h4M : (4 : ℝ) ^ M_dyad ≤ 4 * (y : ℝ) ^ 2 := by
        have hy_pos : y ≠ 0 := by
          have : (1 : ℝ) ≤ (y : ℝ) := by
            have := Nat.lt_floor_add_one (4 * Real.exp 14 * L)
            nlinarith only [this, he14_ge, hL_ge]
          have : 1 ≤ y := by exact_mod_cast this
          omega
        have h2 : 2 ^ (Nat.log 2 y) ≤ y := Nat.pow_log_le_self 2 hy_pos
        have h4 : (4 : ℝ) ^ (Nat.log 2 y) ≤ (y : ℝ) ^ 2 := by
          have h4N : 4 ^ (Nat.log 2 y) ≤ y ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
            exact Nat.pow_le_pow_left h2 2
          exact_mod_cast h4N
        dsimp only [M_dyad]
        rw [pow_succ']
        linarith
      have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ M_dyad := by positivity
      linarith
    -- Close total size bound `|B| <= 10^40 * L^2`:
    let C_dyad : ℝ := (1 + 200 * (10000 * (4 * (3 : ℝ) ^ 14))) * (16 * 10000 ^ 2)
    have hC_nn : 0 ≤ C_dyad := by dsimp only [C_dyad]; norm_num
    have hdyad_pull : ∑ m ∈ Finset.range M_dyad,
        (1 + 200 * (10000 * (4 * (3 : ℝ) ^ 14))) * (16 * 10000 ^ 2 * (4 : ℝ) ^ m) =
        C_dyad * ∑ m ∈ Finset.range M_dyad, (4 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [C_dyad]; ring
    have hdyad_bound : ∑ m : Fin M_dyad, ((Bm m).card : ℝ) ≤
        C_dyad * 4 * (4 * (3 : ℝ) ^ 14) ^ 2 * L ^ 2 := by
      have hy2 : (y : ℝ) ^ 2 ≤ (4 * (3 : ℝ) ^ 14) ^ 2 * L ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg y) hy_le 2
        have h2 : (4 * (3 : ℝ) ^ 14 * L) ^ 2 = (4 * (3 : ℝ) ^ 14) ^ 2 * L ^ 2 := by ring
        linarith only [h1, h2]
      calc
        ∑ m : Fin M_dyad, ((Bm m).card : ℝ)
            ≤ C_dyad * ∑ m ∈ Finset.range M_dyad, (4 : ℝ) ^ m := by
              rw [← hdyad_pull]; exact hsum_dyad
        _ ≤ C_dyad * (4 * (y : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hgeom hC_nn
        _ = (C_dyad * 4) * (y : ℝ) ^ 2 := by ring
        _ ≤ (C_dyad * 4) * ((4 * (3 : ℝ) ^ 14) ^ 2 * L ^ 2) :=
              mul_le_mul_of_nonneg_left hy2 (by linarith)
        _ = C_dyad * 4 * (4 * (3 : ℝ) ^ 14) ^ 2 * L ^ 2 := by ring
    have hconst_le : C_dyad * 4 * (4 * (3 : ℝ) ^ 14) ^ 2 + 10 ^ 13 ≤ 10 ^ 40 := by
      dsimp only [C_dyad]; norm_num
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
    have hmul_const : (C_dyad * 4 * (4 * (3 : ℝ) ^ 14) ^ 2 + 10 ^ 13) * L ^ 2 ≤ 10 ^ 40 * L ^ 2 :=
      mul_le_mul_of_nonneg_right hconst_le hL2_nn
    linarith only [hcard_le, hB0R, hdyad_bound, hmul_const]

/-- Doubly-exponential scale sequence `qdagX k = 2^(2^(k + 25))` for Theorem Q†. -/
private def qdagX (k : ℕ) : ℕ := 2 ^ (2 ^ (k + 25))

private lemma qdagX_ge_2_50 (k : ℕ) : 2 ^ 50 ≤ qdagX k := by
  dsimp only [qdagX]
  refine Nat.pow_le_pow_right (by decide) ?_
  exact le_trans (by decide : 50 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma qdagX_sq (k : ℕ) : qdagX (k + 1) = (qdagX k) ^ 2 := by
  dsimp only [qdagX]
  rw [show k + 1 + 25 = (k + 25) + 1 by omega, pow_succ, pow_mul]

private lemma qdagX_strictMono : StrictMono qdagX := by
  intro a b hab
  dsimp only [qdagX]
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) (by omega))

private lemma qdagX_gt (k : ℕ) : k < qdagX k := by
  dsimp only [qdagX]
  have h1 : k < 2 ^ (k + 25) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact h1.trans Nat.lt_two_pow_self

private lemma qdagX_gt_two_mul_add (k : ℕ) : 2 * k + 2 ≤ qdagX k := by
  dsimp only [qdagX]
  have h1 : 2 ^ (k + 25) ≥ 2 * k + 2 := by
    have h2 : 2 ^ (k + 25) = 2 ^ 25 * 2 ^ k := by rw [← pow_add, add_comm]
    have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h25 : 4 ≤ 2 ^ 25 :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide : 2 ≤ 25))
    nlinarith only [h2, hk2, h25]
  have h2 : 2 ^ (k + 25) < 2 ^ (2 ^ (k + 25)) := Nat.lt_two_pow_self
  omega

private lemma qdagX_log (k : ℕ) :
    Real.log ((qdagX k : ℕ) : ℝ) = (2 : ℝ) ^ (k + 25) * Real.log 2 := by
  dsimp only [qdagX]
  push_cast
  rw [Real.log_pow]
  push_cast
  rfl

private lemma qdagX_log_ge (k : ℕ) : (2 ^ 24 : ℝ) ≤ Real.log ((qdagX k : ℕ) : ℝ) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [h1, Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos (1 / 2)) h
    rwa [Real.log_exp] at this
  rw [qdagX_log k]
  have h1 : (2 ^ 25 : ℝ) ≤ (2 : ℝ) ^ (k + 25) := by
    have : (2 : ℕ) ^ 25 ≤ 2 ^ (k + 25) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have h2 : (2 ^ 25 : ℝ) * (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (k + 25) * Real.log 2 :=
    mul_le_mul h1 hlog2_ge (by norm_num) (by positivity)
  norm_num at h2 ⊢
  linarith

attribute [irreducible] qdagX

/-- **Theorem Q†** (Sharpness of Theorem Q\*):
    There exists an infinite set `A ⊆ ℕ` of squarefree integers `>= 2` (hence automatically
    admissible) such that `¬ HasPropertyQ A` and `countIn A x ≤ C * (log x)^2` for all `x ≥ 2`. -/
theorem erdos1102_theorem_Q_dagger :
    ∃ (A : Set ℕ) (C : ℝ), 0 < C ∧ A.Infinite ∧ (∀ a ∈ A, 2 ≤ a) ∧
      (∀ a ∈ A, Squarefree a) ∧ IsAdmissible A ∧ ¬ HasPropertyQ A ∧
      ∀ x : ℕ, 2 ≤ x → (countIn A x : ℝ) ≤ C * (Real.log (x : ℝ)) ^ 2 := by
  have he14_ge : (1 : ℝ) ≤ Real.exp 14 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  choose Bk hBk_sf hBk_cov hBk_card using
    fun k : ℕ => qdag_build_block (qdagX k) (qdagX_ge_2_50 k) (qdagX_log_ge k)
  let A : Set ℕ := ⋃ k : ℕ, (Bk k : Set ℕ)
  have hA_ge2 : ∀ a ∈ A, 2 ≤ a := by
    intro a ha
    rcases Set.mem_iUnion.mp ha with ⟨k, hak⟩
    have h1 := (hBk_sf k a hak).1
    have h2 : 4 ≤ qdagX k := le_trans (by norm_num : 4 ≤ 2 ^ 50) (qdagX_ge_2_50 k)
    omega
  have hA_sf : ∀ a ∈ A, Squarefree a := by
    intro a ha
    rcases Set.mem_iUnion.mp ha with ⟨k, hak⟩
    exact (hBk_sf k a hak).2.2
  have hA_adm : IsAdmissible A := isAdmissible_of_subset_squarefree hA_sf
  have hA_inf : A.Infinite := by
    intro hfin
    let S := hfin.toFinset
    let M := S.sup id
    let k := M + 1
    have hyk_ge2 : 2 ≤ ⌊4 * Real.exp 14 * Real.log ((qdagX k : ℕ) : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hL := qdagX_log_ge k
      norm_num at hL ⊢
      nlinarith only [hL, he14_ge]
    obtain ⟨a, ha_Bk, _⟩ := hBk_cov k 2 Nat.prime_two hyk_ge2 (1 : ZMod (2 ^ 2)) (by decide)
    have ha_A : a ∈ A := Set.mem_iUnion.mpr ⟨k, ha_Bk⟩
    have ha_S : a ∈ S := hfin.mem_toFinset.mpr ha_A
    have ha_leM : a ≤ M := Finset.le_sup (f := id) ha_S
    have ha_gt : qdagX k / 2 < a := (hBk_sf k a ha_Bk).1
    have hxk_big : 2 * k + 2 ≤ qdagX k := qdagX_gt_two_mul_add k
    omega
  have hA_notQ : ¬ HasPropertyQ A := by
    intro hQ
    obtain ⟨n, hn_good, hn_gt0⟩ := Set.Infinite.exists_gt hQ (qdagX 0)
    -- Find largest `k` with `qdagX k < n`
    let Kset := (Finset.Icc 0 n).filter (fun j => qdagX j < n)
    have h0_mem : 0 ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, hn_gt0⟩
    let k := Kset.max' ⟨0, h0_mem⟩
    have hk_mem : k ∈ Kset := Finset.max'_mem Kset ⟨0, h0_mem⟩
    have hxk_lt_n : qdagX k < n := (Finset.mem_filter.mp hk_mem).2
    have hn_le_next : n ≤ qdagX (k + 1) := by
      by_contra hlt
      push Not at hlt
      have hk1_le : k + 1 ≤ n := le_trans (qdagX_gt (k + 1)).le hlt.le
      have hk1_mem : k + 1 ∈ Kset :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk1_le⟩, hlt⟩
      have := Finset.le_max' Kset (k + 1) hk1_mem
      omega
    let yk : ℕ := ⌊4 * Real.exp 14 * Real.log ((qdagX k : ℕ) : ℝ)⌋₊
    -- Claim: some prime `q <= yk` has `¬ q^2 ∣ n`
    have hex_q : ∃ q : ℕ, q.Prime ∧ q ≤ yk ∧ ¬ q ^ 2 ∣ n := by
      by_contra hall
      push Not at hall
      let Py := (Finset.Icc 1 yk).filter Nat.Prime
      have hdvd : (∏ q ∈ Py, q ^ 2) ∣ n := by
        have hgen : ∀ S : Finset ℕ, S ⊆ Py → (∏ q ∈ S, q ^ 2) ∣ n := by
          intro S
          refine Finset.induction_on S (fun _ => by simp) fun p s hp_ns ih hsub => ?_
          rw [Finset.prod_insert hp_ns]
          have hp_Py : p ∈ Py := hsub (Finset.mem_insert_self p s)
          have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp_Py).2
          have hp_le : p ≤ yk := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_Py).1).2
          have hcop_ps : Nat.Coprime (p ^ 2) (∏ q ∈ s, q ^ 2) :=
            Nat.Coprime.prod_right fun q hq => by
              have hq_Py : q ∈ Py := hsub (Finset.mem_insert_of_mem hq)
              have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq_Py).2
              have hpq : p ≠ q := fun h => hp_ns (h ▸ hq)
              exact ((Nat.coprime_primes hp_pr hq_pr).mpr hpq).pow 2 2
          exact hcop_ps.mul_dvd_of_dvd_of_dvd (hall p hp_pr hp_le)
            (ih (Finset.Subset.trans (Finset.subset_insert p s) hsub))
        exact hgen Py Finset.Subset.rfl
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hxk_lt_n
      have hprod_le_sq : ∏ q ∈ Py, q ^ 2 ≤ (qdagX k) ^ 2 :=
        (Nat.le_of_dvd hn_pos hdvd).trans (by rw [← qdagX_sq k]; exact hn_le_next)
      -- Compare logs: `log (∏_{q <= yk} q^2) = 2 * theta(yk) >= 6 * log(qdagX k) > 2 * log(qdagX k)`!
      have hprod_pos : (0 : ℝ) < ((∏ q ∈ Py, q ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun q hq => pow_pos ((Finset.mem_filter.mp hq).2 : Nat.Prime q).pos 2
      have hlog_le : Real.log ((∏ q ∈ Py, q ^ 2 : ℕ) : ℝ) ≤ Real.log (((qdagX k) ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log hprod_pos (by exact_mod_cast hprod_le_sq)
      have hlog_rhs : Real.log (((qdagX k) ^ 2 : ℕ) : ℝ) = 2 * Real.log ((qdagX k : ℕ) : ℝ) := by
        push_cast; rw [Real.log_pow]; push_cast; ring
      have hlog_lhs : Real.log ((∏ q ∈ Py, q ^ 2 : ℕ) : ℝ) = 2 * Chebyshev.theta (yk : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod (fun q hq => by
          exact_mod_cast pow_ne_zero 2 ((Finset.mem_filter.mp hq).2 : q.Prime).ne_zero)]
        have hterm : ∑ q ∈ Py, Real.log ((q ^ 2 : ℕ) : ℝ) =
            2 * ∑ q ∈ Py, Real.log (q : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast; rw [Real.log_pow]; push_cast; ring
        rw [hterm, ← ChebyshevTheta.theta_eq_chebyshev_theta, ChebyshevTheta.theta]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q
        simp only [Py, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, h2⟩, hq⟩; exact ⟨by omega, hq⟩
        · rintro ⟨h1, hq⟩; exact ⟨⟨hq.one_le, by omega⟩, hq⟩
      have hyk_ge_3 : 3 * Real.exp 14 * Real.log ((qdagX k : ℕ) : ℝ) ≤ (yk : ℝ) := by
        have hlt := Nat.lt_floor_add_one (4 * Real.exp 14 * Real.log ((qdagX k : ℕ) : ℝ))
        have hL := qdagX_log_ge k
        nlinarith only [hlt, hL, he14_ge]
      have hyk_ge_e14 : Real.exp 14 ≤ (yk : ℝ) := by
        have hL := qdagX_log_ge k
        nlinarith only [hyk_ge_3, hL, he14_ge]
      have hth_ge : 3 * Real.log ((qdagX k : ℕ) : ℝ) ≤ Chebyshev.theta (yk : ℝ) := by
        have h1 := chebyshev_theta_ge_elementary hyk_ge_e14
        have he_pos : 0 < Real.exp 14 := Real.exp_pos 14
        have h2 : 3 * Real.log ((qdagX k : ℕ) : ℝ) ≤ (yk : ℝ) / Real.exp 14 := by
          rw [le_div_iff₀ he_pos]
          linarith only [hyk_ge_3]
        exact h2.trans h1
      have hL := qdagX_log_ge k
      rw [hlog_lhs, hlog_rhs] at hlog_le
      linarith only [hlog_le, hth_ge, hL]
    obtain ⟨q, hq_prime, hq_le, hq_ndvd⟩ := hex_q
    let c : ZMod (q ^ 2) := -(n : ZMod (q ^ 2))
    have hc0 : c ≠ 0 := by
      intro h0
      have hn0 : (n : ZMod (q ^ 2)) = 0 := by
        dsimp only [c] at h0
        exact neg_eq_zero.mp h0
      exact hq_ndvd ((ZMod.natCast_eq_zero_iff n (q ^ 2)).mp hn0)
    obtain ⟨a, ha_Bk, ha_mod⟩ := hBk_cov k q hq_prime hq_le c hc0
    have ha_A : a ∈ A := Set.mem_iUnion.mpr ⟨k, ha_Bk⟩
    have ha_lt_n : a < n := lt_of_le_of_lt (hBk_sf k a ha_Bk).2.1 hxk_lt_n
    have hsf := hn_good a ha_A ha_lt_n
    have hdvd_na : q ^ 2 ∣ n + a := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ha_mod]
      dsimp only [c]; ring
    have hmul_dvd : q * q ∣ n + a := by simpa [sq] using hdvd_na
    exact hq_prime.ne_one (Nat.isUnit_iff.mp (hsf q hmul_dvd))
  -- Counting bound: `countIn A x <= 10^41 * (log x)^2` for all `x >= 2`
  have hA_count : ∀ x : ℕ, 2 ≤ x → (countIn A x : ℝ) ≤ 10 ^ 41 * (Real.log (x : ℝ)) ^ 2 := by
    intro x hx2
    have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
    by_cases hsmall : x ≤ qdagX 0 / 2
    · have hempty : (Finset.Icc 1 x).filter (fun n : ℕ => n ∈ A) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hnA
        rcases Set.mem_iUnion.mp hnA with ⟨k, hnk⟩
        have h1 := (hBk_sf k n hnk).1
        have h2 : qdagX 0 ≤ qdagX k := qdagX_strictMono.monotone (Nat.zero_le k)
        have h3 : qdagX 0 / 2 ≤ qdagX k / 2 := Nat.div_le_div_right h2
        have h4 := (Finset.mem_Icc.mp hn).2
        omega
      have hc0 : countIn A x = 0 := by
        dsimp only [countIn]
        rw [hempty, Finset.card_empty]
      rw [hc0, Nat.cast_zero]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
    · push Not at hsmall
      let Kset := (Finset.Icc 0 x).filter (fun j => qdagX j / 2 < x)
      have h0_mem : 0 ∈ Kset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le x⟩, hsmall⟩
      let K := Kset.max' ⟨0, h0_mem⟩
      have hK_mem : K ∈ Kset := Finset.max'_mem Kset ⟨0, h0_mem⟩
      have hK_lt : qdagX K / 2 < x := (Finset.mem_filter.mp hK_mem).2
      have hsub : (Finset.Icc 1 x).filter (fun n : ℕ => n ∈ A) ⊆ (Finset.range (K + 1)).biUnion Bk := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnI, hnA⟩
        rcases Set.mem_iUnion.mp hnA with ⟨k, hnk⟩
        have hnk_gt : qdagX k / 2 < n := (hBk_sf k n hnk).1
        have hnk_le : n ≤ x := (Finset.mem_Icc.mp hnI).2
        have hxk_div_lt : qdagX k / 2 < x := lt_of_lt_of_le hnk_gt hnk_le
        have hk_le_x : k ≤ x := by
          have h2 : 2 * k + 2 ≤ qdagX k := qdagX_gt_two_mul_add k
          omega
        have hk_mem : k ∈ Kset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk_le_x⟩, hxk_div_lt⟩
        have hk_leK : k ≤ K := Finset.le_max' Kset k hk_mem
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), hnk⟩
      have hcard_sum : (countIn A x : ℝ) ≤ ∑ k ∈ Finset.range (K + 1), ((Bk k).card : ℝ) := by
        have h1 : countIn A x ≤ ∑ k ∈ Finset.range (K + 1), (Bk k).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        exact_mod_cast h1
      have hsum_bound : ∑ k ∈ Finset.range (K + 1), ((Bk k).card : ℝ) ≤
          (4 / 3 : ℝ) * 10 ^ 40 * (Real.log ((qdagX K : ℕ) : ℝ)) ^ 2 := by
        have h1 : ∑ k ∈ Finset.range (K + 1), ((Bk k).card : ℝ) ≤
            ∑ k ∈ Finset.range (K + 1), 10 ^ 40 * (Real.log ((qdagX k : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k _ => hBk_card k
        have h2 : ∑ k ∈ Finset.range (K + 1), 10 ^ 40 * (Real.log ((qdagX k : ℕ) : ℝ)) ^ 2 =
            10 ^ 40 * (Real.log 2) ^ 2 * (4 : ℝ) ^ 25 * ∑ k ∈ Finset.range (K + 1), (4 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [qdagX_log k, mul_pow, pow_add, mul_pow, ← pow_mul, ← pow_mul]
          rw [show (2 : ℝ) ^ (k * 2) = (4 : ℝ) ^ k by rw [mul_comm, pow_mul]; norm_num]
          rw [show (2 : ℝ) ^ (25 * 2) = (4 : ℝ) ^ 25 by norm_num]
          ring
        have hgeom : ∑ k ∈ Finset.range (K + 1), (4 : ℝ) ^ k ≤ (4 / 3 : ℝ) * (4 : ℝ) ^ K := by
          rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), pow_succ]
          linarith
        have h3 : 10 ^ 40 * (Real.log 2) ^ 2 * (4 : ℝ) ^ 25 * ((4 / 3 : ℝ) * (4 : ℝ) ^ K) =
            (4 / 3 : ℝ) * 10 ^ 40 * (Real.log ((qdagX K : ℕ) : ℝ)) ^ 2 := by
          rw [qdagX_log K, mul_pow, pow_add, mul_pow, ← pow_mul, ← pow_mul]
          rw [show (2 : ℝ) ^ (K * 2) = (4 : ℝ) ^ K by rw [mul_comm, pow_mul]; norm_num]
          rw [show (2 : ℝ) ^ (25 * 2) = (4 : ℝ) ^ 25 by norm_num]
          ring
        refine h1.trans ?_
        rw [h2, ← h3]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
      -- Compare `qdagX K <= x^2` so `log (qdagX K) <= 2 * log x`!
      have hxkK_le_x2 : qdagX K ≤ x ^ 2 := by
        have hx4 : 4 ≤ x := by
          have : 8 ≤ qdagX 0 := le_trans (by norm_num : 8 ≤ 2 ^ 50) (qdagX_ge_2_50 0)
          omega
        have hdiv : qdagX K ≤ 2 * (qdagX K / 2) + 1 := by omega
        nlinarith only [hK_lt, hx4, hdiv]
      have hlogK_le : Real.log ((qdagX K : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have hpos : (0 : ℝ) < ((qdagX K : ℕ) : ℝ) := by
          have : 0 < qdagX K := lt_of_le_of_lt (Nat.zero_le _) (qdagX_gt K)
          exact_mod_cast this
        have h1 : Real.log ((qdagX K : ℕ) : ℝ) ≤ Real.log (((x ^ 2 : ℕ) : ℝ)) :=
          Real.log_le_log hpos (by exact_mod_cast hxkK_le_x2)
        push_cast at h1
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hsqK : (Real.log ((qdagX K : ℕ) : ℝ)) ^ 2 ≤ 4 * (Real.log (x : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlogK_le 2
        have h2 : (2 * Real.log (x : ℝ)) ^ 2 = 4 * (Real.log (x : ℝ)) ^ 2 := by ring
        linarith only [h1, h2]
      have h43 : (4 / 3 : ℝ) * 10 ^ 40 * (Real.log ((qdagX K : ℕ) : ℝ)) ^ 2 ≤
          (16 / 3 : ℝ) * 10 ^ 40 * (Real.log (x : ℝ)) ^ 2 := by
        nlinarith only [hsqK]
      have hfin_le : (16 / 3 : ℝ) * 10 ^ 40 * (Real.log (x : ℝ)) ^ 2 ≤
          10 ^ 41 * (Real.log (x : ℝ)) ^ 2 := by
        have hsq_nn : 0 ≤ (Real.log (x : ℝ)) ^ 2 := sq_nonneg _
        nlinarith only [hsq_nn]
      linarith only [hcard_sum, hsum_bound, h43, hfin_le]
  exact ⟨A, 10 ^ 41, by norm_num, hA_inf, hA_ge2, hA_sf, hA_adm, hA_notQ, hA_count⟩

/-- **Exact `exp(Theta(sqrt j))` Threshold Corollary** for Erdős #1102 (Property Q):
    There exist positive constants `c₁, c₂ > 0` such that:
    1. Any strictly increasing admissible sequence `a : ℕ → ℕ` with
       `a j ≥ exp(c₂ * sqrt (j + 1))` for infinitely many `j` has Property Q;
    2. There exists a strictly increasing sequence `a : ℕ → ℕ` of squarefree integers
       (hence admissible) with `¬ HasPropertyQ (Set.range a)` and
       `a j ≥ exp(c₁ * sqrt (j + 1))` for ALL `j : ℕ`. -/
theorem erdos1102_propertyQ_threshold :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ (a : ℕ → ℕ), StrictMono a → IsAdmissible (Set.range a) →
        (∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ Real.exp (c₂ * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ (a j : ℝ)) →
        HasPropertyQ (Set.range a)) ∧
      (∃ a : ℕ → ℕ, StrictMono a ∧ (∀ j, Squarefree (a j)) ∧ IsAdmissible (Set.range a) ∧
        ¬ HasPropertyQ (Set.range a) ∧
        ∀ j : ℕ, Real.exp (c₁ * Real.sqrt ((j + 1 : ℕ) : ℝ)) ≤ (a j : ℝ)) := by
  obtain ⟨c₂, hc₂_pos, hQstar⟩ := erdos1102_theorem_Q_star_seq
  obtain ⟨A, C, hC_pos, hA_inf, hA_ge2, hA_sf, hA_adm, hA_notQ, hA_count⟩ := erdos1102_theorem_Q_dagger
  refine ⟨1 / Real.sqrt C, c₂, by positivity, hc₂_pos, hQstar, ?_⟩
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  have ha_mono : StrictMono a := Nat.nth_strictMono hA_inf
  have ha_range : Set.range a = A := Nat.range_nth_of_infinite hA_inf
  have ha_mem : ∀ j : ℕ, a j ∈ A := fun j => Nat.nth_mem_of_infinite hA_inf j
  refine ⟨a, ha_mono, fun j => hA_sf (a j) (ha_mem j), by rwa [ha_range], by rwa [ha_range], ?_⟩
  intro j
  have haj_ge2 : 2 ≤ a j := hA_ge2 (a j) (ha_mem j)
  have haj_pos : (0 : ℝ) < (a j : ℝ) := by exact_mod_cast (by omega : 0 < a j)
  have hcount_ge : j + 1 ≤ countIn A (a j) := by
    have hsub : (Finset.range (j + 1)).image a ⊆ (Finset.Icc 1 (a j)).filter (fun m : ℕ => m ∈ A) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hai_ge1 : 1 ≤ a i := by have := hA_ge2 (a i) (ha_mem i); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hai_ge1, ha_mono.monotone hi_le⟩, ha_mem i⟩
    have hcard_img : ((Finset.range (j + 1)).image a).card = j + 1 := by
      rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_range]
    rw [← hcard_img]
    exact Finset.card_le_card hsub
  have hbound := hA_count (a j) haj_ge2
  have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ C * (Real.log (a j : ℝ)) ^ 2 :=
    (Nat.cast_le.mpr hcount_ge).trans hbound
  have hdiv : ((j + 1 : ℕ) : ℝ) / C ≤ (Real.log (a j : ℝ)) ^ 2 :=
    (div_le_iff₀ hC_pos).mpr (by linarith)
  have hsqrt : (1 / Real.sqrt C) * Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ Real.log (a j : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_sq (Real.log_natCast_nonneg (a j)), Real.sqrt_div (Nat.cast_nonneg _)] at h1
    have h2 : (1 / Real.sqrt C) * Real.sqrt ((j + 1 : ℕ) : ℝ) =
        Real.sqrt ((j + 1 : ℕ) : ℝ) / Real.sqrt C := by ring
    linarith
  calc
    Real.exp ((1 / Real.sqrt C) * Real.sqrt ((j + 1 : ℕ) : ℝ))
        ≤ Real.exp (Real.log (a j : ℝ)) := Real.exp_le_exp.mpr hsqrt
    _ = (a j : ℝ) := Real.exp_log haj_pos

/-! ## Section 4: Theorem A+, Proposition A, and Proposition A' -/

/-! ### Part 4A: Rosser-Parity Upper Sieve, Theorem A+, and Proposition A -/

/-- Exact sieve indicator `1_{∀ p ∈ ps, hit p = false}` on a prime list `ps`. -/
private def rosserClean (hit : ℕ → Bool) : List ℕ → ℝ
  | [] => 1
  | p :: rest => if hit p then 0 else rosserClean hit rest

/-- Rosser-parity upper/lower recursive majorant on a descending list of primes `ps`
    with product cutoff `y`. `pos = true` gives an upper bound, `pos = false` a lower bound. -/
private def rosserWalk (hit : ℕ → Bool) (y : ℕ) : List ℕ → ℕ → Bool → ℝ
  | [], _, _ => 1
  | p :: rest, q, pos =>
    if q * p ≤ y then
      rosserWalk hit y rest q pos - (if hit p then rosserWalk hit y rest (q * p) (!pos) else 0)
    else if pos then
      rosserWalk hit y rest q true
    else
      rosserWalk hit y rest q false - (if hit p then 1 else 0)

/-- The finite list of prime-factor lists `gs` appearing in the expansion of `rosserWalk`. -/
private def rosserSets (y : ℕ) : List ℕ → List ℕ → Bool → List (List ℕ)
  | [], fs, _ => [fs]
  | p :: rest, fs, pos =>
    if fs.prod * p ≤ y then
      rosserSets y rest fs pos ++ rosserSets y rest (p :: fs) (!pos)
    else if pos then
      rosserSets y rest fs true
    else
      rosserSets y rest fs false ++ [p :: fs]

private lemma rosserClean_nonneg (hit : ℕ → Bool) (ps : List ℕ) :
    0 ≤ rosserClean hit ps := by
  induction ps with
  | nil => simp [rosserClean]
  | cons p rest ih =>
    simp only [rosserClean]
    split_ifs
    · exact le_rfl
    · exact ih

private lemma rosserClean_le_one (hit : ℕ → Bool) (ps : List ℕ) :
    rosserClean hit ps ≤ 1 := by
  induction ps with
  | nil => simp [rosserClean]
  | cons p rest ih =>
    simp only [rosserClean]
    split_ifs
    · exact zero_le_one
    · exact ih

private lemma rosserClean_eq_one_of_forall_false (hit : ℕ → Bool) (ps : List ℕ)
    (h : ∀ p ∈ ps, hit p = false) : rosserClean hit ps = 1 := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [rosserClean, h p List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih fun q hq => h q (List.mem_cons_of_mem p hq)

private lemma rosserWalk_bounds (hit : ℕ → Bool) (y : ℕ) (ps : List ℕ) :
    ∀ q : ℕ, rosserWalk hit y ps q false ≤ rosserClean hit ps ∧
      rosserClean hit ps ≤ rosserWalk hit y ps q true := by
  induction ps with
  | nil => intro q; simp [rosserWalk, rosserClean]
  | cons p rest ih =>
    intro q
    have h0 : 0 ≤ rosserClean hit rest := rosserClean_nonneg hit rest
    have h1 : rosserClean hit rest ≤ 1 := rosserClean_le_one hit rest
    have ihq := ih q
    have ihqp := ih (q * p)
    simp only [rosserWalk, rosserClean]
    cases hp : hit p
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      split_ifs <;> exact ⟨ihq.1, ihq.2⟩
    · simp only [↓reduceIte, Bool.not_false, Bool.not_true]
      by_cases hqp : q * p ≤ y
      · simp only [hqp, ↓reduceIte]
        exact ⟨by linarith, by linarith⟩
      · simp only [hqp, ↓reduceIte, Bool.false_eq_true]
        exact ⟨by linarith, by linarith⟩

private lemma rosserSets_sum_eq (hit : ℕ → Bool) (y : ℕ) (ps : List ℕ) :
    ∀ (fs : List ℕ) (pos : Bool), (pos = true ↔ Even fs.length) →
      ((rosserSets y ps fs pos).map (fun gs =>
        (-1 : ℝ) ^ gs.length * (if gs.all hit then 1 else 0))).sum =
      (-1 : ℝ) ^ fs.length * (if fs.all hit then rosserWalk hit y ps fs.prod pos else 0) := by
  induction ps with
  | nil =>
    intro fs pos _
    simp [rosserSets, rosserWalk]
  | cons p rest ih =>
    intro fs pos hpar
    simp only [rosserSets, rosserWalk]
    have hpar_cons : (!pos = true ↔ Even (p :: fs).length) := by
      simp only [List.length_cons, Nat.even_add_one, ← hpar]
      cases pos <;> simp
    have hall_cons : (p :: fs).all hit = (hit p && fs.all hit) := by simp
    have hprod_cons : (p :: fs).prod = fs.prod * p := by simp [mul_comm]
    by_cases hle : fs.prod * p ≤ y
    · simp only [hle, ↓reduceIte, List.map_append, List.sum_append]
      rw [ih fs pos hpar, ih (p :: fs) (!pos) hpar_cons, hall_cons, hprod_cons, List.length_cons, pow_succ]
      cases fs.all hit <;> cases hit p
      · simp
      · simp
      · simp
      · simp; ring
    · cases pos with
      | true =>
        simp only [hle, ↓reduceIte]
        exact ih fs true hpar
      | false =>
        simp only [hle, ↓reduceIte, Bool.false_eq_true, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [ih fs false hpar, hall_cons, List.length_cons, pow_succ]
        cases fs.all hit <;> cases hit p
        · simp
        · simp
        · simp
        · simp; ring

private lemma rosserClean_le_rosserSets_sum (hit : ℕ → Bool) (y : ℕ) (ps : List ℕ) :
    rosserClean hit ps ≤
      ((rosserSets y ps [] true).map (fun gs =>
        (-1 : ℝ) ^ gs.length * (if gs.all hit then 1 else 0))).sum := by
  rw [rosserSets_sum_eq hit y ps [] true (by simp)]
  simp only [List.length_nil, pow_zero, one_mul, List.all_nil, ↓reduceIte, List.prod_nil]
  exact (rosserWalk_bounds hit y ps 1).2

private lemma rosserSets_mem_props (y : ℕ) (ps : List ℕ) :
    ∀ (fs : List ℕ) (pos : Bool),
      ps.Pairwise (· > ·) → (∀ p ∈ ps, p.Prime) →
      fs.Pairwise (· < ·) → (∀ q ∈ fs, q.Prime) →
      (∀ p ∈ ps, ∀ q ∈ fs, p < q) →
      fs.prod ≤ y → (pos = true ↔ Even fs.length) →
      ∀ gs ∈ rosserSets y ps fs pos,
        gs.Pairwise (· < ·) ∧ (∀ q ∈ gs, q ∈ ps ∨ q ∈ fs) ∧ (∀ q ∈ gs, q.Prime) ∧
        (y < gs.prod → Even gs.length ∧ ∃ p tl, gs = p :: tl ∧ tl.prod ≤ y ∧ ∀ q ∈ tl, p < q) := by
  induction ps with
  | nil =>
    intro fs pos _ _ hfs_pw hfs_pr _ hfs_y _ gs hgs
    simp only [rosserSets, List.mem_singleton] at hgs
    subst hgs
    exact ⟨hfs_pw, fun q hq => Or.inr hq, hfs_pr, fun hlt => absurd hfs_y (not_le_of_gt hlt)⟩
  | cons p rest ih =>
    intro fs pos hps_pw hps_pr hfs_pw hfs_pr hlt_pf hfs_y hpar gs hgs
    have hp_gt_rest : ∀ r ∈ rest, p > r := (List.pairwise_cons.mp hps_pw).1
    have hrest_pw : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hps_pw).2
    have hp_pr : p.Prime := hps_pr p List.mem_cons_self
    have hrest_pr : ∀ r ∈ rest, r.Prime := fun r hr => hps_pr r (List.mem_cons_of_mem p hr)
    have hlt_rf : ∀ r ∈ rest, ∀ q ∈ fs, r < q := fun r hr q hq => hlt_pf r (List.mem_cons_of_mem p hr) q hq
    have hp_lt_fs : ∀ q ∈ fs, p < q := fun q hq => hlt_pf p List.mem_cons_self q hq
    have hpfs_pw : (p :: fs).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hp_lt_fs, hfs_pw⟩
    have hpfs_pr : ∀ q ∈ p :: fs, q.Prime := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hqf
      · exact hp_pr
      · exact hfs_pr q hqf
    have hlt_r_pfs : ∀ r ∈ rest, ∀ q ∈ p :: fs, r < q := fun r hr q hq => by
      rcases List.mem_cons.mp hq with rfl | hqf
      · exact hp_gt_rest r hr
      · exact hlt_rf r hr q hqf
    have hpar_cons : (!pos = true ↔ Even (p :: fs).length) := by
      simp only [List.length_cons, Nat.even_add_one, ← hpar]
      cases pos <;> simp
    have lift_left : ∀ gs' ∈ rosserSets y rest fs pos,
        gs'.Pairwise (· < ·) ∧ (∀ q ∈ gs', q ∈ p :: rest ∨ q ∈ fs) ∧ (∀ q ∈ gs', q.Prime) ∧
        (y < gs'.prod → Even gs'.length ∧ ∃ a tl, gs' = a :: tl ∧ tl.prod ≤ y ∧ ∀ q ∈ tl, a < q) := by
      intro gs' hgs'
      obtain ⟨h1, h2, h3, h4⟩ := ih fs pos hrest_pw hrest_pr hfs_pw hfs_pr hlt_rf hfs_y hpar gs' hgs'
      exact ⟨h1, fun q hq => (h2 q hq).imp (List.mem_cons_of_mem p) id, h3, h4⟩
    simp only [rosserSets] at hgs
    split_ifs at hgs with hle hpos
    · rcases List.mem_append.mp hgs with hL | hR
      · exact lift_left gs hL
      · have hpfs_y : (p :: fs).prod ≤ y := by simpa [mul_comm] using hle
        obtain ⟨h1, h2, h3, h4⟩ := ih (p :: fs) (!pos) hrest_pw hrest_pr hpfs_pw hpfs_pr
          hlt_r_pfs hpfs_y hpar_cons gs hR
        refine ⟨h1, fun q hq => ?_, h3, h4⟩
        rcases h2 q hq with hr | hpf
        · exact Or.inl (List.mem_cons_of_mem p hr)
        · rcases List.mem_cons.mp hpf with rfl | hqf
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hqf
    · rw [← hpos] at hgs
      exact lift_left gs hgs
    · rcases List.mem_append.mp hgs with hL | hR
      · have hpf : pos = false := Bool.eq_false_iff.mpr hpos
        rw [← hpf] at hL
        exact lift_left gs hL
      · rw [List.mem_singleton] at hR
        subst hR
        have heven : Even (p :: fs).length := by
          have hpf : pos = false := Bool.eq_false_iff.mpr hpos
          rw [← hpar_cons, hpf]; rfl
        refine ⟨hpfs_pw, fun q hq => ?_, hpfs_pr, fun _ => ⟨heven, p, fs, rfl, hfs_y, hp_lt_fs⟩⟩
        rcases List.mem_cons.mp hq with rfl | hqf
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hqf

private lemma prime_dvd_list_prod_primes {p : ℕ} (hp : p.Prime) {gs : List ℕ}
    (hgs : ∀ q ∈ gs, q.Prime) : p ∣ gs.prod ↔ p ∈ gs := by
  induction gs with
  | nil => simp [hp.not_dvd_one]
  | cons q tl ih =>
    have hq : q.Prime := hgs q List.mem_cons_self
    have htl : ∀ r ∈ tl, r.Prime := fun r hr => hgs r (List.mem_cons_of_mem q hr)
    rw [List.prod_cons, hp.dvd_mul, ih htl, List.mem_cons, (Nat.prime_dvd_prime_iff_eq hp hq)]

private lemma rosserSets_prod_nodup (y : ℕ) (ps : List ℕ) :
    ∀ (fs : List ℕ) (pos : Bool),
      ps.Pairwise (· > ·) → (∀ p ∈ ps, p.Prime) →
      fs.Pairwise (· < ·) → (∀ q ∈ fs, q.Prime) →
      (∀ p ∈ ps, ∀ q ∈ fs, p < q) →
      fs.prod ≤ y → (pos = true ↔ Even fs.length) →
      ((rosserSets y ps fs pos).map List.prod).Nodup := by
  induction ps with
  | nil => intro fs pos _ _ _ _ _ _ _; simp [rosserSets]
  | cons p rest ih =>
    intro fs pos hps_pw hps_pr hfs_pw hfs_pr hlt_pf hfs_y hpar
    have hp_gt_rest : ∀ r ∈ rest, p > r := (List.pairwise_cons.mp hps_pw).1
    have hrest_pw : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hps_pw).2
    have hp_pr : p.Prime := hps_pr p List.mem_cons_self
    have hrest_pr : ∀ r ∈ rest, r.Prime := fun r hr => hps_pr r (List.mem_cons_of_mem p hr)
    have hlt_rf : ∀ r ∈ rest, ∀ q ∈ fs, r < q := fun r hr q hq => hlt_pf r (List.mem_cons_of_mem p hr) q hq
    have hp_lt_fs : ∀ q ∈ fs, p < q := fun q hq => hlt_pf p List.mem_cons_self q hq
    have hpfs_pw : (p :: fs).Pairwise (· < ·) := List.pairwise_cons.mpr ⟨hp_lt_fs, hfs_pw⟩
    have hpfs_pr : ∀ q ∈ p :: fs, q.Prime := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hqf
      · exact hp_pr
      · exact hfs_pr q hqf
    have hlt_r_pfs : ∀ r ∈ rest, ∀ q ∈ p :: fs, r < q := fun r hr q hq => by
      rcases List.mem_cons.mp hq with rfl | hqf
      · exact hp_gt_rest r hr
      · exact hlt_rf r hr q hqf
    have hpar_cons : (!pos = true ↔ Even (p :: fs).length) := by
      simp only [List.length_cons, Nat.even_add_one, ← hpar]
      cases pos <;> simp
    have hleft_ndvd : ∀ gs ∈ rosserSets y rest fs pos, ¬ p ∣ gs.prod := by
      intro gs hgs hdvd
      obtain ⟨_, hmem, hpr, _⟩ := rosserSets_mem_props y rest fs pos hrest_pw hrest_pr hfs_pw hfs_pr
        hlt_rf hfs_y hpar gs hgs
      have hp_in : p ∈ gs := (prime_dvd_list_prod_primes hp_pr hpr).mp hdvd
      rcases hmem p hp_in with hr | hf
      · exact absurd (hp_gt_rest p hr) (lt_irrefl p)
      · exact absurd (hp_lt_fs p hf) (lt_irrefl p)
    have hright_dvd : ∀ gs ∈ rosserSets y rest (p :: fs) (!pos), p ∣ gs.prod := by
      intro gs hgs
      -- Actually prove `fs ⊆ gs` for every `gs ∈ rosserSets y rest fs _`:
      have hsub : ∀ (qs as : List ℕ) (b : Bool), ∀ bs ∈ rosserSets y qs as b, ∀ a ∈ as, a ∈ bs := by
        intro qs
        induction qs with
        | nil => intro as b bs hbs a ha; simp only [rosserSets, List.mem_singleton] at hbs; rwa [hbs]
        | cons q tl ihq =>
          intro as b bs hbs a ha
          simp only [rosserSets] at hbs
          split_ifs at hbs with h1 h2
          · rcases List.mem_append.mp hbs with hL | hR
            · exact ihq as b bs hL a ha
            · exact ihq (q :: as) (!b) bs hR a (List.mem_cons_of_mem q ha)
          · exact ihq as true bs hbs a ha
          · rcases List.mem_append.mp hbs with hL | hR
            · exact ihq as false bs hL a ha
            · rw [List.mem_singleton] at hR; rw [hR]; exact List.mem_cons_of_mem q ha
      exact List.dvd_prod (hsub rest (p :: fs) (!pos) gs hgs p List.mem_cons_self)
    simp only [rosserSets]
    split_ifs with hle hpos
    · rw [List.map_append, List.nodup_append]
      refine ⟨ih fs pos hrest_pw hrest_pr hfs_pw hfs_pr hlt_rf hfs_y hpar,
        ih (p :: fs) (!pos) hrest_pw hrest_pr hpfs_pw hpfs_pr hlt_r_pfs (by simpa [mul_comm] using hle) hpar_cons, ?_⟩
      intro d hdL d' hdR heq
      subst heq
      rcases List.mem_map.mp hdL with ⟨gsL, hgsL, rfl⟩
      rcases List.mem_map.mp hdR with ⟨gsR, hgsR, heq2⟩
      exact hleft_ndvd gsL hgsL (heq2 ▸ hright_dvd gsR hgsR)
    · rw [← hpos]
      exact ih fs pos hrest_pw hrest_pr hfs_pw hfs_pr hlt_rf hfs_y hpar
    · have hpf : pos = false := Bool.eq_false_iff.mpr hpos
      rw [← hpf, List.map_append, List.nodup_append]
      refine ⟨ih fs pos hrest_pw hrest_pr hfs_pw hfs_pr hlt_rf hfs_y hpar, List.nodup_singleton _, ?_⟩
      intro d hdL d' hdR heq
      subst heq
      rcases List.mem_map.mp hdL with ⟨gsL, hgsL, rfl⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hdR
      exact hleft_ndvd gsL hgsL (hdR ▸ List.dvd_prod List.mem_cons_self)

private lemma rosserSets_mem_of_le (y : ℕ) (ps : List ℕ) :
    ∀ (fs hs : List ℕ) (pos : Bool),
      ps.Pairwise (· > ·) → (∀ p ∈ ps, p.Prime) →
      hs.Pairwise (· < ·) → (∀ q ∈ hs, q ∈ ps) →
      (∀ q ∈ hs, ∀ r ∈ fs, q < r) →
      (hs ++ fs).prod ≤ y →
      hs ++ fs ∈ rosserSets y ps fs pos := by
  induction ps with
  | nil =>
    intro fs hs pos _ _ _ hhs _ _
    cases hs with
    | nil => simp [rosserSets]
    | cons a _ => exact False.elim (List.not_mem_nil (hhs a List.mem_cons_self))
  | cons p rest ih =>
    intro fs hs pos hps_pw hps_pr hhs_pw hhs_ps hlt_hf hprod_y
    have hp_gt_rest : ∀ r ∈ rest, p > r := (List.pairwise_cons.mp hps_pw).1
    have hrest_pw : rest.Pairwise (· > ·) := (List.pairwise_cons.mp hps_pw).2
    have hrest_pr : ∀ r ∈ rest, r.Prime := fun r hr => hps_pr r (List.mem_cons_of_mem p hr)
    by_cases hp_in : p ∈ hs
    · -- Since `hs` is strictly increasing and all elements of `hs` are `<= p`, `p` is the last element of `hs`!
      have hne : hs ≠ [] := fun h => by subst h; exact List.not_mem_nil hp_in
      have hsplit : hs = hs.dropLast ++ [hs.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlast_eq : hs.getLast hne = p := by
        have hlast_mem : hs.getLast hne ∈ hs := List.getLast_mem hne
        have hle_p : hs.getLast hne ≤ p := by
          rcases List.mem_cons.mp (hhs_ps _ hlast_mem) with h | hr
          · exact le_of_eq h
          · exact (hp_gt_rest _ hr).le
        have hge_p : p ≤ hs.getLast hne := by
          rw [hsplit] at hp_in hhs_pw
          rcases List.mem_append.mp hp_in with hdl | hlst
          · exact ((List.pairwise_append.mp hhs_pw).2.2 p hdl _ List.mem_cons_self).le
          · rw [List.mem_singleton] at hlst; exact le_of_eq hlst
        omega
      let hs' := hs.dropLast
      have hhs_eq : hs = hs' ++ [p] := by rwa [← hlast_eq]
      have hhs'_pw : hs'.Pairwise (· < ·) := by
        rw [hhs_eq] at hhs_pw; exact (List.pairwise_append.mp hhs_pw).1
      have hhs'_lt_p : ∀ q ∈ hs', q < p := by
        rw [hhs_eq] at hhs_pw
        intro q hq
        exact (List.pairwise_append.mp hhs_pw).2.2 q hq p List.mem_cons_self
      have hhs'_rest : ∀ q ∈ hs', q ∈ rest := by
        intro q hq
        have hq_hs : q ∈ hs := by rw [hhs_eq]; exact List.mem_append_left _ hq
        rcases List.mem_cons.mp (hhs_ps q hq_hs) with rfl | hr
        · exact absurd (hhs'_lt_p q hq) (lt_irrefl q)
        · exact hr
      have hlt_hs'_pfs : ∀ q ∈ hs', ∀ r ∈ p :: fs, q < r := by
        intro q hq r hr
        rcases List.mem_cons.mp hr with rfl | hrf
        · exact hhs'_lt_p q hq
        · exact hlt_hf q (by rw [hhs_eq]; exact List.mem_append_left _ hq) r hrf
      have hprod_eq : (hs' ++ (p :: fs)).prod = (hs ++ fs).prod := by
        rw [hhs_eq]; simp [List.append_assoc]
      have hfsp_le : fs.prod * p ≤ y := by
        have hhs'_pos : 1 ≤ hs'.prod := by
          have hpos : 0 < hs'.prod := List.prod_pos fun q hq => (hrest_pr q (hhs'_rest q hq)).pos
          omega
        have heq : (hs' ++ (p :: fs)).prod = hs'.prod * (fs.prod * p) := by
          rw [List.prod_append, List.prod_cons]; ring
        have hle1 : fs.prod * p ≤ hs'.prod * (fs.prod * p) := Nat.le_mul_of_pos_left _ hhs'_pos
        omega
      simp only [rosserSets, hfsp_le, ↓reduceIte]
      rw [List.mem_append]
      right
      have hmem := ih (p :: fs) hs' (!pos) hrest_pw hrest_pr hhs'_pw hhs'_rest hlt_hs'_pfs (by omega)
      have heq_list : hs ++ fs = hs' ++ p :: fs := by rw [hhs_eq]; simp [List.append_assoc]
      rwa [heq_list]
    · have hhs_rest : ∀ q ∈ hs, q ∈ rest := fun q hq => by
        rcases List.mem_cons.mp (hhs_ps q hq) with rfl | hr
        · exact absurd hq hp_in
        · exact hr
      have hmem : hs ++ fs ∈ rosserSets y rest fs pos :=
        ih fs hs pos hrest_pw hrest_pr hhs_pw hhs_rest hlt_hf hprod_y
      simp only [rosserSets]
      split_ifs with h1 h2
      · exact List.mem_append_left _ hmem
      · rwa [← h2]
      · have hpf : pos = false := Bool.eq_false_iff.mpr h2
        rw [← hpf]
        exact List.mem_append_left _ hmem

/-- Mobius value of the product of a strictly increasing list of primes. -/
private lemma moebius_list_prod_primes {gs : List ℕ} (hpw : gs.Pairwise (· < ·))
    (hpr : ∀ p ∈ gs, p.Prime) :
    (ArithmeticFunction.moebius gs.prod : ℝ) = (-1 : ℝ) ^ gs.length := by
  induction gs with
  | nil => simp
  | cons p tl ih =>
    have hp : p.Prime := hpr p List.mem_cons_self
    have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    have hlt : ∀ q ∈ tl, p < q := (List.pairwise_cons.mp hpw).1
    have htl_pw : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hcop : Nat.Coprime p tl.prod := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hmem := (prime_dvd_list_prod_primes hp htl_pr).mp hdvd
      exact absurd (hlt p hmem) (lt_irrefl p)
    rw [List.prod_cons, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, Int.cast_mul, Int.cast_neg, Int.cast_one,
      ih htl_pw htl_pr, List.length_cons, pow_succ']

/-- Squarefreeness of the product of a strictly increasing list of primes. -/
private lemma squarefree_list_prod_primes {gs : List ℕ} (hpw : gs.Pairwise (· < ·))
    (hpr : ∀ p ∈ gs, p.Prime) : Squarefree gs.prod := by
  induction gs with
  | nil => simp
  | cons p tl ih =>
    have hp : p.Prime := hpr p List.mem_cons_self
    have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    have hlt : ∀ q ∈ tl, p < q := (List.pairwise_cons.mp hpw).1
    have htl_pw : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hcop : Nat.Coprime p tl.prod := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      exact absurd (hlt p ((prime_dvd_list_prod_primes hp htl_pr).mp hdvd)) (lt_irrefl p)
    rw [List.prod_cons, Nat.squarefree_mul hcop]
    exact ⟨hp.squarefree, ih htl_pw htl_pr⟩

private lemma list_prod_eq_finset_prod {l : List ℕ} (hnd : l.Nodup) :
    ∏ x ∈ l.toFinset, x = l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1), List.prod_cons, ih hnd.2]

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (f : α → ℝ) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), List.map_cons, List.sum_cons, ih hnd.2]

/-- Unique representation of a squarefree positive integer as the product of its sorted prime factors. -/
private lemma sorted_primeFactors_prod_eq {d : ℕ} (_hd1 : 1 ≤ d) (hsf : Squarefree d) :
    let gs := d.primeFactors.sort (· ≤ ·)
    gs.Pairwise (· < ·) ∧ (∀ p ∈ gs, p.Prime ∧ p ∣ d) ∧ gs.prod = d := by
  dsimp only
  let gs := d.primeFactors.sort (· ≤ ·)
  have hnd : gs.Nodup := Finset.sort_nodup _ _
  have hle : gs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hpw : gs.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have hne : gs[i] ≠ gs[j] := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨i, hi⟩ : Fin gs.length) = ⟨j, hj⟩ := hinj h
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have hmem : ∀ p ∈ gs, p.Prime ∧ p ∣ d := by
    intro p hp
    have hpf : p ∈ d.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpf, Nat.dvd_of_mem_primeFactors hpf⟩
  have hprod : gs.prod = d := by
    have h1 : gs.prod = ∏ p ∈ d.primeFactors, p := by
      have hperm : gs.toFinset = d.primeFactors := by
        ext p; simp [gs]
      rw [← list_prod_eq_finset_prod hnd, hperm]
    rw [h1]
    exact Nat.prod_primeFactors_of_squarefree hsf
  exact ⟨hpw, hmem, hprod⟩

/-- Two strictly increasing lists of primes with the same product are equal. -/
private lemma eq_of_list_prod_primes_eq {gs₁ gs₂ : List ℕ}
    (hpw₁ : gs₁.Pairwise (· < ·)) (hpr₁ : ∀ p ∈ gs₁, p.Prime)
    (hpw₂ : gs₂.Pairwise (· < ·)) (hpr₂ : ∀ p ∈ gs₂, p.Prime)
    (heq : gs₁.prod = gs₂.prod) : gs₁ = gs₂ := by
  have hmem_iff : ∀ p : ℕ, p ∈ gs₁ ↔ p ∈ gs₂ := by
    intro p
    constructor
    · intro hp
      exact (prime_dvd_list_prod_primes (hpr₁ p hp) hpr₂).mp (heq ▸ List.dvd_prod hp)
    · intro hp
      exact (prime_dvd_list_prod_primes (hpr₂ p hp) hpr₁).mp (heq.symm ▸ List.dvd_prod hp)
  have hnd₁ : gs₁.Nodup := hpw₁.imp fun h => ne_of_lt h
  have hnd₂ : gs₂.Nodup := hpw₂.imp fun h => ne_of_lt h
  have hperm : gs₁.Perm gs₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr hmem_iff
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hpw₁ hpw₂

/-- Elementary Mobius tail bound for `D`-smooth squarefree integers `d <= y`. -/
private lemma sum_moebius_smooth_sub_le (y D : ℕ) (hy1 : 1 ≤ y) (hD2 : 2 ≤ D) :
    let D_le := (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ D)
    (∑ d ∈ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) - 6 / Real.pi ^ 2 ≤
      1 / (y : ℝ) + 6 / ((D : ℝ) * Real.log (D : ℝ)) := by
  dsimp only
  let D_le := (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ D)
  have hD_sub : D_le ⊆ Finset.Icc 1 y := Finset.filter_subset _ _
  have hdecomp : ∑ d ∈ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      (∑ d ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) -
      ∑ d ∈ Finset.Icc 1 y \ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
    have h := Finset.sum_sdiff hD_sub (f := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)
    linarith
  have h1 : (∑ d ∈ Finset.Icc 1 y, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) - 6 / Real.pi ^ 2 ≤
      1 / (y : ℝ) := (abs_le.mp (abs_sum_moebius_div_sq_sub_le y hy1)).2
  have h2 : |∑ d ∈ Finset.Icc 1 y \ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤
      6 / ((D : ℝ) * Real.log (D : ℝ)) := by
    let BadD := (Finset.Icc 1 y \ D_le).filter Squarefree
    have hfilt : ∑ d ∈ Finset.Icc 1 y \ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ BadD, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
      have hnsf : ¬ Squarefree d := fun hsf => hnot (Finset.mem_filter.mpr ⟨hd, hsf⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]; simp
    rw [hfilt]
    have hsub_prod : BadD ⊆ (((Finset.Ioc D y).filter Nat.Prime) ×ˢ Finset.Icc 1 y).image
        (fun pk : ℕ × ℕ => pk.1 * pk.2) := by
      intro d hd
      have hdsd := (Finset.mem_filter.mp hd).1
      have hsf : Squarefree d := (Finset.mem_filter.mp hd).2
      have hdI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hdsd).1
      have hnotD := (Finset.mem_sdiff.mp hdsd).2
      have hex : ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ D < p := by
        by_contra hall
        push Not at hall
        exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hdI, hsf, hall⟩)
      rcases hex with ⟨p, hp, ⟨k, rfl⟩, hpD⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
        rw [hk0, mul_zero] at hdI; omega
      have hp_le_y : p ≤ y := le_trans (Nat.le_mul_of_pos_right p hk1) hdI.2
      have hk_le_y : k ≤ y := le_trans (Nat.le_mul_of_pos_left k hp.pos) hdI.2
      exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpD, hp_le_y⟩, hp⟩, Finset.mem_Icc.mpr ⟨hk1, hk_le_y⟩⟩, rfl⟩
    calc
      |∑ d ∈ BadD, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|
          ≤ ∑ d ∈ BadD, |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ BadD, (1 : ℝ) / (d : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
            have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
      _ ≤ ∑ d ∈ (((Finset.Ioc D y).filter Nat.Prime) ×ˢ Finset.Icc 1 y).image
            (fun pk : ℕ × ℕ => pk.1 * pk.2), (1 : ℝ) / (d : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_prod (fun _ _ _ => by positivity)
      _ ≤ ∑ pk ∈ ((Finset.Ioc D y).filter Nat.Prime) ×ˢ Finset.Icc 1 y,
            (1 : ℝ) / ((pk.1 * pk.2 : ℕ) : ℝ) ^ 2 :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ p ∈ (Finset.Ioc D y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2) *
            (∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / (k : ℝ) ^ 2) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring
      _ ≤ (3 / ((D : ℝ) * Real.log (D : ℝ))) * 2 := by
            have hk_sum : ∑ k ∈ Finset.Icc 1 y, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
              have hsp : Finset.Icc 1 y = insert 1 (Finset.Ioc 1 y) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
              rw [hsp, Finset.sum_insert (by simp)]
              have htail := sum_inv_sq_Ioc_le 1 y (by norm_num)
              norm_num at htail ⊢; linarith
            exact mul_le_mul (sum_prime_inv_sq_Ioc_le D y hD2) hk_sum
              (Finset.sum_nonneg fun _ _ => by positivity) (by
                have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_natCast_nonneg D
                positivity)
      _ = 6 / ((D : ℝ) * Real.log (D : ℝ)) := by ring
  have h2' := (abs_le.mp h2).1
  linarith

/-- Core Rosser upper bound on `countIn A x` for any admissible set `A`, cutoff `y = Nat.sqrt x`,
    and sifting parameter `D >= 2` with `D <= y`. -/
private lemma rosser_admissible_count_bound (A : Set ℕ) (hA : IsAdmissible A) (x D : ℕ)
    (hx : 4 ≤ x) (hD2 : 2 ≤ D) (_hDy : D ≤ Nat.sqrt x) :
    let y := Nat.sqrt x
    let ps := ((Finset.Icc 1 D).filter Nat.Prime).sort (· ≥ ·)
    let S_gt := (rosserSets y ps [] true).toFinset.filter (fun gs => y < gs.prod)
    (countIn A x : ℝ) ≤
      (6 / Real.pi ^ 2) * (x : ℝ) +
      6 * (x : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) +
      3 * Real.sqrt (x : ℝ) + (S_gt.card : ℝ) := by
  dsimp only
  let y := Nat.sqrt x
  let P_D := (Finset.Icc 1 D).filter Nat.Prime
  let ps := P_D.sort (· ≥ ·)
  have hy1 : 1 ≤ y := Nat.le_sqrt.mpr (by omega)
  have hy2 : 2 ≤ y := Nat.le_sqrt.mpr (by omega)
  have hps_nd : ps.Nodup := Finset.sort_nodup _ _
  have hps_pw : ps.Pairwise (· > ·) := by
    have hge : ps.Pairwise (· ≥ ·) := Finset.pairwise_sort P_D (· ≥ ·)
    rw [List.pairwise_iff_getElem] at hge ⊢
    intro i j hi hj hij
    have h1 := hge i j hi hj hij
    have hne : ps[i] ≠ ps[j] := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hps_nd
      have hfin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ := hinj h
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have hps_mem : ∀ p : ℕ, p ∈ ps ↔ p ∈ P_D := fun p => Finset.mem_sort (r := (· ≥ ·))
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp => (Finset.mem_filter.mp ((hps_mem p).mp hp)).2
  choose r_avoid hr_avoid using hA
  let hit : ℕ → ℕ → Bool := fun n p =>
    if hp : p.Prime then decide ((n : ZMod (p ^ 2)) = r_avoid p hp) else false
  let Rlist := rosserSets y ps [] true
  have hR_prod_nd : (Rlist.map List.prod).Nodup :=
    rosserSets_prod_nodup y ps [] true hps_pw hps_pr List.Pairwise.nil (fun _ h => False.elim (List.not_mem_nil h))
      (fun _ _ _ h => False.elim (List.not_mem_nil h)) (by simp [hy1]) (by simp)
  have hR_nd : Rlist.Nodup := List.Nodup.of_map List.prod hR_prod_nd
  have hR_props : ∀ gs ∈ Rlist,
      gs.Pairwise (· < ·) ∧ (∀ q ∈ gs, q ∈ ps) ∧ (∀ q ∈ gs, q.Prime) ∧
      (y < gs.prod → Even gs.length ∧ ∃ p tl, gs = p :: tl ∧ tl.prod ≤ y ∧ ∀ q ∈ tl, p < q) := by
    intro gs hgs
    obtain ⟨h1, h2, h3, h4⟩ := rosserSets_mem_props y ps [] true hps_pw hps_pr List.Pairwise.nil
      (fun _ h => False.elim (List.not_mem_nil h)) (fun _ _ _ h => False.elim (List.not_mem_nil h))
      (by simp [hy1]) (by simp) gs hgs
    exact ⟨h1, fun q hq => (h2 q hq).elim id (fun h => False.elim (List.not_mem_nil h)), h3, h4⟩
  let S_all : Finset (List ℕ) := Rlist.toFinset
  let N_gs : List ℕ → ℕ := fun gs => ((Finset.Icc 1 x).filter (fun n => gs.all (hit n))).card
  -- Step 1: Sum `rosserClean_le_rosserSets_sum` over `n ∈ Icc 1 x`
  have hcount_le_sum : (countIn A x : ℝ) ≤
      ∑ gs ∈ S_all, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ) := by
    have h1 : (countIn A x : ℝ) ≤ ∑ n ∈ Finset.Icc 1 x, rosserClean (hit n) ps := by
      unfold countIn
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs with hnA
      · rw [rosserClean_eq_one_of_forall_false (hit n) ps fun p hp => by
          have hp' : p.Prime := hps_pr p hp
          simp only [hit, dite_eq_left hp', decide_eq_false_iff_not]
          exact hr_avoid p hp' n hnA]
        simp
      · exact rosserClean_nonneg (hit n) ps
    have h2 : ∑ n ∈ Finset.Icc 1 x, rosserClean (hit n) ps ≤
        ∑ n ∈ Finset.Icc 1 x, ∑ gs ∈ S_all, (-1 : ℝ) ^ gs.length * (if gs.all (hit n) then 1 else 0) := by
      refine Finset.sum_le_sum fun n _ => ?_
      refine (rosserClean_le_rosserSets_sum (hit n) y ps).trans_eq ?_
      exact (list_sum_map_eq_finset_sum hR_nd _).symm
    refine h1.trans (h2.trans_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gs _ => ?_
    rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 2: CRT fiber count for each `gs ∈ S_all`!
  have hN_crt : ∀ gs ∈ S_all, ∃ r_gs : ZMod (gs.prod ^ 2),
      ∀ n : ℕ, gs.all (hit n) = true ↔ (n : ZMod (gs.prod ^ 2)) = r_gs := by
    intro gs hgs
    obtain ⟨hpw, _, hpr, _⟩ := hR_props gs (List.mem_toFinset.mp hgs)
    have hnd : gs.Nodup := hpw.imp fun h => ne_of_lt h
    let S := gs.toFinset
    have hprod_eq : (∏ p ∈ S, p ^ 2) = gs.prod ^ 2 := by
      rw [Finset.prod_pow, list_prod_eq_finset_prod hnd]
    have hpos : ∀ p ∈ S, 0 < p ^ 2 := fun p hp => pow_pos (hpr p (List.mem_toFinset.mp hp)).pos 2
    have hcop : (S : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
      intro p hp q hq hpq
      exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp)) (hpr q (List.mem_toFinset.mp hq))).mpr hpq).pow 2 2
    let target : (p : ℕ) → ZMod (p ^ 2) := fun p =>
      if hp : p.Prime then r_avoid p hp else 0
    obtain ⟨R, hR⟩ := exists_zmod_crt_finset S (fun p => p ^ 2) hpos hcop target
    refine ⟨ZMod.ringEquivCongr hprod_eq R, fun n => ?_⟩
    rw [List.all_eq_true]
    have hiff1 : (∀ p ∈ gs, hit n p = true) ↔ ∀ p ∈ S, (n : ZMod (p ^ 2)) = target p := by
      constructor
      · intro h p hp
        have hpg : p ∈ gs := List.mem_toFinset.mp hp
        have hp' : p.Prime := hpr p hpg
        have h1 := h p hpg
        simp only [hit, target, dite_eq_left hp', decide_eq_true_eq] at h1 ⊢
        exact h1
      · intro h p hpg
        have hp' : p.Prime := hpr p hpg
        have h1 := h p (List.mem_toFinset.mpr hpg)
        simp only [hit, target, dite_eq_left hp', decide_eq_true_eq] at h1 ⊢
        exact h1
    rw [hiff1, hR n]
    constructor
    · intro h; rw [← h, map_natCast]
    · intro h
      apply (ZMod.ringEquivCongr hprod_eq).injective
      rwa [map_natCast]
  -- Step 3: Split `S_all` into `S_le` (`gs.prod <= y`) and `S_gt` (`y < gs.prod`)!
  let S_le := S_all.filter (fun gs => gs.prod ≤ y)
  let S_gt := S_all.filter (fun gs => y < gs.prod)
  have hsplit : ∑ gs ∈ S_all, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ) =
      (∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ)) +
      (∑ gs ∈ S_gt, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ)) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun gs _ h1 h2 => not_lt_of_ge h1 h2))]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext gs
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases hle : gs.prod ≤ y
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, Nat.lt_of_not_ge hle⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  -- Step 4: Bound `S_gt` sum by `S_gt.card` (since `Even gs.length` and `N_gs gs <= 1`)!
  have hgt_bound : ∑ gs ∈ S_gt, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ) ≤ (S_gt.card : ℝ) := by
    calc
      ∑ gs ∈ S_gt, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ)
          ≤ ∑ _gs ∈ S_gt, (1 : ℝ) := by
            refine Finset.sum_le_sum fun gs hgs => ?_
            have hgs_all := (Finset.mem_filter.mp hgs).1
            have hgs_gt : y < gs.prod := (Finset.mem_filter.mp hgs).2
            obtain ⟨_, _, _, hgtp⟩ := hR_props gs (List.mem_toFinset.mp hgs_all)
            have heven : Even gs.length := (hgtp hgs_gt).1
            rw [heven.neg_one_pow, one_mul]
            obtain ⟨r_gs, hr_gs⟩ := hN_crt gs hgs_all
            have hcard_le1 : N_gs gs ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
              have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
              have haM := (hr_gs a).mp (Finset.mem_filter.mp ha).2
              have hbM := (hr_gs b).mp (Finset.mem_filter.mp hb).2
              have hM_gt : x < gs.prod ^ 2 := by
                have h1 := Nat.lt_succ_sqrt x
                have h2 : (y + 1) ^ 2 ≤ gs.prod ^ 2 := Nat.pow_le_pow_left hgs_gt 2
                nlinarith only [h1, h2]
              have hmod : (a : ZMod (gs.prod ^ 2)) = (b : ZMod (gs.prod ^ 2)) := haM.trans hbM.symm
              have hmeq : a ≡ b [MOD gs.prod ^ 2] := (ZMod.natCast_eq_natCast_iff a b (gs.prod ^ 2)).mp hmod
              by_cases hab : a ≤ b
              · have hdvd : gs.prod ^ 2 ∣ b - a := (Nat.modEq_iff_dvd' hab).mp hmeq
                rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
                · omega
                · have := Nat.le_of_dvd hpos hdvd; omega
              · have hba : b ≤ a := by omega
                have hdvd : gs.prod ^ 2 ∣ a - b := (Nat.modEq_iff_dvd' hba).mp hmeq.symm
                rcases Nat.eq_zero_or_pos (a - b) with h0 | hpos
                · omega
                · have := Nat.le_of_dvd hpos hdvd; omega
            exact_mod_cast hcard_le1
      _ = (S_gt.card : ℝ) := by simp
  -- Step 5: Bound `S_le` sum by `(6 / π^2) * x + 6 * x / (D * log D) + 3 * sqrt x`!
  let D_le : Finset ℕ := (Finset.Icc 1 y).filter (fun d => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ≤ D)
  have hS_le_img : S_le.image List.prod = D_le := by
    ext d
    simp only [Finset.mem_image, S_le, S_all, D_le, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro ⟨gs, ⟨hgs_R, hgs_y⟩, rfl⟩
      obtain ⟨hpw, hmem, hpr, _⟩ := hR_props gs hgs_R
      have hpos : 0 < gs.prod := List.prod_pos fun p hp => (hpr p hp).pos
      refine ⟨⟨hpos, hgs_y⟩, squarefree_list_prod_primes hpw hpr, fun p hp hdvd => ?_⟩
      have hpg : p ∈ gs := (prime_dvd_list_prod_primes hp hpr).mp hdvd
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp ((hps_mem p).mp (hmem p hpg))).1).2
    · rintro ⟨⟨hd1, hdy⟩, hsf, hmax⟩
      obtain ⟨hpw, hpf, hprod⟩ := sorted_primeFactors_prod_eq hd1 hsf
      let gs := d.primeFactors.sort (· ≤ ·)
      have hgs_ps : ∀ p ∈ gs, p ∈ ps := fun p hp => by
        rw [hps_mem]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hpf p hp).1.one_le, hmax p (hpf p hp).1 (hpf p hp).2⟩,
          (hpf p hp).1⟩
      have hgs_R : gs ∈ Rlist := by
        have h := rosserSets_mem_of_le y ps [] gs true hps_pw hps_pr hpw hgs_ps
          (fun _ _ _ h => False.elim (List.not_mem_nil h)) (by rw [List.append_nil, hprod]; exact hdy)
        simpa [Rlist] using h
      exact ⟨gs, ⟨hgs_R, by rwa [hprod]⟩, hprod⟩
  have hS_le_inj : Set.InjOn List.prod (S_le : Set (List ℕ)) := by
    intro gs₁ h1 gs₂ h2 heq
    obtain ⟨hpw₁, _, hpr₁, _⟩ := hR_props gs₁ (List.mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    obtain ⟨hpw₂, _, hpr₂, _⟩ := hR_props gs₂ (List.mem_toFinset.mp (Finset.mem_filter.mp h2).1)
    exact eq_of_list_prod_primes_eq hpw₁ hpr₁ hpw₂ hpr₂ heq
  have hle_bound : ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ) ≤
      (6 / Real.pi ^ 2) * (x : ℝ) + 6 * (x : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) + 3 * Real.sqrt (x : ℝ) := by
    have hmain_err : ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ) ≤
        (x : ℝ) * (∑ d ∈ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) + (y : ℝ) := by
      have hsum_d : ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * ((x : ℝ) / (gs.prod : ℝ) ^ 2) =
          (x : ℝ) * (∑ d ∈ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) := by
        rw [← hS_le_img, Finset.sum_image hS_le_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun gs hgs => ?_
        obtain ⟨hpw, _, hpr, _⟩ := hR_props gs (List.mem_toFinset.mp (Finset.mem_filter.mp hgs).1)
        rw [moebius_list_prod_primes hpw hpr]; ring
      have hdiff : ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * ((N_gs gs : ℝ) - (x : ℝ) / (gs.prod : ℝ) ^ 2) ≤ (y : ℝ) := by
        calc
          ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * ((N_gs gs : ℝ) - (x : ℝ) / (gs.prod : ℝ) ^ 2)
              ≤ ∑ _gs ∈ S_le, (1 : ℝ) := by
                refine Finset.sum_le_sum fun gs hgs => ?_
                have hgs_all := (Finset.mem_filter.mp hgs).1
                obtain ⟨hpw, _, hpr, _⟩ := hR_props gs (List.mem_toFinset.mp hgs_all)
                obtain ⟨r_gs, hr_gs⟩ := hN_crt gs hgs_all
                have hprod_pos : 0 < gs.prod := List.prod_pos fun p hp => (hpr p hp).pos
                have : NeZero (gs.prod ^ 2) := ⟨pow_ne_zero 2 hprod_pos.ne'⟩
                have hN_eq : N_gs gs = ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod (gs.prod ^ 2)) = r_gs)).card := by
                  dsimp only [N_gs]
                  congr 1; ext n; simp only [Finset.mem_filter, hr_gs]
                have hbd := card_Icc_filter_zmod_sub_le_one (gs.prod ^ 2) r_gs 1 x (by omega)
                rw [← hN_eq, Nat.cast_pow, Nat.cast_one, add_sub_cancel_right] at hbd
                calc
                  (-1 : ℝ) ^ gs.length * ((N_gs gs : ℝ) - (x : ℝ) / (gs.prod : ℝ) ^ 2)
                      ≤ |(-1 : ℝ) ^ gs.length * ((N_gs gs : ℝ) - (x : ℝ) / (gs.prod : ℝ) ^ 2)| := le_abs_self _
                  _ = |(N_gs gs : ℝ) - (x : ℝ) / (gs.prod : ℝ) ^ 2| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                  _ ≤ 1 := hbd
          _ = (S_le.card : ℝ) := by simp
          _ ≤ (y : ℝ) := by
                have hc : S_le.card ≤ y := by
                  rw [← Finset.card_image_of_injOn hS_le_inj, hS_le_img]
                  simpa [Nat.card_Icc] using Finset.card_filter_le (Finset.Icc 1 y) _
                exact_mod_cast hc
      have heq_sub : ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * ((N_gs gs : ℝ) - (x : ℝ) / (gs.prod : ℝ) ^ 2) =
          (∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * (N_gs gs : ℝ)) -
          ∑ gs ∈ S_le, (-1 : ℝ) ^ gs.length * ((x : ℝ) / (gs.prod : ℝ) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun gs _ => by ring
      linarith only [hsum_d, hdiff, heq_sub]
    -- Bound `(∑_{d ∈ D_le} μ(d)/d^2) - 6/π^2` via `sum_moebius_smooth_sub_le`!
    have hD_diff : (∑ d ∈ D_le, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) - 6 / Real.pi ^ 2 ≤
        1 / (y : ℝ) + 6 / ((D : ℝ) * Real.log (D : ℝ)) :=
      sum_moebius_smooth_sub_le y D hy1 hD2
    have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg y)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' x)
    have hx_div_y : (x : ℝ) / (y : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
      rw [div_le_iff₀ hy_pos]
      have hlt : (x : ℝ) < ((y + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' x
      have hsq : Real.sqrt (x : ℝ) ≤ (y : ℝ) + 1 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (y : ℝ) + 1)]
        exact Real.sqrt_le_sqrt (by push_cast at hlt; linarith)
      have hy1r : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
      have hsq2 : Real.sqrt (x : ℝ) ≤ 2 * (y : ℝ) := by linarith
      calc
        (x : ℝ) = Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg x)).symm
        _ ≤ Real.sqrt (x : ℝ) * (2 * (y : ℝ)) := mul_le_mul_of_nonneg_left hsq2 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (x : ℝ) * (y : ℝ) := by ring
    have hmul_x := mul_le_mul_of_nonneg_left hD_diff (Nat.cast_nonneg x)
    have hrhs : (x : ℝ) * (1 / (y : ℝ) + 6 / ((D : ℝ) * Real.log (D : ℝ))) =
        (x : ℝ) / (y : ℝ) + 6 * (x : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) := by ring
    linarith only [hmain_err, hmul_x, hrhs, hy_le_sqrt, hx_div_y]
  linarith only [hcount_le_sum, hsplit, hgt_bound, hle_bound]

/-- Excess-leaf cardinality bound for the Rosser parity upper sieve: for `y >= 64` and `4 <= D <= y`,
    `S_gt` splits into lengths `2`, `4`, and `>= 6`, bounded explicitly in terms of `D` and `y`. -/
private lemma rosser_excess_card_bound (y D : ℕ) (hy : 64 ≤ y) (hD4 : 4 ≤ D) (_hDy : D ≤ y) :
    let ps := ((Finset.Icc 1 D).filter Nat.Prime).sort (· ≥ ·)
    let S_gt := (rosserSets y ps [] true).toFinset.filter (fun gs => y < gs.prod)
    (S_gt.card : ℝ) ≤
      36 * (D : ℝ) ^ 2 / (Real.log (D : ℝ)) ^ 2 +
      576 * (y : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (Real.log (y : ℝ)) + 20) ^ 2 / (Real.log (y : ℝ)) ^ 2 +
      (y : ℝ) ^ ((6 : ℝ) / 5) := by
  dsimp only
  let P_D := (Finset.Icc 1 D).filter Nat.Prime
  let ps := P_D.sort (· ≥ ·)
  let S_gt := (rosserSets y ps [] true).toFinset.filter (fun gs => y < gs.prod)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hps_nd : ps.Nodup := Finset.sort_nodup _ _
  have hps_pw : ps.Pairwise (· > ·) := by
    have hge : ps.Pairwise (· ≥ ·) := Finset.pairwise_sort P_D (· ≥ ·)
    rw [List.pairwise_iff_getElem] at hge ⊢
    intro i j hi hj hij
    have h1 := hge i j hi hj hij
    have hne : ps[i] ≠ ps[j] := fun h => by
      have hinj := List.nodup_iff_injective_getElem.mp hps_nd
      have hfin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ := hinj h
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have hps_mem : ∀ p : ℕ, p ∈ ps ↔ p ∈ P_D := fun p => Finset.mem_sort (r := (· ≥ ·))
  have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp => (Finset.mem_filter.mp ((hps_mem p).mp hp)).2
  have hR_props : ∀ gs ∈ S_gt,
      gs.Pairwise (· < ·) ∧ (∀ q ∈ gs, q ∈ P_D) ∧ (∀ q ∈ gs, q.Prime) ∧
      Even gs.length ∧ ∃ p tl, gs = p :: tl ∧ tl.prod ≤ y ∧ ∀ q ∈ tl, p < q := by
    intro gs hgs
    have hgs_R := List.mem_toFinset.mp (Finset.mem_filter.mp hgs).1
    have hgs_gt : y < gs.prod := (Finset.mem_filter.mp hgs).2
    obtain ⟨h1, h2, h3, h4⟩ := rosserSets_mem_props y ps [] true hps_pw hps_pr List.Pairwise.nil
      (fun _ h => False.elim (List.not_mem_nil h)) (fun _ _ _ h => False.elim (List.not_mem_nil h))
      (by simp; omega) (by simp) gs hgs_R
    obtain ⟨heven, hex⟩ := h4 hgs_gt
    exact ⟨h1, fun q hq => (hps_mem q).mp ((h2 q hq).elim id (fun h => False.elim (List.not_mem_nil h))), h3, heven, hex⟩
  -- Split `S_gt` into `S2` (length 2), `S4` (length 4), `S6` (length >= 6)
  let S2 := S_gt.filter (fun gs => gs.length = 2)
  let S4 := S_gt.filter (fun gs => gs.length = 4)
  let S6 := S_gt.filter (fun gs => 6 ≤ gs.length)
  have hsub_union : S_gt ⊆ S2 ∪ S4 ∪ S6 := by
    intro gs hgs
    obtain ⟨_, _, _, heven, p, tl, hgs_eq, _, _⟩ := hR_props gs hgs
    rcases heven with ⟨k, hk⟩
    have hpos : 1 ≤ gs.length := by rw [hgs_eq]; simp
    simp only [S2, S4, S6, Finset.mem_union, Finset.mem_filter]
    by_cases hk1 : k = 1
    · left; left; exact ⟨hgs, by omega⟩
    · by_cases hk2 : k = 2
      · left; right; exact ⟨hgs, by omega⟩
      · right; exact ⟨hgs, by omega⟩
  have hcard_split : (S_gt.card : ℝ) ≤ (S2.card : ℝ) + (S4.card : ℝ) + (S6.card : ℝ) := by
    have h1 : S_gt.card ≤ S2.card + S4.card + S6.card :=
      (Finset.card_le_card hsub_union).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  -- 1. Length 2: `S2.card <= P_D.card^2 <= 36 * D^2 / (log D)^2`
  have hS2 : (S2.card : ℝ) ≤ 36 * (D : ℝ) ^ 2 / (Real.log (D : ℝ)) ^ 2 := by
    let f2 : List ℕ → ℕ × ℕ := fun gs => match gs with | [a, b] => (a, b) | _ => (0, 0)
    have hmaps : S2.image f2 ⊆ P_D ×ˢ P_D := by
      intro ab hab
      rcases Finset.mem_image.mp hab with ⟨gs, hgs, rfl⟩
      have hlen : gs.length = 2 := (Finset.mem_filter.mp hgs).2
      obtain ⟨_, hmem, _, _, _⟩ := hR_props gs (Finset.mem_filter.mp hgs).1
      match gs, hlen with
      | [a, b], _ =>
        exact Finset.mem_product.mpr ⟨hmem a (by simp), hmem b (by simp)⟩
    have hinj : Set.InjOn f2 (S2 : Set (List ℕ)) := by
      intro g₁ h1 g₂ h2 heq
      have hl1 : g₁.length = 2 := (Finset.mem_filter.mp h1).2
      have hl2 : g₂.length = 2 := (Finset.mem_filter.mp h2).2
      match g₁, hl1, g₂, hl2 with
      | [a₁, b₁], _, [a₂, b₂], _ =>
        simp only [f2, Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
    have hc : S2.card ≤ P_D.card ^ 2 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hmaps).trans (by rw [Finset.card_product, sq])
    have hcR : (S2.card : ℝ) ≤ (P_D.card : ℝ) ^ 2 := by exact_mod_cast hc
    have hpi := primeCounting_le_chebyshev D hD4
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hpi 2
    have hrew : (6 * (D : ℝ) / Real.log (D : ℝ)) ^ 2 = 36 * (D : ℝ) ^ 2 / (Real.log (D : ℝ)) ^ 2 := by ring
    linarith only [hcR, hsq, hrew]
  -- 2. Length 4: `S4.card <= 576 * y^(4/3) * (log log y + 20)^2 / (log y)^2`
  have hS4 : (S4.card : ℝ) ≤
      576 * (y : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (Real.log (y : ℝ)) + 20) ^ 2 / (Real.log (y : ℝ)) ^ 2 := by
    let y3 : ℕ := ⌊(y : ℝ) ^ ((1 : ℝ) / 3)⌋₊
    have hy3_ge4 : 4 ≤ y3 := by
      apply Nat.le_floor
      have h64 : (4 : ℝ) ^ (3 : ℕ) ≤ (y : ℝ) := by
        have : (64 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
        norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) h64 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h4 : ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    let P3 := (Finset.Icc 1 y3).filter Nat.Prime
    let Py := (Finset.Icc 1 y).filter Nat.Prime
    let Qpair := (Py ×ˢ Py).filter (fun p32 => (p32.1 * p32.2) ^ 3 ≤ y ^ 2)
    let f4 : List ℕ → (ℕ × (ℕ × ℕ)) × ℕ := fun gs =>
      match gs with | [a, b, c, d] => ((a, (b, c)), d) | _ => ((0, (0, 0)), 0)
    let Target4 : Finset ((ℕ × (ℕ × ℕ)) × ℕ) :=
      (P3 ×ˢ Qpair).biUnion fun t =>
        ((Finset.Icc 1 (y / (t.2.1 * t.2.2))).filter Nat.Prime).image (fun p1 => (t, p1))
    have hmaps : S4.image f4 ⊆ Target4 := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨gs, hgs, rfl⟩
      have hlen : gs.length = 4 := (Finset.mem_filter.mp hgs).2
      obtain ⟨hpw, _, hpr, _, _, _, _, htl_y, _⟩ := hR_props gs (Finset.mem_filter.mp hgs).1
      match gs, hlen with
      | [p4, p3, p2, p1], _ =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq] at hpw
        have h43 : p4 < p3 := hpw.1.1
        have h32 : p3 < p2 := hpw.2.1.1
        have h21 : p2 < p1 := hpw.2.2.1
        have hp4 : p4.Prime := hpr p4 (by simp)
        have hp3 : p3.Prime := hpr p3 (by simp)
        have hp2 : p2.Prime := hpr p2 (by simp)
        have hp1 : p1.Prime := hpr p1 (by simp)
        have hprod3 : p3 * p2 * p1 ≤ y := by
          obtain ⟨_, _, _, _, p', tl', heq, hty, _⟩ := hR_props [p4, p3, p2, p1] (Finset.mem_filter.mp hgs).1
          injection heq with _ htl_eq
          subst htl_eq
          simpa [mul_assoc] using hty
        have hp4_le : p4 ≤ y3 := by
          apply Nat.le_floor
          have hpow3 : p4 ^ 3 ≤ y := by
            have h1 : p4 * p4 * p4 ≤ p3 * p2 * p1 :=
              Nat.mul_le_mul (Nat.mul_le_mul h43.le (lt_trans h43 h32).le) (lt_trans (lt_trans h43 h32) h21).le
            have : p4 ^ 3 = p4 * p4 * p4 := by ring
            omega
          have hR : ((p4 : ℝ) ^ (3 : ℕ)) ≤ (y : ℝ) := by exact_mod_cast hpow3
          have hr := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p4)] at hr
          norm_num at hr; exact hr
        have hp32_cub : (p3 * p2) ^ 3 ≤ y ^ 2 := by
          have ha : p3 * p3 * p2 ≤ p3 * p2 * p1 := by
            have : p3 * p3 * p2 = (p3 * p2) * p3 := by ring
            rw [this]; exact Nat.mul_le_mul_left (p3 * p2) (lt_trans h32 h21).le
          have hb : p3 * p2 * p2 ≤ p3 * p2 * p1 := Nat.mul_le_mul_left (p3 * p2) h21.le
          have hmul : (p3 * p3 * p2) * (p3 * p2 * p2) ≤ y * y :=
            Nat.mul_le_mul (ha.trans hprod3) (hb.trans hprod3)
          have hlhs : (p3 * p2) ^ 3 = (p3 * p3 * p2) * (p3 * p2 * p2) := by ring
          have hrhs : y ^ 2 = y * y := by ring
          omega
        have hp3_le : p3 ≤ y := le_trans (Nat.le_mul_of_pos_right p3 (Nat.mul_pos hp2.pos hp1.pos)) (by simpa [mul_assoc] using hprod3)
        have hp2_le : p2 ≤ y := le_trans (Nat.le_mul_of_pos_right p2 (Nat.mul_pos hp3.pos hp1.pos))
          (le_trans (le_of_eq (by ring)) hprod3)
        have hp1_le : p1 ≤ y / (p3 * p2) := (Nat.le_div_iff_mul_le (Nat.mul_pos hp3.pos hp2.pos)).mpr (by rw [mul_comm]; exact hprod3)
        refine Finset.mem_biUnion.mpr ⟨(p4, (p3, p2)), ?_, Finset.mem_image.mpr ⟨p1, ?_, rfl⟩⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp4.one_le, hp4_le⟩, hp4⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3.one_le, hp3_le⟩, hp3⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2.one_le, hp2_le⟩, hp2⟩⟩, hp32_cub⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.one_le, hp1_le⟩, hp1⟩
    have hinj : Set.InjOn f4 (S4 : Set (List ℕ)) := by
      intro g₁ h1 g₂ h2 heq
      have hl1 : g₁.length = 4 := (Finset.mem_filter.mp h1).2
      have hl2 : g₂.length = 4 := (Finset.mem_filter.mp h2).2
      match g₁, hl1, g₂, hl2 with
      | [a₁, b₁, c₁, d₁], _, [a₂, b₂, c₂, d₂], _ =>
        simp only [f4, Prod.mk.injEq] at heq
        rw [heq.1.1, heq.1.2.1, heq.1.2.2, heq.2]
    have hcard_S4 : (S4.card : ℝ) ≤
        ∑ t ∈ P3 ×ˢ Qpair, (((Finset.Icc 1 (y / (t.2.1 * t.2.2))).filter Nat.Prime).card : ℝ) := by
      have hc : S4.card ≤ ∑ t ∈ P3 ×ˢ Qpair, ((Finset.Icc 1 (y / (t.2.1 * t.2.2))).filter Nat.Prime).card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hmaps).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      exact_mod_cast hc
    have hlog_y_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
    have hlog_y3_ge : Real.log (y : ℝ) / 4 ≤ Real.log (y3 : ℝ) := by
      have hy3_pos : (0 : ℝ) < (y3 : ℝ) := by exact_mod_cast (by omega : 0 < y3)
      have hy3_ge4r : (4 : ℝ) ≤ (y3 : ℝ) := by exact_mod_cast hy3_ge4
      have h54 : (y : ℝ) ^ ((1 : ℝ) / 3) ≤ (5 / 4 : ℝ) * (y3 : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((y : ℝ) ^ ((1 : ℝ) / 3))
        change (y : ℝ) ^ ((1 : ℝ) / 3) < (y3 : ℝ) + 1 at hlt
        linarith
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hy_pos _) h54
      rw [Real.log_rpow hy_pos, Real.log_mul (by norm_num) hy3_pos.ne'] at hlog_le
      have hlog54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
        linarith
      have hlogy_ge3 : (3 : ℝ) ≤ Real.log (y : ℝ) := by
        have h2e : (Real.exp (1 / 2)) ≤ 2 := by
          have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith only [h1, Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
        have h64 : (Real.exp 3) ≤ (y : ℝ) := by
          have h3 : Real.exp 3 = (Real.exp (1 / 2)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
          have h26 : (Real.exp (1 / 2)) ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2e 6
          have hy64 : (64 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
          norm_num at h26; linarith
        have := Real.log_le_log (Real.exp_pos 3) h64
        rwa [Real.log_exp] at this
      linarith
    have heach_t : ∀ t ∈ P3 ×ˢ Qpair,
        (((Finset.Icc 1 (y / (t.2.1 * t.2.2))).filter Nat.Prime).card : ℝ) ≤
          24 * (y : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ) * Real.log (y : ℝ)) := by
      intro t ht
      have hQ := Finset.mem_filter.mp (Finset.mem_product.mp ht).2
      have hp3_pr : t.2.1.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hQ.1).1).2
      have hp2_pr : t.2.2.Prime := (Finset.mem_filter.mp (Finset.mem_product.mp hQ.1).2).2
      have hcub : (t.2.1 * t.2.2) ^ 3 ≤ y ^ 2 := hQ.2
      let M := y / (t.2.1 * t.2.2)
      have hM_ge_y3 : y3 ≤ M := by
        have hp32_pos : 0 < t.2.1 * t.2.2 := Nat.mul_pos hp3_pr.pos hp2_pr.pos
        rw [Nat.le_div_iff_mul_le hp32_pos]
        have hy3_cub : y3 ^ 3 ≤ y := by
          have h1 : (y3 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
          have h2 : (y3 : ℝ) ^ (3 : ℕ) ≤ ((y : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
          rw [← Real.rpow_mul_natCast hy_pos.le] at h2
          norm_num at h2
          exact_mod_cast h2
        have hmul3 : (y3 * (t.2.1 * t.2.2)) ^ 3 ≤ y ^ 3 := by
          have heq : (y3 * (t.2.1 * t.2.2)) ^ 3 = y3 ^ 3 * (t.2.1 * t.2.2) ^ 3 := mul_pow _ _ _
          have hy3eq : y ^ 3 = y * y ^ 2 := by ring
          rw [heq, hy3eq]
          exact Nat.mul_le_mul hy3_cub hcub
        by_contra hlt
        have hgt : y ^ 3 < (y3 * (t.2.1 * t.2.2)) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
      have hM4 : 4 ≤ M := le_trans hy3_ge4 hM_ge_y3
      have hlogM_ge : Real.log (y : ℝ) / 4 ≤ Real.log (M : ℝ) :=
        hlog_y3_ge.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < y3)) (by exact_mod_cast hM_ge_y3))
      have hM_le : (M : ℝ) ≤ (y : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
        have hpos : (0 : ℝ) < (t.2.1 : ℝ) * (t.2.2 : ℝ) := by exact_mod_cast Nat.mul_pos hp3_pr.pos hp2_pr.pos
        rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self y (t.2.1 * t.2.2)
      refine (primeCounting_le_chebyshev M hM4).trans ?_
      calc
        6 * (M : ℝ) / Real.log (M : ℝ)
            ≤ 6 * ((y : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ))) / (Real.log (y : ℝ) / 4) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM_le (by norm_num))
                (by positivity) hlogM_ge
        _ = 24 * (y : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ) * Real.log (y : ℝ)) := by
              field_simp [hlog_y_pos.ne']; ring
    have hP3_card : (P3.card : ℝ) ≤ 24 * (y : ℝ) ^ ((1 : ℝ) / 3) / Real.log (y : ℝ) := by
      refine (primeCounting_le_chebyshev y3 hy3_ge4).trans ?_
      have hy3_le : (y3 : ℝ) ≤ (y : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
      calc
        6 * (y3 : ℝ) / Real.log (y3 : ℝ)
            ≤ 6 * ((y : ℝ) ^ ((1 : ℝ) / 3)) / (Real.log (y : ℝ) / 4) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hy3_le (by norm_num))
                (by positivity) hlog_y3_ge
        _ = 24 * (y : ℝ) ^ ((1 : ℝ) / 3) / Real.log (y : ℝ) := by field_simp [hlog_y_pos.ne']; ring
    have hPy_inv : ∑ p ∈ Py, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (y : ℝ)) + 20 := by
      have hy4 : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 4 ≤ y)
      simpa [Py, Nat.floor_natCast] using sum_prime_inv_le_log_log hy4
    calc
      (S4.card : ℝ)
          ≤ ∑ t ∈ P3 ×ˢ Qpair, 24 * (y : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ) * Real.log (y : ℝ)) :=
            hcard_S4.trans (Finset.sum_le_sum heach_t)
      _ = (P3.card : ℝ) * (24 * (y : ℝ) / Real.log (y : ℝ)) *
            ∑ p32 ∈ Qpair, ((1 : ℝ) / (p32.1 : ℝ)) * ((1 : ℝ) / (p32.2 : ℝ)) := by
            rw [Finset.sum_product]
            dsimp only
            rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p32 _ => ?_
            ring
      _ ≤ (P3.card : ℝ) * (24 * (y : ℝ) / Real.log (y : ℝ)) *
            (∑ p ∈ Py, (1 : ℝ) / (p : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsubQ : Qpair ⊆ Py ×ˢ Py := Finset.filter_subset _ _
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)).trans_eq ?_
            rw [Finset.sum_product, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
      _ ≤ (24 * (y : ℝ) ^ ((1 : ℝ) / 3) / Real.log (y : ℝ)) * (24 * (y : ℝ) / Real.log (y : ℝ)) *
            (Real.log (Real.log (y : ℝ)) + 20) ^ 2 := by
            have hsum_nn : 0 ≤ ∑ p ∈ Py, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
            refine mul_le_mul ?_ (pow_le_pow_left₀ hsum_nn hPy_inv 2) (sq_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right hP3_card (by positivity)
      _ = 576 * (y : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (Real.log (y : ℝ)) + 20) ^ 2 / (Real.log (y : ℝ)) ^ 2 := by
            have hpow : (y : ℝ) ^ ((1 : ℝ) / 3) * (y : ℝ) = (y : ℝ) ^ ((4 : ℝ) / 3) := by
              rw [show (y : ℝ) ^ ((1 : ℝ) / 3) * (y : ℝ) = (y : ℝ) ^ ((1 : ℝ) / 3) * (y : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one], ← Real.rpow_add hy_pos]; norm_num
            rw [← hpow]; ring
  -- 3. Length >= 6: `S6.card <= y^(6/5)` via injective map `gs ↦ (gs.head!, gs.tail.prod)`!
  have hS6 : (S6.card : ℝ) ≤ (y : ℝ) ^ ((6 : ℝ) / 5) := by
    let y5 : ℕ := ⌊(y : ℝ) ^ ((1 : ℝ) / 5)⌋₊
    let f6 : List ℕ → ℕ × ℕ := fun gs => match gs with | p :: tl => (p, tl.prod) | [] => (0, 0)
    have hmaps : S6.image f6 ⊆ Finset.Icc 1 y5 ×ˢ Finset.Icc 1 y := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨gs, hgs, rfl⟩
      have hlen : 6 ≤ gs.length := (Finset.mem_filter.mp hgs).2
      obtain ⟨_, _, hpr, _, p, tl, hgs_eq, htl_y, hlt_tl⟩ := hR_props gs (Finset.mem_filter.mp hgs).1
      subst hgs_eq
      have hp_pr : p.Prime := hpr p List.mem_cons_self
      have htl_pr : ∀ q ∈ tl, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem p hq)
      have htl_pos : 1 ≤ tl.prod := by
        have := List.prod_pos fun q hq => (htl_pr q hq).pos; omega
      have htl_len : 5 ≤ tl.length := by simp only [List.length_cons] at hlen; omega
      have hp5_le : p ^ 5 ≤ y := by
        have hpow_list : ∀ l : List ℕ, (∀ q ∈ l, p < q) → p ^ l.length ≤ l.prod := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons q rs ih =>
            intro hlt
            rw [List.length_cons, pow_succ', List.prod_cons]
            exact Nat.mul_le_mul (hlt q List.mem_cons_self).le
              (ih fun r hr => hlt r (List.mem_cons_of_mem q hr))
        exact (Nat.pow_le_pow_right hp_pr.pos htl_len).trans ((hpow_list tl hlt_tl).trans htl_y)
      have hp_le_y5 : p ≤ y5 := by
        apply Nat.le_floor
        have hR : ((p : ℝ) ^ (5 : ℕ)) ≤ (y : ℝ) := by exact_mod_cast hp5_le
        have hr := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)] at hr
        norm_num at hr; exact hr
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.one_le, hp_le_y5⟩, Finset.mem_Icc.mpr ⟨htl_pos, htl_y⟩⟩
    have hinj : Set.InjOn f6 (S6 : Set (List ℕ)) := by
      intro g₁ h1 g₂ h2 heq
      obtain ⟨hpw₁, _, hpr₁, _, p₁, tl₁, hg₁, _, _⟩ := hR_props g₁ (Finset.mem_filter.mp h1).1
      obtain ⟨hpw₂, _, hpr₂, _, p₂, tl₂, hg₂, _, _⟩ := hR_props g₂ (Finset.mem_filter.mp h2).1
      subst hg₁; subst hg₂
      simp only [f6, Prod.mk.injEq] at heq
      have htl_eq := eq_of_list_prod_primes_eq (List.pairwise_cons.mp hpw₁).2
        (fun q hq => hpr₁ q (List.mem_cons_of_mem p₁ hq))
        (List.pairwise_cons.mp hpw₂).2
        (fun q hq => hpr₂ q (List.mem_cons_of_mem p₂ hq)) heq.2
      rw [heq.1, htl_eq]
    have hc : S6.card ≤ y5 * y := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hmaps).trans (by simp [Finset.card_product, Nat.card_Icc])
    calc
      (S6.card : ℝ) ≤ (y5 : ℝ) * (y : ℝ) := by exact_mod_cast hc
      _ ≤ (y : ℝ) ^ ((1 : ℝ) / 5) * (y : ℝ) := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hy_pos.le
      _ = (y : ℝ) ^ ((6 : ℝ) / 5) := by
            rw [show (y : ℝ) ^ ((1 : ℝ) / 5) * (y : ℝ) = (y : ℝ) ^ ((1 : ℝ) / 5) * (y : ℝ) ^ (1 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hy_pos]; norm_num
  linarith only [hcard_split, hS2, hS4, hS6]

/-- **Theorem A+** (Rosser-parity upper bound for maximal admissible sets):
    There exists an explicit constant `C > 0` such that for all `x >= 2`,
    `admissibleMaxCard x - (6 / pi^2) * x <= C * x^(2/3) / (log x)^(4/3)`. -/
theorem erdos1102_theorem_A_plus :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      (admissibleMaxCard x : ℝ) - (6 / Real.pi ^ 2) * (x : ℝ) ≤
        C * (x : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (x : ℝ)) ^ ((4 : ℝ) / 3) := by
  refine ⟨10 ^ 10, by norm_num, fun x hx2 => ?_⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  let L : ℝ := Real.log (x : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h : Real.exp (1 / 2) ≤ 2 := by
      have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith only [h1, Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
    have := Real.log_le_log (Real.exp_pos (1 / 2)) h
    rwa [Real.log_exp] at this
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  by_cases hsmall : x < 2 ^ 30
  · obtain ⟨A, _, hA_eq⟩ := exists_admissible_eq_admissibleMaxCard x
    have hAx_le : (admissibleMaxCard x : ℝ) ≤ (x : ℝ) := by
      rw [← hA_eq]; exact_mod_cast countIn_le_self A x
    have hx30 : (x : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by exact_mod_cast hsmall.le
    have hx13 : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ 1024 := by
      have h1 := Real.rpow_le_rpow hx_pos.le hx30 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h2 : ((2 : ℝ) ^ (30 : ℕ)) ^ ((1 : ℝ) / 3) = 1024 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hL_le30 : L ≤ 30 := by
      have h1 : L ≤ Real.log ((2 : ℝ) ^ (30 : ℕ)) := Real.log_le_log hx_pos hx30
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    have hL43_le : L ^ ((4 : ℝ) / 3) ≤ 900 := by
      have h1 : L ^ ((4 : ℝ) / 3) ≤ (30 : ℝ) ^ ((4 : ℝ) / 3) :=
        Real.rpow_le_rpow hL_pos.le hL_le30 (by norm_num)
      have h2 : (30 : ℝ) ^ ((4 : ℝ) / 3) ≤ (30 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      norm_num at h2; linarith
    have hprod_le : (x : ℝ) ≤ 10 ^ 10 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      have hx_split : (x : ℝ) = (x : ℝ) ^ ((2 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hmul : (x : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) ≤ 10 ^ 10 := by
        have h1 := mul_le_mul hx13 hL43_le (Real.rpow_nonneg hL_pos.le _) (by norm_num)
        linarith
      calc
        (x : ℝ) * L ^ ((4 : ℝ) / 3)
            = (x : ℝ) ^ ((2 : ℝ) / 3) * ((x : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((4 : ℝ) / 3)) := by
              conv_lhs => rw [hx_split]
              ring
        _ ≤ (x : ℝ) ^ ((2 : ℝ) / 3) * 10 ^ 10 :=
              mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hx_pos.le _)
        _ = 10 ^ 10 * (x : ℝ) ^ ((2 : ℝ) / 3) := by ring
    have hpi_nn : 0 ≤ (6 / Real.pi ^ 2) * (x : ℝ) := by positivity
    linarith only [hAx_le, hprod_le, hpi_nn]
  · push Not at hsmall
    obtain ⟨A, hA_adm, hA_eq⟩ := exists_admissible_eq_admissibleMaxCard x
    rw [← hA_eq]
    have hL_ge15 : (15 : ℝ) ≤ L := by
      have hx30 : ((2 : ℝ) ^ (30 : ℕ)) ≤ (x : ℝ) := by exact_mod_cast hsmall
      have h1 := Real.log_le_log (by positivity) hx30
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    let y := Nat.sqrt x
    have hy_ge_2_15 : 2 ^ 15 ≤ y := Nat.le_sqrt.mpr (by
      have : (2 ^ 15) ^ 2 = 2 ^ 30 := by norm_num
      omega)
    have hy64 : 64 ≤ y := le_trans (by decide : 64 ≤ 2 ^ 15) hy_ge_2_15
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
    have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg y)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' x)
    have hy_ge_half_sqrt : Real.sqrt (x : ℝ) / 2 ≤ (y : ℝ) := by
      have hlt : (x : ℝ) < ((y + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' x
      have hsq : Real.sqrt (x : ℝ) ≤ (y : ℝ) + 1 := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (y : ℝ) + 1)]
        exact Real.sqrt_le_sqrt (by push_cast at hlt; linarith)
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
      linarith
    have hlogy_ge : L / 3 ≤ Real.log (y : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hy_ge_half_sqrt
      rw [Real.log_div (Real.sqrt_pos.mpr hx_pos).ne' (by norm_num), Real.log_sqrt hx_pos.le] at h1
      linarith
    have hlogy_le : Real.log (y : ℝ) ≤ L :=
      Real.log_le_log hy_pos (hy_le_sqrt.trans (by
        have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
        calc
          Real.sqrt (x : ℝ) ≤ Real.sqrt ((x : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (x : ℝ) := Real.sqrt_sq hx_pos.le))
    let D : ℕ := ⌊((x : ℝ) * L) ^ ((1 : ℝ) / 3)⌋₊
    have hxL_pos : 0 < (x : ℝ) * L := mul_pos hx_pos hL_pos
    have hD_le_rpow : (D : ℝ) ≤ ((x : ℝ) * L) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hx13_le_D : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ (D : ℝ) := by
      have hL13_ge2 : (2 : ℝ) ≤ L ^ ((1 : ℝ) / 3) := by
        have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ L := by norm_num; linarith
        have h1 := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
      have hx13_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
        have hx8 : (2 : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) := by
          have : 8 ≤ x := le_trans (by decide : 8 ≤ 2 ^ 30) hsmall
          exact_mod_cast this
        have h1 := Real.rpow_le_rpow (by positivity) hx8 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
      have hmul : 2 * (x : ℝ) ^ ((1 : ℝ) / 3) ≤ ((x : ℝ) * L) ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow hx_pos.le hL_pos.le]
        have := mul_le_mul_of_nonneg_left hL13_ge2 (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 3))
        linarith
      have hlt := Nat.lt_floor_add_one (((x : ℝ) * L) ^ ((1 : ℝ) / 3))
      change ((x : ℝ) * L) ^ ((1 : ℝ) / 3) < (D : ℝ) + 1 at hlt
      linarith
    have hD_ge_half : ((x : ℝ) * L) ^ ((1 : ℝ) / 3) / 2 ≤ (D : ℝ) := by
      have hge4 : (4 : ℝ) ≤ ((x : ℝ) * L) ^ ((1 : ℝ) / 3) := by
        have h64 : (4 : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) * L := by
          have hx100 : (100 : ℝ) ≤ (x : ℝ) := by
            have : 100 ≤ x := le_trans (by decide : 100 ≤ 2 ^ 30) hsmall
            exact_mod_cast this
          norm_num; nlinarith only [hx100, hL_ge15]
        have h1 := Real.rpow_le_rpow (by positivity) h64 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
      have hlt := Nat.lt_floor_add_one (((x : ℝ) * L) ^ ((1 : ℝ) / 3))
      change ((x : ℝ) * L) ^ ((1 : ℝ) / 3) < (D : ℝ) + 1 at hlt
      linarith
    have hD4 : 4 ≤ D := by
      have h1 : (4 : ℝ) ≤ (D : ℝ) := by
        have hx13_ge4 : (4 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
          have hx64 : (4 : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) := by
            have : 64 ≤ x := le_trans (by decide : 64 ≤ 2 ^ 30) hsmall
            exact_mod_cast this
          have h2 := Real.rpow_le_rpow (by positivity) hx64 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
        linarith
      exact_mod_cast h1
    have hD_le_y : D ≤ y := by
      have hD3 : (D : ℝ) ^ (3 : ℕ) ≤ (y : ℝ) ^ (3 : ℕ) := by
        have h1 : (D : ℝ) ^ (3 : ℕ) ≤ (x : ℝ) * L := by
          calc
            (D : ℝ) ^ (3 : ℕ) ≤ (((x : ℝ) * L) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_rpow 3
            _ = (x : ℝ) * L := by rw [← Real.rpow_natCast, ← Real.rpow_mul hxL_pos.le]; norm_num
        have hL_small : L ≤ Real.sqrt (x : ℝ) / 8 := by
          have hx14_pos : 0 < (x : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hx_pos _
          have hlog14 : L ≤ 4 * (x : ℝ) ^ ((1 : ℝ) / 4) := by
            have hle := Real.log_le_sub_one_of_pos hx14_pos
            rw [Real.log_rpow hx_pos] at hle
            linarith
          have hx14_ge : (32 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
            have hx20 : ((2 : ℝ) ^ (20 : ℕ)) ≤ (x : ℝ) := by
              have : 2 ^ 20 ≤ x := le_trans (Nat.pow_le_pow_right (by decide) (by decide : 20 ≤ 30)) hsmall
              exact_mod_cast this
            have h2 := Real.rpow_le_rpow (by positivity) hx20 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
          have hsq : (x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (x : ℝ) := by
            rw [← Real.rpow_add hx_pos, Real.sqrt_eq_rpow]; norm_num
          nlinarith only [hlog14, hx14_ge, hsq, hx14_pos]
        have hy3_ge : (x : ℝ) * (Real.sqrt (x : ℝ) / 8) ≤ (y : ℝ) ^ (3 : ℕ) := by
          have h2 := pow_le_pow_left₀ (by positivity) hy_ge_half_sqrt 3
          have hpow : (Real.sqrt (x : ℝ) / 2) ^ (3 : ℕ) = (x : ℝ) * (Real.sqrt (x : ℝ) / 8) := by
            have hsq : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt hx_pos.le
            calc
              (Real.sqrt (x : ℝ) / 2) ^ (3 : ℕ)
                  = (Real.sqrt (x : ℝ) ^ 2 * Real.sqrt (x : ℝ)) / 8 := by ring
              _ = (x : ℝ) * (Real.sqrt (x : ℝ) / 8) := by rw [hsq]; ring
          linarith
        have h3 := mul_le_mul_of_nonneg_left hL_small hx_pos.le
        linarith
      by_contra hgt
      have : (y : ℝ) ^ (3 : ℕ) < (D : ℝ) ^ (3 : ℕ) := by
        exact_mod_cast Nat.pow_lt_pow_left (by omega : y < D) (by decide)
      linarith
    have hlogD_ge : L / 3 ≤ Real.log (D : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hx13_le_D
      rw [Real.log_rpow hx_pos] at h1
      linarith
    -- Combine `rosser_admissible_count_bound` and `rosser_excess_card_bound`!
    have hmain := rosser_admissible_count_bound A hA_adm x D (by omega) (by omega) hD_le_y
    have hexcess := rosser_excess_card_bound y D hy64 hD4 hD_le_y
    -- Bound each of the 4 error terms by `c_i * x^(2/3) / L^(4/3)`!
    have hT1 : 6 * (x : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤
        36 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      calc
        6 * (x : ℝ) / ((D : ℝ) * Real.log (D : ℝ))
            ≤ 6 * (x : ℝ) / ((((x : ℝ) * L) ^ ((1 : ℝ) / 3) / 2) * (L / 3)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul hD_ge_half hlogD_ge (by positivity) (by positivity))
        _ = 36 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
              rw [Real.mul_rpow hx_pos.le hL_pos.le]
              have hx_eq : (x : ℝ) = (x : ℝ) ^ ((2 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hx_pos]; norm_num
              have hL_eq : L ^ ((1 : ℝ) / 3) * L = L ^ ((4 : ℝ) / 3) := by
                rw [show L ^ ((1 : ℝ) / 3) * L = L ^ ((1 : ℝ) / 3) * L ^ (1 : ℝ) by
                  rw [Real.rpow_one], ← Real.rpow_add hL_pos]; norm_num
              have hx13_ne : (x : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
              have hL13_ne : L ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
              have hL43_ne : L ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
              rw [div_eq_div_iff (by positivity) hL43_ne]
              calc
                6 * (x : ℝ) * L ^ ((4 : ℝ) / 3)
                    = 6 * ((x : ℝ) ^ ((2 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ ((1 : ℝ) / 3) * L) := by
                      rw [← hx_eq, hL_eq]
                _ = 36 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((x : ℝ) ^ ((1 : ℝ) / 3) * L ^ ((1 : ℝ) / 3) / 2 * (L / 3)) := by ring
    have hT2 : 36 * (D : ℝ) ^ 2 / (Real.log (D : ℝ)) ^ 2 ≤
        324 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      have hD2 : (D : ℝ) ^ 2 ≤ (x : ℝ) ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) := by
        calc
          (D : ℝ) ^ 2 ≤ (((x : ℝ) * L) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_rpow 2
          _ = ((x : ℝ) * L) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxL_pos.le]; norm_num
          _ = (x : ℝ) ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) := Real.mul_rpow hx_pos.le hL_pos.le
      calc
        36 * (D : ℝ) ^ 2 / (Real.log (D : ℝ)) ^ 2
            ≤ 36 * ((x : ℝ) ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) / (L / 3) ^ 2 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hD2 (by norm_num))
                (by positivity) (pow_le_pow_left₀ (by positivity) hlogD_ge 2)
        _ = 324 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
              have hL43_ne : L ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
              have hL_eq : L ^ ((2 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) = L ^ 2 := by
                rw [← Real.rpow_add hL_pos]; norm_num
              rw [div_eq_div_iff (by positivity) hL43_ne]
              calc
                36 * ((x : ℝ) ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3)) * L ^ ((4 : ℝ) / 3)
                    = 36 * (x : ℝ) ^ ((2 : ℝ) / 3) * (L ^ ((2 : ℝ) / 3) * L ^ ((4 : ℝ) / 3)) := by ring
                _ = 36 * (x : ℝ) ^ ((2 : ℝ) / 3) * L ^ 2 := by rw [hL_eq]
                _ = 324 * (x : ℝ) ^ ((2 : ℝ) / 3) * (L / 3) ^ 2 := by ring
    have hT3 : 576 * (y : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (Real.log (y : ℝ)) + 20) ^ 2 / (Real.log (y : ℝ)) ^ 2 ≤
        3000000 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      have hy43 : (y : ℝ) ^ ((4 : ℝ) / 3) ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := by
        calc
          (y : ℝ) ^ ((4 : ℝ) / 3) ≤ (Real.sqrt (x : ℝ)) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow hy_pos.le hy_le_sqrt (by norm_num)
          _ = (x : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
      have hloglog : Real.log (Real.log (y : ℝ)) + 20 ≤ 23 * L ^ ((1 : ℝ) / 3) := by
        have h1 : Real.log (Real.log (y : ℝ)) ≤ Real.log L :=
          Real.log_le_log (by linarith) hlogy_le
        have h2 : Real.log L ≤ 3 * L ^ ((1 : ℝ) / 3) := by
          have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 3))
          rw [Real.log_rpow hL_pos] at hle
          linarith
        have hL13_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hloglog_nn : 0 ≤ Real.log (Real.log (y : ℝ)) + 20 := by
        have hlogy_ge1 : (1 : ℝ) ≤ Real.log (y : ℝ) := by linarith
        have := Real.log_nonneg hlogy_ge1
        linarith
      have hll_sq : (Real.log (Real.log (y : ℝ)) + 20) ^ 2 ≤ 529 * L ^ ((2 : ℝ) / 3) := by
        have h1 := pow_le_pow_left₀ hloglog_nn hloglog 2
        have h2 : (23 * L ^ ((1 : ℝ) / 3)) ^ 2 = 529 * L ^ ((2 : ℝ) / 3) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hL_pos.le]; norm_num
        linarith
      calc
        576 * (y : ℝ) ^ ((4 : ℝ) / 3) * (Real.log (Real.log (y : ℝ)) + 20) ^ 2 / (Real.log (y : ℝ)) ^ 2
            ≤ 576 * (x : ℝ) ^ ((2 : ℝ) / 3) * (529 * L ^ ((2 : ℝ) / 3)) / (L / 3) ^ 2 := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ (by positivity) hlogy_ge 2)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hy43 (by norm_num)) hll_sq (sq_nonneg _) (by positivity)
        _ = (576 * 529 * 9) * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
              have hL43_ne : L ^ ((4 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hL_pos _).ne'
              have hL_eq : L ^ ((2 : ℝ) / 3) * L ^ ((4 : ℝ) / 3) = L ^ 2 := by
                rw [← Real.rpow_add hL_pos]; norm_num
              rw [div_eq_div_iff (by positivity) hL43_ne]
              calc
                576 * (x : ℝ) ^ ((2 : ℝ) / 3) * (529 * L ^ ((2 : ℝ) / 3)) * L ^ ((4 : ℝ) / 3)
                    = 576 * 529 * (x : ℝ) ^ ((2 : ℝ) / 3) * (L ^ ((2 : ℝ) / 3) * L ^ ((4 : ℝ) / 3)) := by ring
                _ = 576 * 529 * (x : ℝ) ^ ((2 : ℝ) / 3) * L ^ 2 := by rw [hL_eq]
                _ = (576 * 529 * 9) * (x : ℝ) ^ ((2 : ℝ) / 3) * (L / 3) ^ 2 := by ring
        _ ≤ 3000000 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
              have hnn : 0 ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hx_pos.le _
              nlinarith only [hnn]
    have hT4 : 3 * Real.sqrt (x : ℝ) + (y : ℝ) ^ ((6 : ℝ) / 5) ≤
        400 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      have hy65 : (y : ℝ) ^ ((6 : ℝ) / 5) ≤ (x : ℝ) ^ ((3 : ℝ) / 5) := by
        calc
          (y : ℝ) ^ ((6 : ℝ) / 5) ≤ (Real.sqrt (x : ℝ)) ^ ((6 : ℝ) / 5) :=
            Real.rpow_le_rpow hy_pos.le hy_le_sqrt (by norm_num)
          _ = (x : ℝ) ^ ((3 : ℝ) / 5) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
      have hsq_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
      have hL_x20 : L ≤ 20 * (x : ℝ) ^ ((1 : ℝ) / 20) := by
        have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 20))
        rw [Real.log_rpow hx_pos] at hle
        linarith
      have hL43_x15 : L ^ ((4 : ℝ) / 3) ≤ 100 * (x : ℝ) ^ ((1 : ℝ) / 15) := by
        calc
          L ^ ((4 : ℝ) / 3) ≤ (20 * (x : ℝ) ^ ((1 : ℝ) / 20)) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow hL_pos.le hL_x20 (by norm_num)
          _ = (20 : ℝ) ^ ((4 : ℝ) / 3) * ((x : ℝ) ^ ((1 : ℝ) / 20)) ^ ((4 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx_pos.le _)
          _ = (20 : ℝ) ^ ((4 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 15) := by
            rw [← Real.rpow_mul hx_pos.le]; norm_num
          _ ≤ 100 * (x : ℝ) ^ ((1 : ℝ) / 15) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
            have h20 : (20 : ℝ) ^ ((4 : ℝ) / 3) ≤ (100 : ℝ) := by
              have h1 : (20 : ℝ) ^ (4 : ℕ) ≤ (100 : ℝ) ^ (3 : ℕ) := by norm_num
              have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by norm_num)] at h2
              norm_num at h2; exact h2
            exact h20
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      calc
        (3 * Real.sqrt (x : ℝ) + (y : ℝ) ^ ((6 : ℝ) / 5)) * L ^ ((4 : ℝ) / 3)
            ≤ (4 * (x : ℝ) ^ ((3 : ℝ) / 5)) * (100 * (x : ℝ) ^ ((1 : ℝ) / 15)) :=
              mul_le_mul (by linarith) hL43_x15 (Real.rpow_nonneg hL_pos.le _) (by positivity)
        _ = 400 * ((x : ℝ) ^ ((3 : ℝ) / 5) * (x : ℝ) ^ ((1 : ℝ) / 15)) := by ring
        _ = 400 * (x : ℝ) ^ ((2 : ℝ) / 3) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hsum_all : (36 + 324 + 3000000 + 400 : ℝ) * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) ≤
        10 ^ 10 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
      have hnn : 0 ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hx_pos.le _
      nlinarith only [hnn]
    have hsum_eq : 36 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) +
        324 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) +
        3000000 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) +
        400 * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) =
        (36 + 324 + 3000000 + 400 : ℝ) * (x : ℝ) ^ ((2 : ℝ) / 3) / L ^ ((4 : ℝ) / 3) := by ring
    linarith only [hmain, hexcess, hT1, hT2, hT3, hT4, hsum_all, hsum_eq]

/-- **Proposition A** (`O(x^(2/3))` upper bound for maximal admissible sets):
    Immediate corollary of `erdos1102_theorem_A_plus`. -/
theorem erdos1102_proposition_A :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      (admissibleMaxCard x : ℝ) - (6 / Real.pi ^ 2) * (x : ℝ) ≤
        C * (x : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀_pos, hAplus⟩ := erdos1102_theorem_A_plus
  refine ⟨max (4 * C₀) 4, by positivity, fun x hx1 => ?_⟩
  by_cases hx2 : x < 2
  · have hx_eq : x = 1 := by omega
    subst hx_eq
    obtain ⟨A, _, hA_eq⟩ := exists_admissible_eq_admissibleMaxCard 1
    have h1 : (admissibleMaxCard 1 : ℝ) ≤ 1 := by
      rw [← hA_eq]; exact_mod_cast countIn_le_self A 1
    have hpi_nn : 0 ≤ (6 / Real.pi ^ 2) * ((1 : ℕ) : ℝ) := by positivity
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    have hmax4 : (4 : ℝ) ≤ max (4 * C₀) 4 := le_max_right _ _
    linarith
  · push Not at hx2
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
      have := Real.log_le_log (Real.exp_pos (1 / 2)) h
      rwa [Real.log_exp] at this
    have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log (x : ℝ) :=
      hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hx2))
    have hpow_ge : (1 / 4 : ℝ) ≤ (Real.log (x : ℝ)) ^ ((4 : ℝ) / 3) := by
      calc
        (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ (Real.log (x : ℝ)) ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) hlogx_ge (by norm_num)
    have hdiv : C₀ * (x : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (x : ℝ)) ^ ((4 : ℝ) / 3) ≤
        (4 * C₀) * (x : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_le_iff₀ (by linarith)]
      have hnn : 0 ≤ C₀ * (x : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      have := mul_le_mul_of_nonneg_left hpow_ge hnn
      linarith
    have hle_max : (4 * C₀) * (x : ℝ) ^ ((2 : ℝ) / 3) ≤ max (4 * C₀) 4 * (x : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg x) _)
    exact (hAplus x hx2).trans (hdiv.trans hle_max)

/-! ### Part 4B: Proposition A' (Excess Over Squarefrees and Walfisz Transfer) -/

/-- Analytic ratio bound for Proposition A': converts the prime-window sum lower bound
    into `(1 / 10^15) * sqrt x / sqrt (L * log L)`. -/
private lemma propA_prime_ratio_bound (x k : ℕ) (L P : ℝ)
    (hx_pos : (0 : ℝ) < (x : ℝ)) (hk_pos : 0 < k) (hL_pos : 0 < L)
    (hL_ge : Real.exp 100 ≤ L) (hlogL_pos : 0 < Real.log L)
    (hL_eq : L = Real.log (x : ℝ))
    (hP_eq : P = Real.sqrt ((x : ℝ) / (k : ℝ)))
    (hP_ge2 : (2 : ℝ) ≤ P)
    (hk_ge : L / (13 * Real.exp 14 * Real.log L) ≤ (k : ℝ)) :
    (1 / 10 ^ 15 : ℝ) * Real.sqrt (x : ℝ) / Real.sqrt (L * Real.log L) ≤
      (x : ℝ) / (4 * Real.exp 14 * P * Real.log (Real.exp 14 * P)) := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hP_pos : 0 < P := by linarith
  have he14_le : Real.exp 14 ≤ 3 ^ 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 14
  have he14_ge : (1 : ℝ) ≤ Real.exp 14 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hlogEP_le : Real.log (Real.exp 14 * P) ≤ L := by
    rw [Real.log_mul (Real.exp_pos 14).ne' hP_pos.ne', Real.log_exp]
    have hP_le_sqrt : P ≤ Real.sqrt (x : ℝ) := by
      rw [hP_eq]
      apply Real.sqrt_le_sqrt
      exact div_le_self hx_pos.le (by exact_mod_cast hk_pos)
    have hlogP : Real.log P ≤ L / 2 := by
      have h1 := Real.log_le_log hP_pos hP_le_sqrt
      rw [Real.log_sqrt hx_pos.le, ← hL_eq] at h1
      exact h1
    have hL28 : (28 : ℝ) ≤ L := by linarith [Real.add_one_le_exp (100 : ℝ)]
    linarith
  have hlogEP_pos : 0 < Real.log (Real.exp 14 * P) := Real.log_pos (by nlinarith)
  have hstep1 : (x : ℝ) / (4 * Real.exp 14 * P * L) ≤
      (x : ℝ) / (4 * Real.exp 14 * P * Real.log (Real.exp 14 * P)) :=
    div_le_div_of_nonneg_left hx_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left hlogEP_le (by positivity))
  refine le_trans ?_ hstep1
  have hsq_k : Real.sqrt (L / (13 * Real.exp 14 * Real.log L)) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt hk_ge
  have hconst : 4 * Real.exp 14 * Real.sqrt (13 * Real.exp 14) ≤ (10 ^ 15 : ℝ) := by
    have hsq : (4 * Real.exp 14 * Real.sqrt (13 * Real.exp 14)) ^ 2 ≤ ((10 ^ 15 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : (4 * Real.exp 14) ^ 2 * (13 * Real.exp 14) ≤ (4 * (3 : ℝ) ^ 14) ^ 2 * (13 * (3 : ℝ) ^ 14) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (by linarith) (by positivity) (by positivity)
      have h2 : (4 * (3 : ℝ) ^ 14) ^ 2 * (13 * (3 : ℝ) ^ 14) ≤ ((10 ^ 15 : ℝ)) ^ 2 := by norm_num
      linarith
    nlinarith only [hsq, (by positivity : 0 ≤ 4 * Real.exp 14 * Real.sqrt (13 * Real.exp 14))]
  have hP_div : P = Real.sqrt (x : ℝ) / Real.sqrt (k : ℝ) := by
    rw [hP_eq, Real.sqrt_div hx_pos.le (k : ℝ)]
  have hrew : (x : ℝ) / (4 * Real.exp 14 * P * L) =
      Real.sqrt (x : ℝ) * Real.sqrt (k : ℝ) / (4 * Real.exp 14 * L) := by
    rw [hP_div]
    have hsqx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
    have hsqx_ne : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hsqk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_posR).ne'
    field_simp [hsqx_ne, hsqk_ne, (Real.exp_pos 14).ne', hL_pos.ne']
    linarith only [hsqx]
  rw [hrew]
  have hsq_split : Real.sqrt (L / (13 * Real.exp 14 * Real.log L)) =
      Real.sqrt L / (Real.sqrt (13 * Real.exp 14) * Real.sqrt (Real.log L)) := by
    rw [Real.sqrt_div hL_pos.le, Real.sqrt_mul (by positivity)]
  have hsq_LL : Real.sqrt (L * Real.log L) = Real.sqrt L * Real.sqrt (Real.log L) :=
    Real.sqrt_mul hL_pos.le _
  rw [hsq_LL]
  calc
    (1 / 10 ^ 15 : ℝ) * Real.sqrt (x : ℝ) / (Real.sqrt L * Real.sqrt (Real.log L))
        ≤ Real.sqrt (x : ℝ) / (4 * Real.exp 14 * Real.sqrt (13 * Real.exp 14) * (Real.sqrt L * Real.sqrt (Real.log L))) := by
          rw [show (1 / 10 ^ 15 : ℝ) * Real.sqrt (x : ℝ) / (Real.sqrt L * Real.sqrt (Real.log L)) =
              Real.sqrt (x : ℝ) / (10 ^ 15 * (Real.sqrt L * Real.sqrt (Real.log L))) by ring]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_right hconst (by positivity))
    _ = Real.sqrt (x : ℝ) * (Real.sqrt L / (Real.sqrt (13 * Real.exp 14) * Real.sqrt (Real.log L))) /
          (4 * Real.exp 14 * L) := by
          have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
          have hsqL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
          have hsqLL_ne : Real.sqrt (Real.log L) ≠ 0 := (Real.sqrt_pos.mpr hlogL_pos).ne'
          have hsq13_ne : Real.sqrt (13 * Real.exp 14) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hsqL_ne, hsqLL_ne, hsq13_ne, (Real.exp_pos 14).ne', hL_pos.ne']
          rw [Real.sq_sqrt hL_pos.le]
    _ = Real.sqrt (x : ℝ) * Real.sqrt (L / (13 * Real.exp 14 * Real.log L)) / (4 * Real.exp 14 * L) := by
          rw [hsq_split]
    _ ≤ Real.sqrt (x : ℝ) * Real.sqrt (k : ℝ) / (4 * Real.exp 14 * L) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_k (Real.sqrt_nonneg _)) (by positivity)

/-- **Proposition A'** (unconditional excess over `squarefreeCountIcc`):
    There exist explicit constants `c > 0` and `X₀ : ℕ` such that for all `x >= X₀`,
    `admissibleMaxCard x >= squarefreeCountIcc x + c * sqrt x / sqrt (log x * log (log x))`. -/
theorem erdos1102_proposition_A_prime_excess_over_squarefree :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (squarefreeCountIcc x : ℝ) +
        c * Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) ≤
      (admissibleMaxCard x : ℝ) := by
  refine ⟨(1 : ℝ) / 10 ^ 15, by norm_num, Nat.ceil (Real.exp (Real.exp 100)) + 1, fun x hx => ?_⟩
  have hx_exp : Real.exp (Real.exp 100) ≤ (x : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.exp 100)) ≤ x := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  let L : ℝ := Real.log (x : ℝ)
  have hL_ge : Real.exp 100 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_exp
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 100) hL_ge
  have hlogL_ge : (100 : ℝ) ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos 100) hL_ge
    rwa [Real.log_exp] at h1
  have hlogL_pos : 0 < Real.log L := by linarith
  have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have he14_le : Real.exp 14 ≤ 3 ^ 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 14
  have he14_ge : (1 : ℝ) ≤ Real.exp 14 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have hlog4_ge : (1 : ℝ) ≤ Real.log 4 := by
    have h1 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_three]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog4_le : Real.log 4 ≤ 3 / 2 := log_four_le_three_halves
  -- Small primes up to `Q = ⌊L / (8 * log 4)⌋₊`, count `k = P_small.card`, product `M = ∏_{p <= Q} p^2`
  let Q : ℕ := ⌊L / (8 * Real.log 4)⌋₊
  have hQ_le : (Q : ℝ) ≤ L / (8 * Real.log 4) := Nat.floor_le (by positivity)
  have hQ_le_L : (Q : ℝ) ≤ L := hQ_le.trans (div_le_self hL_pos.le (by linarith))
  have hQ_ge : L / 13 ≤ (Q : ℝ) := by
    have h1 : L / 12 ≤ L / (8 * Real.log 4) :=
      div_le_div_of_nonneg_left hL_pos.le (by positivity) (by linarith)
    have hL_big : (156 : ℝ) ≤ L := by
      have h2 := Real.add_one_le_exp (100 : ℝ)
      have h3 : (156 : ℝ) ≤ Real.exp 100 := by
        have h4 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
          rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he1_ge2 100
        have h5 : (156 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
        linarith
      linarith
    have hlt := Nat.lt_floor_add_one (L / (8 * Real.log 4))
    change L / (8 * Real.log 4) < (Q : ℝ) + 1 at hlt
    linarith
  have hQ_ge_e14 : Real.exp 14 ≤ (Q : ℝ) := by
    have h13 : (13 : ℝ) ≤ Real.exp 86 := by linarith [Real.add_one_le_exp (86 : ℝ)]
    have heq : Real.exp 14 * Real.exp 86 = Real.exp 100 := by rw [← Real.exp_add]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h13 (Real.exp_pos 14).le
    linarith
  let P_small := (Finset.Icc 1 Q).filter Nat.Prime
  let k : ℕ := P_small.card
  let M : ℕ := ∏ p ∈ P_small, p ^ 2
  have hk_ge : L / (13 * Real.exp 14 * Real.log L) ≤ (k : ℝ) := by
    have hth := chebyshev_theta_ge_elementary hQ_ge_e14
    have hth_le : Chebyshev.theta (Q : ℝ) ≤ (k : ℝ) * Real.log L := by
      rw [← ChebyshevTheta.theta_eq_chebyshev_theta, ChebyshevTheta.theta]
      have hset : (Finset.range (Q + 1)).filter Nat.Prime = P_small := by
        ext p; simp only [P_small, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
        · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
      rw [hset]
      calc
        ∑ p ∈ P_small, Real.log (p : ℝ) ≤ ∑ _p ∈ P_small, Real.log L := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hp_leQ : (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          exact Real.log_le_log hp_pos (hp_leQ.trans hQ_le_L)
        _ = (k : ℝ) * Real.log L := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    have h1 : L / 13 ≤ Real.exp 14 * Chebyshev.theta (Q : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hth (Real.exp_pos 14).le
      rw [mul_div_cancel₀ _ (Real.exp_pos 14).ne'] at h2
      linarith
    have h2 := mul_le_mul_of_nonneg_left hth_le (Real.exp_pos 14).le
    have h3 : (k : ℝ) * (13 * Real.exp 14 * Real.log L) = 13 * (Real.exp 14 * ((k : ℝ) * Real.log L)) := by ring
    linarith
  have hk_big : 10000 * Real.exp 28 ≤ (k : ℝ) := by
    have hlogL_le : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hL_pos] at hle
      linarith
    have hL34 : Real.exp 75 ≤ L ^ ((3 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (Real.exp_pos 100).le hL_ge (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [← Real.exp_mul] at h1; norm_num at h1; exact h1
    have he33 : (520000 : ℝ) ≤ Real.exp 33 := by
      have h1 : (2 : ℝ) ^ (33 : ℕ) ≤ Real.exp 33 := by
        rw [show (33 : ℝ) = ((33 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he1_ge2 33
      have h2 : (520000 : ℝ) ≤ (2 : ℝ) ^ (33 : ℕ) := by norm_num
      linarith
    have hL_split : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by
      rw [← Real.rpow_add hL_pos]; norm_num
    have he75_eq : Real.exp 33 * Real.exp 14 * Real.exp 28 = Real.exp 75 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have hstep : 10000 * Real.exp 28 * (13 * Real.exp 14 * Real.log L) ≤ L := by
      calc
        10000 * Real.exp 28 * (13 * Real.exp 14 * Real.log L)
            ≤ 10000 * Real.exp 28 * (13 * Real.exp 14 * (4 * L ^ ((1 : ℝ) / 4))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogL_le (by positivity)) (by positivity)
        _ = (520000 * Real.exp 14 * Real.exp 28) * L ^ ((1 : ℝ) / 4) := by ring
        _ ≤ (Real.exp 33 * Real.exp 14 * Real.exp 28) * L ^ ((1 : ℝ) / 4) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL_pos.le _)
              have := mul_le_mul_of_nonneg_right he33 (by positivity : 0 ≤ Real.exp 14 * Real.exp 28)
              linarith
        _ = Real.exp 75 * L ^ ((1 : ℝ) / 4) := by rw [he75_eq]
        _ ≤ L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hL34 (Real.rpow_nonneg hL_pos.le _)
        _ = L := hL_split
    have hdiv : 10000 * Real.exp 28 ≤ L / (13 * Real.exp 14 * Real.log L) :=
      (le_div_iff₀ (by positivity)).mpr hstep
    exact hdiv.trans hk_ge
  have hk_pos : 0 < k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp 28 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
      linarith
    exact_mod_cast this
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_le_L : (k : ℝ) ≤ L := by
    have hc : k ≤ Q := by simpa [Nat.card_Icc] using Finset.card_filter_le (Finset.Icc 1 Q) Nat.Prime
    exact (Nat.cast_le.mpr hc).trans hQ_le_L
  have hM_le : (M : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
    refine (prod_primes_sq_le_exp Q).trans ?_
    rw [Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * (Q : ℝ) * Real.log 4 ≤ L / 4 := by
      have := mul_le_mul_of_nonneg_right hQ_le (by positivity : 0 ≤ 2 * Real.log 4)
      have h2 : L / (8 * Real.log 4) * (2 * Real.log 4) = L / 4 := by
        field_simp [(by linarith : Real.log 4 ≠ 0)]; ring
      linarith
    linarith
  have hL_le_x14 : L ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : L ≤ 8 * (x : ℝ) ^ ((1 : ℝ) / 8) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 8))
      rw [Real.log_rpow hx_pos] at hle
      linarith
    have hx18_ge : (8 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 8) := by
      have h8 : (8 : ℝ) ^ (8 : ℕ) ≤ (x : ℝ) := by
        have h2 : Real.exp 100 ≥ (24 : ℝ) := by linarith [Real.add_one_le_exp (100 : ℝ)]
        have h3 : (8 : ℝ) ^ (8 : ℕ) ≤ Real.exp 24 := by
          have h4 : (2 : ℝ) ^ (24 : ℕ) ≤ Real.exp 24 := by
            rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) he1_ge2 24
          have h5 : (8 : ℝ) ^ (8 : ℕ) = (2 : ℝ) ^ (24 : ℕ) := by norm_num
          linarith
        exact h3.trans ((Real.exp_le_exp.mpr h2).trans hx_exp)
      have hr := Real.rpow_le_rpow (by positivity) h8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
    have hmul : (x : ℝ) ^ ((1 : ℝ) / 8) * (x : ℝ) ^ ((1 : ℝ) / 8) = (x : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    nlinarith only [h1, hx18_ge, hmul, Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 8)]
  -- Set `P = sqrt (x / k)`, `P_nat = ⌊P⌋₊`, `A = {n ∈ Icc 1 x | ∀ r <= P_nat, r.Prime → ¬ r^2 ∣ n}`!
  let P : ℝ := Real.sqrt ((x : ℝ) / (k : ℝ))
  let P_nat : ℕ := ⌊P⌋₊
  have hP_pos : 0 < P := Real.sqrt_pos.mpr (div_pos hx_pos hk_posR)
  have hP_sq : P ^ 2 = (x : ℝ) / (k : ℝ) := Real.sq_sqrt (div_nonneg hx_pos.le hk_posR.le)
  have hP_ge_x38 : (x : ℝ) ^ ((3 : ℝ) / 8) ≤ P := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg hx_pos.le _)]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hk_posR]
    calc
      ((x : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 * (k : ℝ)
          = (x : ℝ) ^ ((3 : ℝ) / 4) * (k : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      _ ≤ (x : ℝ) ^ ((3 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left (hk_le_L.trans hL_le_x14) (Real.rpow_nonneg hx_pos.le _)
      _ = (x : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hM_lt_P2 : (M : ℝ) < P ^ 2 := by
    rw [hP_sq, lt_div_iff₀ hk_posR]
    have hx12_lt_x : (x : ℝ) ^ ((1 : ℝ) / 2) < (x : ℝ) := by
      have hx_gt1 : (1 : ℝ) < (x : ℝ) := by
        have := Real.add_one_le_exp (Real.exp 100); linarith [Real.exp_pos 100]
      conv_rhs => rw [← Real.rpow_one (x : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hx_gt1 (by norm_num)
    calc
      (M : ℝ) * (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_le_mul hM_le (hk_le_L.trans hL_le_x14) (Nat.cast_nonneg k) (Real.rpow_nonneg hx_pos.le _)
      _ = (x : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ < (x : ℝ) := hx12_lt_x
  have hQ_le_Pnat : Q ≤ P_nat := by
    apply Nat.le_floor
    have hx14_le_x38 : (x : ℝ) ^ ((1 : ℝ) / 4) ≤ (x : ℝ) ^ ((3 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by
        have := Real.add_one_le_exp (Real.exp 100); linarith [Real.exp_pos 100]) (by norm_num)
    exact (hQ_le_L.trans hL_le_x14).trans (hx14_le_x38.trans hP_ge_x38)
  -- Define the admissible set `A`!
  let A_fin : Finset ℕ := (Finset.Icc 1 x).filter (fun n => ∀ r ≤ P_nat, r.Prime → ¬ r ^ 2 ∣ n)
  let A : Set ℕ := (A_fin : Set ℕ)
  have hA_adm : IsAdmissible A := by
    intro p hp
    by_cases hpP : p ≤ P_nat
    · refine ⟨0, fun a ha h0 => ?_⟩
      have ha' := (Finset.mem_filter.mp ha).2
      exact ha' p hpP hp ((ZMod.natCast_eq_zero_iff a (p ^ 2)).mp h0)
    · by_cases hpx : x < p ^ 2
      · refine ⟨0, fun a ha h0 => ?_⟩
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have hdvd : p ^ 2 ∣ a := (ZMod.natCast_eq_zero_iff a (p ^ 2)).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · -- `P_nat < p` and `p^2 <= x`: CRT on the `k` primes `q_0 < ... < q_{k-1}` in `P_small`!
        have hp_gtP : P < (p : ℝ) := by
          have h1 : P_nat + 1 ≤ p := by omega
          have h2 : (P_nat : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
          have hlt := Nat.lt_floor_add_one P
          linarith
        have hP2_lt_p2 : P ^ 2 < (p : ℝ) ^ 2 := by nlinarith only [hp_gtP, hP_pos]
        have hM_lt_p2 : M < p ^ 2 := by
          have : (M : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hx_lt_kp2 : x < k * p ^ 2 := by
          have h1 : (x : ℝ) < (k : ℝ) * (p : ℝ) ^ 2 := by
            rw [hP_sq, div_lt_iff₀ hk_posR] at hP2_lt_p2; linarith
          exact_mod_cast h1
        let eP := P_small.orderIsoOfFin rfl
        let target : (q : ℕ) → ZMod (q ^ 2) := fun q =>
          if hq : q ∈ P_small then -(((eP.symm ⟨q, hq⟩).val * p ^ 2 : ℕ) : ZMod (q ^ 2)) else 0
        have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos 2
        have hPsm_pos : ∀ q ∈ P_small, 0 < q ^ 2 := fun q hq => pow_pos (Finset.mem_filter.mp hq).2.pos 2
        have hPsm_cop : (P_small : Set ℕ).Pairwise (fun q₁ q₂ => Nat.Coprime (q₁ ^ 2) (q₂ ^ 2)) := by
          intro q₁ h1 q₂ h2 hne
          exact ((Nat.coprime_primes (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2).mpr hne).pow 2 2
        obtain ⟨B_crt, hB_crt⟩ := exists_zmod_crt_finset P_small (fun q => q ^ 2) hPsm_pos hPsm_cop target
        have : NeZero M := ⟨hM_pos.ne'⟩
        let b : ℕ := if B_crt.val = 0 then M else B_crt.val
        have hb1 : 1 ≤ b := by
          dsimp only [b]; split_ifs with h0
          · omega
          · omega
        have hb_leM : b ≤ M := by
          dsimp only [b]; split_ifs
          · exact le_rfl
          · exact (ZMod.val_lt B_crt).le
        have hb_lt_p2 : b < p ^ 2 := lt_of_le_of_lt hb_leM hM_lt_p2
        have hb_crt : (b : ZMod M) = B_crt := by
          dsimp only [b]; split_ifs with h0
          · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val B_crt, h0, Nat.cast_zero]
          · exact ZMod.natCast_zmod_val B_crt
        refine ⟨(b : ZMod (p ^ 2)), fun a ha ha_eq => ?_⟩
        have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have ha_av := (Finset.mem_filter.mp ha).2
        have hmeq : a ≡ b [MOD p ^ 2] := (ZMod.natCast_eq_natCast_iff a b (p ^ 2)).mp ha_eq
        have hb_le_a : b ≤ a := by
          by_contra hlt
          have hdvd : p ^ 2 ∣ b - a := (Nat.modEq_iff_dvd' (by omega : a ≤ b)).mp hmeq
          have hpos : 0 < b - a := by omega
          have := Nat.le_of_dvd hpos hdvd
          omega
        obtain ⟨j, hj_eq⟩ := (Nat.modEq_iff_dvd' hb_le_a).mp hmeq.symm
        rw [mul_comm] at hj_eq
        have ha_form : a = b + j * p ^ 2 := by omega
        have hj_lt_k : j < k := by
          by_contra hge
          have h1 : k * p ^ 2 ≤ j * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) (by omega)
          omega
        let q : ℕ := (eP ⟨j, hj_lt_k⟩).val
        have hq_mem : q ∈ P_small := (eP ⟨j, hj_lt_k⟩).property
        have hq_pr : q.Prime := (Finset.mem_filter.mp hq_mem).2
        have hq_leQ : q ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
        have hq_leP : q ≤ P_nat := hq_leQ.trans hQ_le_Pnat
        have hb_q : (b : ZMod (q ^ 2)) = target q := (hB_crt b).mpr hb_crt q hq_mem
        have hsymm : eP.symm ⟨q, hq_mem⟩ = ⟨j, hj_lt_k⟩ := eP.symm_apply_apply ⟨j, hj_lt_k⟩
        have hq_dvd_a : q ^ 2 ∣ a := by
          rw [← ZMod.natCast_eq_zero_iff, ha_form, Nat.cast_add, hb_q]
          dsimp only [target]
          rw [dite_eq_left hq_mem, hsymm]
          ring
        exact ha_av q hq_leP hq_pr hq_dvd_a
  -- Lower bound `A_fin.card = countIn A x` via `SF(x) + ∑_{P_nat < q <= ⌊e^14 P⌋₊} SF(x / q^2)`!
  have hcount_eq : countIn A x = A_fin.card := by
    unfold countIn
    congr 1; ext n
    simp only [A, A_fin, Finset.mem_filter, Finset.mem_coe, and_iff_right_iff_imp]
    intro h; exact h.1
  let SF_fin := (Finset.Icc 1 x).filter Squarefree
  let W_primes := (Finset.Ioc P_nat ⌊Real.exp 14 * P⌋₊).filter Nat.Prime
  let Extra : Finset ℕ := W_primes.biUnion fun q =>
    ((Finset.Icc 1 (x / q ^ 2)).filter Squarefree).image (fun m => m * q ^ 2)
  have hSF_sub : SF_fin ⊆ A_fin := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hsf⟩
    refine Finset.mem_filter.mpr ⟨hnI, fun r _ hr hdvd => ?_⟩
    exact Nat.squarefree_iff_prime_squarefree.mp hsf r hr (by simpa [sq] using hdvd)
  have hExtra_sub : Extra ⊆ A_fin := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨q, hq, hnq⟩
    rcases Finset.mem_image.mp hnq with ⟨m, hm, rfl⟩
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_gt : P_nat < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hm_sf : Squarefree m := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hmI.1 (pow_pos hq_pr.pos 2),
      (Nat.mul_le_mul_right _ hmI.2).trans (Nat.div_mul_le_self x (q ^ 2))⟩, fun r hrP hr_pr hdvd => ?_⟩
    have hrq : r ≠ q := by omega
    have hcop : Nat.Coprime (r ^ 2) (q ^ 2) := ((Nat.coprime_primes hr_pr hq_pr).mpr hrq).pow 2 2
    have hdvd_m : r ^ 2 ∣ m := (hcop.dvd_mul_right).mp hdvd
    exact Nat.squarefree_iff_prime_squarefree.mp hm_sf r hr_pr (by simpa [sq] using hdvd_m)
  have hDisj : Disjoint SF_fin Extra := by
    rw [Finset.disjoint_left]
    intro n hnSF hnEx
    have hsf : Squarefree n := (Finset.mem_filter.mp hnSF).2
    rcases Finset.mem_biUnion.mp hnEx with ⟨q, hq, hnq⟩
    rcases Finset.mem_image.mp hnq with ⟨m, _, rfl⟩
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq2 : q * q ∣ m * q ^ 2 := by rw [← sq]; exact dvd_mul_left (q ^ 2) m
    exact Nat.squarefree_iff_prime_squarefree.mp hsf q hq_pr hq2
  have hPairDisj : (W_primes : Set ℕ).PairwiseDisjoint
      (fun q => ((Finset.Icc 1 (x / q ^ 2)).filter Squarefree).image (fun m => m * q ^ 2)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, heq⟩
    have hq₁_pr : q₁.Prime := (Finset.mem_filter.mp hq₁).2
    have hq₂_pr : q₂.Prime := (Finset.mem_filter.mp hq₂).2
    have hm₂_sf : Squarefree m₂ := (Finset.mem_filter.mp hm₂).2
    have hcop : Nat.Coprime (q₁ ^ 2) (q₂ ^ 2) := ((Nat.coprime_primes hq₁_pr hq₂_pr).mpr hne).pow 2 2
    have hdvd : q₁ ^ 2 ∣ m₂ * q₂ ^ 2 := by rw [heq]; exact dvd_mul_left _ _
    have hdvd_m2 : q₁ ^ 2 ∣ m₂ := (hcop.dvd_mul_right).mp hdvd
    exact Nat.squarefree_iff_prime_squarefree.mp hm₂_sf q₁ hq₁_pr (by simpa [sq] using hdvd_m2)
  have hExtra_card : Extra.card = ∑ q ∈ W_primes, squarefreeCountIcc (x / q ^ 2) := by
    rw [Finset.card_biUnion hPairDisj]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_pos : 0 < q ^ 2 := pow_pos (Finset.mem_filter.mp hq).2.pos 2
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hq_pos h)]
    rfl
  have hA_card_ge : (squarefreeCountIcc x : ℝ) + ∑ q ∈ W_primes, (squarefreeCountIcc (x / q ^ 2) : ℝ) ≤
      (admissibleMaxCard x : ℝ) := by
    have h1 : SF_fin.card + Extra.card ≤ A_fin.card := by
      rw [← Finset.card_union_of_disjoint hDisj]
      exact Finset.card_le_card (Finset.union_subset hSF_sub hExtra_sub)
    have h2 : A_fin.card ≤ admissibleMaxCard x := by
      rw [← hcount_eq]; exact countIn_le_admissibleMaxCard hA_adm x
    have h3 : SF_fin.card + ∑ q ∈ W_primes, squarefreeCountIcc (x / q ^ 2) ≤ admissibleMaxCard x := by
      rw [← hExtra_card]; exact h1.trans h2
    exact_mod_cast h3
  -- Bound each `squarefreeCountIcc (x / q^2) >= (1/4) * x / q^2` via `squarefreeCountIcc_asymp`!
  have hEach_sf : ∀ q ∈ W_primes, (1 / 4 : ℝ) * ((x : ℝ) / (q : ℝ) ^ 2) ≤
      (squarefreeCountIcc (x / q ^ 2) : ℝ) := by
    intro q hq
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_le_fl : q ≤ ⌊Real.exp 14 * P⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hq_le : (q : ℝ) ≤ Real.exp 14 * P := (Nat.cast_le.mpr hq_le_fl).trans (Nat.floor_le (by positivity))
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.pos
    have hq2_le : (q : ℝ) ^ 2 ≤ Real.exp 28 * ((x : ℝ) / (k : ℝ)) := by
      calc
        (q : ℝ) ^ 2 ≤ (Real.exp 14 * P) ^ 2 := pow_le_pow_left₀ hq_pos.le hq_le 2
        _ = Real.exp 28 * P ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        _ = Real.exp 28 * ((x : ℝ) / (k : ℝ)) := by rw [hP_sq]
    have hratio_ge : (10000 : ℝ) ≤ (x : ℝ) / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hq_pos)]
      calc
        10000 * (q : ℝ) ^ 2 ≤ 10000 * (Real.exp 28 * ((x : ℝ) / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hq2_le (by norm_num)
        _ = (10000 * Real.exp 28 / (k : ℝ)) * (x : ℝ) := by ring
        _ ≤ 1 * (x : ℝ) := mul_le_mul_of_nonneg_right ((div_le_one hk_posR).mpr hk_big) hx_pos.le
        _ = (x : ℝ) := one_mul _
    let t := x / q ^ 2
    have ht_ge_half : (1 / 2 : ℝ) * ((x : ℝ) / (q : ℝ) ^ 2) ≤ (t : ℝ) := by
      have hfl : (t : ℝ) = (⌊(x : ℝ) / (q : ℝ) ^ 2⌋₊ : ℝ) := by
        congr 1; exact_mod_cast (Nat.floor_div_eq_div x (q ^ 2)).symm
      rw [hfl]
      have hlt := Nat.lt_floor_add_one ((x : ℝ) / (q : ℝ) ^ 2)
      linarith
    have ht_ge1600 : (1600 : ℝ) ≤ (t : ℝ) := by linarith
    have ht1 : 1 ≤ t := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
      exact_mod_cast h1
    have hasymp := (abs_le.mp (squarefreeCountIcc_asymp t ht1)).1
    have hpi_le : Real.pi ^ 2 ≤ 10 := by
      have h1 : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith only [h1, Real.pi_pos]
    have h6pi : (3 / 5 : ℝ) ≤ 6 / Real.pi ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
    have hsqrt_le : 4 * Real.sqrt (t : ℝ) ≤ (1 / 10 : ℝ) * (t : ℝ) := by
      have h40 : (40 : ℝ) ≤ Real.sqrt (t : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
        apply Real.sqrt_le_sqrt
        linarith
      have hmul := mul_le_mul_of_nonneg_right h40 (Real.sqrt_nonneg (t : ℝ))
      rw [Real.mul_self_sqrt (Nat.cast_nonneg t)] at hmul
      linarith
    have hsf_ge : (1 / 2 : ℝ) * (t : ℝ) ≤ (squarefreeCountIcc t : ℝ) := by
      have h1 : (3 / 5 : ℝ) * (t : ℝ) ≤ (6 / Real.pi ^ 2) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right h6pi (Nat.cast_nonneg t)
      linarith
    linarith
  -- Apply `sum_prime_inv_sq_window_ge` to `W_primes`!
  have hP_ge2 : (2 : ℝ) ≤ P := by
    have hx8 : (2 : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) / 8) := by
      have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (x : ℝ) := by
        have h2 : (2 : ℝ) ^ (8 : ℕ) ≤ Real.exp (Real.exp 100) := by
          have h3 : (256 : ℝ) ≤ Real.exp 100 := by
            have h4 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp 100 := by
              rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
              exact pow_le_pow_left₀ (by norm_num) he1_ge2 100
            have h5 : (256 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
            linarith
          have h4 := Real.add_one_le_exp (Real.exp 100)
          linarith
        exact h2.trans hx_exp
      have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr
      have h23 : (2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num
      norm_num at hr; linarith
    exact hx8.trans hP_ge_x38
  have hwin := sum_prime_inv_sq_window_ge hP_ge2
  have hsum_ge : (x : ℝ) / (4 * Real.exp 14 * P * Real.log (Real.exp 14 * P)) ≤
      ∑ q ∈ W_primes, (squarefreeCountIcc (x / q ^ 2) : ℝ) := by
    calc
      (x : ℝ) / (4 * Real.exp 14 * P * Real.log (Real.exp 14 * P))
          = ((x : ℝ) / 4) * (1 / (Real.exp 14 * P * Real.log (Real.exp 14 * P))) := by ring
      _ ≤ ((x : ℝ) / 4) * ∑ q ∈ W_primes, (1 : ℝ) / (q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hwin (by positivity)
      _ = ∑ q ∈ W_primes, (1 / 4 : ℝ) * ((x : ℝ) / (q : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q ∈ W_primes, (squarefreeCountIcc (x / q ^ 2) : ℝ) := Finset.sum_le_sum hEach_sf
  -- Simplify `(x / (4 * e^14 * P * log(e^14 * P))) >= (1 / 10^15) * sqrt x / sqrt (L * log L)`!
  have hfinal_ratio : (1 / 10 ^ 15 : ℝ) * Real.sqrt (x : ℝ) / Real.sqrt (L * Real.log L) ≤
      (x : ℝ) / (4 * Real.exp 14 * P * Real.log (Real.exp 14 * P)) :=
    propA_prime_ratio_bound x k L P hx_pos hk_pos hL_pos hL_ge hlogL_pos rfl rfl hP_ge2 hk_ge
  linarith only [hA_card_ge, hsum_ge, hfinal_ratio]

/-- **Proposition A' (Walfisz transfer)**:
    Assuming a squarefree counting error `|SF(x) - (6/pi^2) x| = o(sqrt x / sqrt (log x * log log x))`
    (e.g., Walfisz's theorem), `admissibleMaxCard x - (6/pi^2) x >= c * sqrt x / sqrt (log x * log log x)`
    for all sufficiently large `x`. -/
theorem erdos1102_proposition_A_prime_of_sf_error
    (hSF : ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℕ, ∀ x : ℕ, X₁ ≤ x →
      |(squarefreeCountIcc x : ℝ) - (6 / Real.pi ^ 2) * (x : ℝ)| ≤
        ε * Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ)))) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      (6 / Real.pi ^ 2) * (x : ℝ) +
        c * Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) ≤
      (admissibleMaxCard x : ℝ) := by
  obtain ⟨c₀, hc₀_pos, X₀, hEx⟩ := erdos1102_proposition_A_prime_excess_over_squarefree
  obtain ⟨X₁, hErr⟩ := hSF (c₀ / 2) (by linarith)
  refine ⟨c₀ / 2, by linarith, max X₀ X₁, fun x hx => ?_⟩
  have h1 := hEx x (le_trans (le_max_left X₀ X₁) hx)
  have h2 := (abs_le.mp (hErr x (le_trans (le_max_right X₀ X₁) hx))).1
  have hrew : (c₀ / 2) * Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) +
      (c₀ / 2) * Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) =
      c₀ * Real.sqrt (x : ℝ) / Real.sqrt (Real.log (x : ℝ) * Real.log (Real.log (x : ℝ))) := by ring
  linarith only [h1, h2, hrew]

end
end Erdos1102SquarefreeTranslates
end GoldbachCircleToolkit

