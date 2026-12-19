/-
Copyright (c) 2026 ftxj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A bounded second moment of the totient ratio on shifts by powers of two

For each `n ≥ 4`, take both signs in `n ± 2 ^ j` for `1 ≤ j ≤ ⌊log₂(n) / 2⌋`.
The theorem `totient_second_moment` bounds the average of `(m / φ(m))²` on
these integers by an absolute constant, uniformly in the center `n`.

The counting lemmas apply to any number of shifts. For an odd modulus,
`hit_count` bounds divisibility hits of a given sign by the order of two.
For odd order and modulus greater than one, `combined_count` gives the same
bound for the two signs together.

We expand the squared ratio over subsets of odd prime factors. Chebyshev's
bound for theta controls products over the primes that occur at small orders.
Summing over dyadic ranges of orders only needs a finite geometric sum.
-/

noncomputable section
open Finset
namespace GoldbachCircleToolkit.DyadicTotientMoment

/-- Signed integer shifts, indexed from zero. The sign `true` means addition. -/
def shift (n : ℕ) (i : ℕ × Bool) : ℤ :=
  if i.2 then (n : ℤ) + 2 ^ (i.1 + 1) else (n : ℤ) - 2 ^ (i.1 + 1)

/-- Order of 2 modulo d, with the usual value 1 for d = 1. -/
def period (d : ℕ) : ℕ := orderOf (2 : ZMod d)

private theorem two_finite_order {d : ℕ} (h : Odd d) : IsOfFinOrder (2 : ZMod d) := by
  let _ : NeZero d := ⟨h.pos.ne'⟩
  have h2 := Nat.coprime_two_left.mpr h
  have ht := pow_orderOf_eq_one (ZMod.unitOfCoprime 2 h2)
  apply_fun (fun u : (ZMod d)ˣ => (u : ZMod d)) at ht
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, orderOf_pos (ZMod.unitOfCoprime 2 h2), ?_⟩
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, Units.val_one] using ht

theorem period_pos {d : ℕ} (h : Odd d) : 0 < period d := (two_finite_order h).orderOf_pos

theorem period_one : period 1 = 1 :=
  orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)

/-- Indices of shifts divisible by `d` among the first `len` exponents. -/
def hits (n len d : ℕ) (b : Bool) :=
  (range len).filter fun j => (d : ℤ) ∣ shift n (j, b)

/-- Hits of the same sign lie in one residue class modulo the order. -/
theorem same_class {n d j k : ℕ} {b : Bool} (h : Odd d)
    (hj : (d : ℤ) ∣ shift n (j, b)) (hk : (d : ℤ) ∣ shift n (k, b)) :
    j ≡ k [MOD period d] := by
  have eq := ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk).symm
  apply Nat.ModEq.add_right_cancel' 1
  apply (two_finite_order h).pow_eq_pow_iff_modEq.mp
  cases b <;> simpa [shift] using eq

/-- Finite count for one sign, including d = 1. -/
theorem hit_count (n len d : ℕ) (b : Bool) (h : Odd d) :
    (hits n len d b).card ≤ (len - 1) / period d + 1 := by
  rw [← card_range ((len - 1) / period d + 1)]
  apply card_le_card_of_injOn (fun j => j / period d)
  · intro j hj
    have hlt := mem_range.mp (mem_filter.mp hj).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro j hj k hk heq
    have hm : j % period d = k % period d :=
      same_class h (mem_filter.mp hj).2 (mem_filter.mp hk).2
    change j / period d = k / period d at heq
    rw [← Nat.mod_add_div j (period d), hm, heq, Nat.mod_add_div]

/-- If the order is odd, raising an equality of opposite signed powers to that
order would make 1 = -1. The d = 1 exception is necessary here. -/
theorem opposite_hits_false {n d j k : ℕ} (h : Odd d) (hd : 1 < d) (hr : Odd (period d))
    (hj : (d : ℤ) ∣ shift n (j, false)) (hk : (d : ℤ) ∣ shift n (k, true)) : False := by
  have hj' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hj
  have hk' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk
  simp only [shift, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at hj' hk'
  have ee := (sub_eq_zero.mp hj').symm.trans (eq_neg_iff_add_eq_zero.mpr hk')
  have et := congrArg (fun x : ZMod d => x ^ period d) ee
  have e (t : ℕ) : ((2 : ZMod d) ^ t) ^ period d = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, period, pow_orderOf_eq_one, one_pow]
  change ((2 : ZMod d) ^ (j + 1)) ^ period d = (-(2 : ZMod d) ^ (k + 1)) ^ period d at et
  rw [hr.neg_pow, e, e] at et
  have he : (2 : ZMod d) = 0 := by
    rw [← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp et
  have hdiv : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using he)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdiv
  obtain ⟨a, ha⟩ := h
  omega

/-- With odd order and modulus greater than one, a single residue class
suffices for both signs together. -/
theorem combined_count (n len d : ℕ) (h : Odd d) (hd : 1 < d) (hr : Odd (period d)) :
    (hits n len d false).card + (hits n len d true).card ≤ (len - 1) / period d + 1 := by
  by_cases h₀ : (hits n len d false).Nonempty
  · obtain ⟨j, hj⟩ := h₀
    have h₁ : hits n len d true = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact opposite_hits_false h hd hr (mem_filter.mp hj).2 (mem_filter.mp hk).2
    rw [h₁, card_empty, add_zero]
    exact hit_count n len d false h
  · rw [not_nonempty_iff_eq_empty.mp h₀, card_empty, zero_add]
    exact hit_count n len d true h

private theorem real_count (n len d : ℕ) (b : Bool) (h : Odd d) :
    ((hits n len d b).card : ℝ) ≤ (len : ℝ) / period d + 1 := by
  have h₁ := hit_count n len d b h
  have h₂ : ((hits n len d b).card : ℝ) ≤ (((len - 1) / period d : ℕ) : ℝ) + 1 := by
    exact_mod_cast h₁
  apply h₂.trans
  refine add_le_add ?_ (le_refl _)
  apply (le_div_iff₀ (by exact_mod_cast period_pos h : (0 : ℝ) < period d)).mpr
  exact_mod_cast (Nat.div_mul_le_self (len - 1) (period d)).trans (Nat.sub_le _ _)

/-! ## Euler's product and expansion over subsets of primes -/

/-- On primes, `1 + g p` is the square of the local totient ratio.
The maximum makes the extension to all natural numbers nonnegative. -/
private def g (p : ℕ) : ℝ := max (((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 2 - 1) 0

private def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, g p

private def score (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 + g p)

private def oddPrimes (m : ℕ) := m.primeFactors.erase 2

private def index (s : Finset ℕ) := ∏ p ∈ s, p

private theorem g_nonneg (p : ℕ) : 0 ≤ g p := le_max_right _ _

private theorem weight_nonneg (s : Finset ℕ) : 0 ≤ weight s :=
  prod_nonneg fun p _ => g_nonneg p

private theorem score_eq (s : Finset ℕ) : score s = ∑ t ∈ s.powerset, weight t :=
  prod_one_add s

private theorem score_mono {s t : Finset ℕ} (h : s ⊆ t) : score s ≤ score t := by
  rw [score_eq, score_eq]
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun x _ _ => weight_nonneg x

private theorem index_odd {m : ℕ} {s : Finset ℕ} (hs : s ⊆ oddPrimes m) : Odd (index s) := by
  induction s using Finset.induction_on with
  | empty => simp [index]
  | @insert p s hp ih =>
    obtain ⟨hne, hp'⟩ := mem_erase.mp (hs (mem_insert_self _ _))
    have ho := (Nat.prime_of_mem_primeFactors hp').odd_of_ne_two hne
    rw [index, prod_insert hp]
    exact ho.mul (ih ((subset_insert _ _).trans hs))

private theorem g_formula {p : ℕ} (h : p.Prime) :
    1 + g p = ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) ^ 2 := by
  have hm : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h.one_lt
  have ht : (1 : ℝ) ≤ (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hm, one_mul]
    exact_mod_cast Nat.sub_le p 1
  rw [g, max_eq_left (sub_nonneg.mpr (one_le_pow₀ ht))]
  ring

private theorem totient_eq {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) / m.totient) ^ 2 = score m.primeFactors := by
  have pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have den : (0 : ℝ) < ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    refine prod_pos ?_
    intro p hp
    exact_mod_cast Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  unfold score
  calc
    _ = ((∏ p ∈ m.primeFactors, (p : ℝ)) / ∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℝ)) ^ 2 := by
      congr 1
      rw [div_eq_div_iff pos.ne' den.ne', mul_comm _ (m.totient : ℝ)]
      have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors m).symm
      simpa only [Nat.cast_mul, Nat.cast_prod] using h
    _ = _ := by
      rw [← prod_div_distrib, ← prod_pow]
      exact prod_congr rfl fun p hp => (g_formula (Nat.prime_of_mem_primeFactors hp)).symm

private theorem totient_bound {m : ℕ} (hm : 0 < m) :
    ((m : ℝ) / m.totient) ^ 2 ≤ 4 * score (oddPrimes m) := by
  rw [totient_eq hm]
  have h := score_mono (s := m.primeFactors) (t := insert 2 (oddPrimes m))
    (by intro p hp; by_cases e : p = 2 <;> simp [oddPrimes, e, hp])
  have h2 : 1 + g 2 = 4 := by rw [g_formula Nat.prime_two]; norm_num
  unfold score at *
  rw [prod_insert (by simp [oddPrimes]), h2] at h
  exact h

/-! ## Centers and the range of shifts -/

/-- Number of exponents for each sign. The lower bound avoids empty windows. -/
def shiftCount (n : ℕ) := max 1 (Nat.log 2 n / 2)

theorem shiftCount_pos (n : ℕ) : 0 < shiftCount n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

/-- Pairs consisting of a zero-based exponent index and a sign. -/
def window (n : ℕ) := range (shiftCount n) ×ˢ ({false, true} : Finset Bool)

theorem card_window (n : ℕ) : (window n).card = 2 * shiftCount n := by
  simp [window, Nat.mul_comm]

/-- The shifted natural number. For indices in the window and centers at least
four, `target_bounds` shows that converting to a natural number loses nothing. -/
def target (n : ℕ) (i : ℕ × Bool) : ℕ := (shift n i).toNat

private def windowProduct (n : ℕ) : ℕ := ∏ i ∈ window n, target n i

/-- The ratio of a natural number to its Euler totient, valued in the reals. -/
def ratio (m : ℕ) : ℝ := (m : ℝ) / m.totient

/-- Every shifted value is between `n / 2` and `2n`, with no truncation. -/
theorem target_bounds {n : ℕ} (hn : 4 ≤ n) {i : ℕ × Bool} (hi : i ∈ window n) :
    0 < target n i ∧ target n i ≤ 2 * n ∧ (target n i : ℤ) = shift n i ∧ n ≤ 2 * target n i := by
  have hlog : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hidx : i.1 < shiftCount n := mem_range.mp (mem_product.mp hi).1
  unfold shiftCount at hidx
  have hpow : 2 ^ (i.1 + 2) ≤ n := Nat.pow_le_of_le_log (by omega) (by omega)
  rw [pow_succ] at hpow
  have he : (2 : ℤ) ^ (i.1 + 1) * 2 ≤ n := by exact_mod_cast hpow
  have hpos : 0 < (2 : ℤ) ^ (i.1 + 1) := by positivity
  unfold target shift
  split <;> omega

private theorem windowProduct_pos {n : ℕ} (hn : 4 ≤ n) : 0 < windowProduct n :=
  prod_pos (fun _ hi => (target_bounds hn hi).1)

private theorem windowProduct_bound {n k : ℕ} (hn : 4 ≤ n) (hk : shiftCount n ≤ 2 ^ k) :
    windowProduct n ≤ 2 ^ (10 * 4 ^ k) := by
  have hn' : n ≤ 2 ^ (2 * shiftCount n + 2) := by
    have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    refine hl.le.trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold shiftCount
    omega
  have hs : 2 * n ≤ 2 ^ (2 * shiftCount n + 3) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_right 2 hn'
  calc
    _ ≤ ∏ _i ∈ window n, 2 ^ (2 * shiftCount n + 3) := by
      exact prod_le_prod (fun i hi => (target_bounds hn hi).2.1.trans hs)
    _ = 2 ^ ((2 * shiftCount n + 3) * (2 * shiftCount n)) := by rw [prod_const, card_window, ← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have hL := shiftCount_pos n
      have hx : 4 ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
      rw [hx]
      nlinarith

private theorem point_score {n : ℕ} (hn : 4 ≤ n) {i : ℕ × Bool} (hi : i ∈ window n) :
    ratio (target n i) ^ 2 ≤ 4 *
      ∑ t ∈ (oddPrimes (windowProduct n)).powerset, if (index t : ℤ) ∣ shift n i then weight t else 0 := by
  have ha := target_bounds hn hi
  have hsub : oddPrimes (target n i) ⊆ oddPrimes (windowProduct n) := by
    apply erase_subset_erase
    exact Nat.primeFactors_mono (dvd_prod_of_mem (target n) hi) (windowProduct_pos hn).ne'
  apply (totient_bound ha.1).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  rw [score_eq, ← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => weight_nonneg t)
  intro t ht
  have ht' := mem_powerset.mp ht
  refine mem_filter.mpr ⟨mem_powerset.mpr (ht'.trans hsub), ?_⟩
  rw [← ha.2.2.1, Int.natCast_dvd_natCast]
  exact (prod_dvd_prod_of_subset _ _ (fun p => p)
    (ht'.trans (erase_subset _ _))).trans (Nat.prod_primeFactors_dvd _)

/-- The contribution from the main part of the hit count. The additive
rounding error contributes at most one copy of the Euler product. -/
private def cost (s : Finset ℕ) : ℝ := ∑ t ∈ s.powerset, weight t / period (index t)

private theorem one_sign {n : ℕ} (hn : 4 ≤ n) (b : Bool) :
    (∑ j ∈ range (shiftCount n), ratio (target n (j, b)) ^ 2) ≤
      4 * ((shiftCount n : ℝ) * cost (oddPrimes (windowProduct n)) +
        score (oddPrimes (windowProduct n))) := by
  apply le_trans (sum_le_sum (s := range (shiftCount n)) (f := fun j => ratio (target n (j, b)) ^ 2)
    (fun j hj => point_score hn (i := (j, b)) (mem_product.mpr ⟨hj, by simp⟩)))
  rw [← mul_sum, sum_comm, cost, score_eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have hh := real_count n (shiftCount n) (index t) b (index_odd (mem_powerset.mp ht))
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hh (weight_nonneg t)).trans
  apply le_of_eq
  ring

private theorem both_signs {n : ℕ} (hn : 4 ≤ n) :
    (∑ i ∈ window n, ratio (target n i) ^ 2) ≤
      8 * ((shiftCount n : ℝ) * cost (oddPrimes (windowProduct n)) +
        score (oddPrimes (windowProduct n))) := by
  rw [window, sum_product, sum_comm, sum_pair (by decide : false ≠ true)]
  linarith only [one_sign hn false, one_sign hn true]

/-! ## Product bounds from the Chebyshev theta estimate -/

private def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, (4 : ℝ) / p

private theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : mass s ≤ mass t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private theorem score_mass {m : ℕ} : score (oddPrimes m) ≤ Real.exp (mass (oddPrimes m)) := by
  rw [mass, Real.exp_sum]
  apply prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (g_nonneg p))
  intro p hp
  have h := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
  have h2 := h.two_le
  have hx : (2 : ℝ) ≤ p := by exact_mod_cast h2
  have hy : 0 < (p : ℝ) - 1 := by linarith
  rw [g_formula h, Nat.cast_sub (by omega), Nat.cast_one, ← Real.exp_log
    (show (0 : ℝ) < (p / ((p : ℝ) - 1)) ^ 2 by positivity)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow, Nat.cast_ofNat]
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < p / ((p : ℝ) - 1) by positivity)
  apply (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)).trans
  have hp' : (0 : ℝ) < p := by linarith
  rw [div_sub_one hy.ne', sub_sub_cancel, ← mul_div_assoc, div_le_div_iff₀ hy hp']
  linarith

private theorem mass_above (s : Finset ℕ) (k : ℕ) :
    mass (s.filter (fun p => 4 ^ k < p)) ≤
      ((s.filter (fun p => 4 ^ k < p)).card : ℝ) * 4 / (4 : ℝ) ^ k := by
  rw [mul_div_assoc, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact_mod_cast (mem_filter.mp hp).2.le

private def inc : ℝ := Real.log (3 / 2)

private theorem inc_pos : 0 < inc := Real.log_pos (by norm_num)

/-- Beyond a fixed index, the sum of `4 / p` over a layer of primes
`4 ^ k < p ≤ 4 ^ (k + 1)` is at most `log (3 / 2)`. -/
private theorem layer (k : ℕ) (hk : 16 ≤ k * inc) :
    mass (Nat.primesLE (4 ^ (k + 1))) ≤ mass (Nat.primesLE (4 ^ k)) + inc := by
  let s := Nat.primesLE (4 ^ (k + 1))
  let t := s.filter (fun p => 4 ^ k < p)
  have hcard : (t.card : ℝ) * k ≤ 4 ^ k * 4 := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 4))
    calc
      _ = ∑ _p ∈ t, Real.log ((4 : ℝ) ^ k) := by rw [sum_const, Real.log_pow, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ p ∈ t, Real.log (p : ℝ) := by
        refine sum_le_sum fun p hp => Real.log_le_log (by positivity) ?_
        exact_mod_cast (mem_filter.mp hp).2.le
      _ ≤ ∑ p ∈ s, Real.log (p : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        intro p hp _
        apply Real.log_nonneg
        exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
      _ ≤ _ := by
        unfold s
        rw [← Chebyshev.theta_eq_sum_primesLE_log]
        apply (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm]
  have hi : mass t ≤ inc := by
    apply (mass_above s k).trans
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)).mpr
    have hb := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) t.card)
    have hc := mul_le_mul_of_nonneg_right hcard inc_pos.le
    change (t.card : ℝ) * 4 ≤ inc * 4 ^ k
    linarith only [hb, hc]
  have hlo : mass (s.filter fun p => ¬ 4 ^ k < p) ≤ mass (Nat.primesLE (4 ^ k)) := by
    apply mass_mono
    intro p hp
    have ha := (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)
    have hb := le_of_not_gt (mem_filter.mp hp).2
    simp [Nat.mem_primesLE, ha, hb]
  have he : mass t + mass (s.filter fun p => ¬ 4 ^ k < p) = mass s :=
    sum_filter_add_sum_filter_not _ _ _
  change mass s ≤ _
  linarith only [he, hi, hlo]

private theorem small_mass : ∃ A : ℝ, ∀ k : ℕ, mass (Nat.primesLE (4 ^ k)) ≤ A + k * inc := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (16 / inc)
  have hh := (div_lt_iff₀ inc_pos).mp hk₀
  refine ⟨mass (Nat.primesLE (4 ^ k₀)), ?_⟩
  intro k
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply mass_mono
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) (Nat.zero_le _)), hp.2⟩
  | succ k ih =>
    by_cases hk : k₀ ≤ k
    · have h' := hh.le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) inc_pos.le)
      rw [Nat.cast_succ]
      linarith only [layer k h', ih]
    · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) inc_pos.le))
      apply mass_mono
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) (by omega)), hp.2⟩

private theorem card_limit {m k : ℕ} (hm : 0 < m) (hk : m ≤ 2 ^ (10 * 4 ^ k)) :
    (oddPrimes m).card ≤ 10 * 4 ^ k := by
  apply le_trans (card_le_card (erase_subset 2 m.primeFactors))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ m.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ m.primeFactors, p :=
      prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)).trans hk

/-- This growth rate saves a geometric factor when divided by the order. -/
private def Growth (C : ℝ) : Prop :=
  ∀ k m : ℕ, 0 < m → m ≤ 2 ^ (10 * 4 ^ k) → score (oddPrimes m) ≤ C * (3 / 2) ^ k

private theorem growth : ∃ C : ℝ, 0 < C ∧ Growth C := by
  obtain ⟨A, hA⟩ := small_mass
  refine ⟨Real.exp (A + 40), Real.exp_pos _, ?_⟩
  intro k m hm hk
  let s := oddPrimes m
  have hi : mass (s.filter fun p => 4 ^ k < p) ≤ 40 := by
    have hcard := (card_le_card (filter_subset (fun p => 4 ^ k < p) s)).trans (card_limit hm hk)
    have h : ((s.filter (fun p => 4 ^ k < p)).card : ℝ) ≤ 10 * 4 ^ k := by exact_mod_cast hcard
    apply (mass_above s k).trans
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ k)]
    linarith only [h]
  have hlo : mass (s.filter fun p => ¬ 4 ^ k < p) ≤ A + k * inc := by
    apply le_trans _ (hA k)
    apply mass_mono
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨le_of_not_gt (mem_filter.mp hp).2,
      Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hp).1).2⟩
  have he : mass (s.filter fun p => 4 ^ k < p) + mass (s.filter fun p => ¬ 4 ^ k < p) = mass s :=
    sum_filter_add_sum_filter_not _ _ _
  have hsum : mass s ≤ A + 40 + k * inc := by linarith only [hi, hlo, he]
  apply score_mass.trans
  apply (Real.exp_le_exp.mpr hsum).trans
  rw [Real.exp_add, Real.exp_nat_mul, inc, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]

/-! ## Summing by order of two -/

/-- A common multiple of every odd d for which the order is ≤ 2 ^ k. -/
private def orderProduct (k : ℕ) := ∏ j ∈ range (2 ^ k), (2 ^ (j + 1) - 1 : ℕ)

private theorem orderProduct_pos (k : ℕ) : 0 < orderProduct k := by
  apply prod_pos
  intro j _
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (Nat.succ_ne_zero j))

private theorem orderProduct_bound (k : ℕ) : orderProduct k ≤ 2 ^ (10 * 4 ^ k) := by
  calc
    _ ≤ ∏ _j ∈ range (2 ^ k), (2 ^ (2 ^ k) : ℕ) := by
      apply prod_le_prod
      intro j hj
      exact (Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (mem_range.mp hj))
    _ = 2 ^ (4 ^ k) := by
      rw [prod_const, card_range, ← pow_mul, ← mul_pow]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem dvd_orderProduct {d k : ℕ} (hd : Odd d) (hk : period d ≤ 2 ^ k) : d ∣ orderProduct k := by
  have hp := period_pos hd
  have h : d ∣ 2 ^ (period d) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ (by decide)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one (2 : ZMod d))
  have hi : period d - 1 ∈ range (2 ^ k) := mem_range.mpr (by omega)
  have he := dvd_prod_of_mem (fun j => (2 ^ (j + 1) - 1 : ℕ)) hi
  rw [Nat.sub_add_cancel hp] at he
  exact h.trans he

private def early (m k : ℕ) := (oddPrimes m).powerset.filter fun t => period (index t) < 2 ^ k

private theorem early_bound {C : ℝ} (hC : Growth C) (m k : ℕ) :
    (∑ t ∈ early m k, weight t) ≤ C * (3 / 2) ^ k := by
  apply le_trans _ (hC k (orderProduct k) (orderProduct_pos k) (orderProduct_bound k))
  rw [score_eq]
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => weight_nonneg t)
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht₁
  have hd := dvd_orderProduct (index_odd hsub) ht₂.le
  apply mem_powerset.mpr
  intro p hp
  obtain ⟨hne, hp'⟩ := mem_erase.mp (hsub hp)
  apply mem_erase.mpr
  exact ⟨hne, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp',
    (dvd_prod_of_mem (fun p => p) hp).trans hd, (orderProduct_pos k).ne'⟩⟩

private def subtotal (m k : ℕ) := ∑ t ∈ early m k, weight t / period (index t)

/-- The contribution of the next layer of orders is at most
`C * (3 / 2) * (3 / 4) ^ k`. -/
private theorem geometric_step {C : ℝ} (hC : Growth C) (m k : ℕ) :
    subtotal m (k + 1) ≤ subtotal m k + C * (3 / 2) * (3 / 4) ^ k := by
  let s := early m (k + 1)
  have same : s.filter (fun t => period (index t) < 2 ^ k) = early m k := by
    ext t
    simp only [s, early, mem_filter]
    have hlt := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)
    constructor
    · rintro ⟨⟨h,_⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h'.trans_le hlt⟩, h'⟩
  have hi : (∑ t ∈ s with ¬ period (index t) < 2 ^ k, weight t / period (index t)) ≤
      C * (3 / 2) * (3 / 4) ^ k := by
    calc
      _ ≤ ∑ t ∈ s with ¬ period (index t) < 2 ^ k, weight t / (2 : ℝ) ^ k := by
        apply sum_le_sum
        intro t ht
        apply div_le_div_of_nonneg_left (weight_nonneg t) (by positivity)
        exact_mod_cast (le_of_not_gt (mem_filter.mp ht).2)
      _ ≤ (∑ t ∈ s, weight t) / (2 : ℝ) ^ k := by
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun t _ _ => weight_nonneg t) (by positivity)
      _ ≤ (C * (3 / 2) ^ (k + 1)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (early_bound hC m (k + 1)) (by positivity)
      _ = _ := by
        rw [pow_succ, mul_comm ((3 / 2 : ℝ) ^ k), ← mul_assoc, mul_div_assoc,
          ← div_pow, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]
  have he := sum_filter_add_sum_filter_not s (fun t => period (index t) < 2 ^ k)
    (fun t => weight t / (period (index t) : ℝ))
  rw [same] at he
  unfold subtotal
  rw [← he]
  exact add_le_add (le_refl _) hi

private theorem geometric {C : ℝ} (hC : Growth C) (m k : ℕ) :
    subtotal m k ≤ 6 * C * (1 - (3 / 4) ^ k) := by
  induction k with
  | zero =>
    have he : early m 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht₁, ht₂⟩ := mem_filter.mp ht
      have := period_pos (index_odd (mem_powerset.mp ht₁))
      simp only [pow_zero] at ht₂
      omega
    simp [subtotal, he]
  | succ k ih =>
    rw [pow_succ]
    linarith only [geometric_step hC m k, ih]

private theorem cost_bound {C : ℝ} (hc : 0 < C) (hC : Growth C) (m : ℕ) :
    cost (oddPrimes m) ≤ 6 * C := by
  let k := (oddPrimes m).powerset.sup (fun t => period (index t))
  have he : early m k = (oddPrimes m).powerset := by
    apply filter_true_of_mem
    intro t ht
    have hu : period (index t) ≤ k := Finset.le_sup (f := fun t => period (index t)) ht
    exact lt_of_le_of_lt hu (Nat.lt_two_pow_self)
  have hb := geometric hC m k
  unfold subtotal at hb
  rw [he] at hb
  exact hb.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

/-! ## Uniform estimate for the signed window -/

private theorem window_score {C : ℝ} (hc : 0 < C) (hC : Growth C) {n : ℕ} (hn : 4 ≤ n) :
    score (oddPrimes (windowProduct n)) ≤ 2 * C * shiftCount n := by
  let k := Nat.log 2 (shiftCount n) + 1
  have hlow : shiftCount n ≤ 2 ^ k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (shiftCount n)).le
  have hhigh : 2 ^ k ≤ 2 * shiftCount n := by
    rw [show k = Nat.log 2 (shiftCount n) + 1 by rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (shiftCount_pos n).ne')
  apply (hC k (windowProduct n) (windowProduct_pos hn) (windowProduct_bound hn hlow)).trans
  have hpow : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) * shiftCount n := by
    apply (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (3 : ℝ) / 2 ≤ 2) k).trans
    exact_mod_cast hhigh
  linarith only [mul_le_mul_of_nonneg_left hpow hc.le]

/-- The second moment of the totient ratio on the signed window has a uniform
upper bound. In particular, the center need not be even. -/
theorem totient_second_moment : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 4 ≤ n →
    (∑ i ∈ window n, ratio (target n i) ^ 2) ≤ A * ((window n).card : ℝ) := by
  obtain ⟨C, hc, hC⟩ := growth
  refine ⟨32 * C, by positivity, ?_⟩
  intro n hn
  apply (both_signs hn).trans
  rw [card_window, Nat.cast_mul, Nat.cast_ofNat]
  have hcost := mul_le_mul_of_nonneg_left (cost_bound hc hC (windowProduct n))
    (Nat.cast_nonneg (α := ℝ) (shiftCount n))
  linarith only [hcost, window_score hc hC hn]

end GoldbachCircleToolkit.DyadicTotientMoment
end
