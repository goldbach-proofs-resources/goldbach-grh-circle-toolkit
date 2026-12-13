/-
Copyright (c) 2026 darkzark1. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Finite sieve for a power range of primes

At each prime p discard up to four residue classes, leaving at least one
allowed class. The theorem `estimate` bounds the relative error of the
survivor count on any progression whose step is coprime to the sieving
primes. The corollary `exists_free` gives a survivor below N when the
cutoff B satisfies 24 ≤ B and B ^ 25 < 2 * N.

The induction uses the Chinese remainder theorem to count each discarded
class on a progression of larger step. The logarithmic weight `level`
pays for this change in step. Its explicit upper bound uses a factorial
estimate for large cutoffs and kernel-checked integer bounds for the
finite initial range. No primality conclusion for a survivor is assumed
or implied.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.PowerRangeSieve

open Finset Real

noncomputable section

/-- Logarithmic weight used in the relative error bound. -/
def level (n : ℕ) : ℝ := 1 + ∑ p ∈ Nat.primesLE n, log p / ((p : ℝ) - 1)

private theorem level_floor (n : ℕ) : 1 ≤ level n := by
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro p hp
  have h : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact div_nonneg (log_natCast_nonneg _) (by linarith)

private theorem level_pos (n : ℕ) : 0 < level n := by linarith [level_floor n]

private theorem log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * log n - n ≤ log (n.factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    have hl := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [log_div (by positivity) h.ne'] at hl
    have ha := mul_le_mul_of_nonneg_right hl h.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at ha
    have hf := Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    linarith

private theorem log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 0 < (n : ℝ) := by exact_mod_cast hn
    have h1 : 0 < (n : ℝ) + 1 := by positivity
    have hl := log_le_sub_one_of_pos (show 0 < (n : ℝ) / (n + 1) by positivity)
    rw [log_div h.ne' h1.ne'] at hl
    have ha := mul_le_mul_of_nonneg_right hl h1.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ h1.ne'] at ha
    have hf := Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) (by positivity)]
    linarith

private theorem sum_log_fac (n : ℕ) : ∑ p ∈ Nat.primesLE n,
    (n.factorial.factorization p : ℝ) * log p = log (n.factorial : ℝ) := by
  have he : Nat.primesLE n = n.factorial.primeFactors := by
    ext p
    rw [Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun ⟨h, hp⟩ => ⟨hp, hp.dvd_factorial.mpr h, Nat.factorial_ne_zero _⟩,
      fun ⟨hp, h, _⟩ => ⟨hp.dvd_factorial.mp h, hp⟩⟩
  rw [he]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n), Nat.cast_prod]
  rw [Real.log_prod (fun p hp => by
    have hp' := Nat.pos_of_mem_primeFactors hp
    positivity)]
  simp only [Nat.cast_pow, Real.log_pow]

/-- Lower bound on the weight, from the prime factorization of a factorial. -/
theorem level_lower (n : ℕ) (hn : 1 ≤ n) : log n ≤ level n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ h0
  unfold level
  rw [mul_add, mul_one, Finset.mul_sum]
  have h := log_factorial_lower n hn
  rw [← sum_log_fac] at h
  apply sub_le_iff_le_add'.mp
  refine h.trans (sum_le_sum ?_)
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  have h1 := (Nat.le_div_iff_mul_le (by have := hpr.two_le; omega : 0 < p - 1)).mp
    (Nat.factorization_factorial_le_div_pred hpr n)
  have h2 : (n.factorial.factorization p : ℝ) * ((p : ℝ) - 1) ≤ n := by
    have hh : (n.factorial.factorization p : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    rwa [Nat.cast_sub hpr.pos, Nat.cast_one] at hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
  have h3 := (le_div_iff₀ (sub_pos.mpr hp1)).mpr h2
  rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm (log p)]
  exact mul_le_mul_of_nonneg_right h3 (log_natCast_nonneg _)

private theorem log_mass (n : ℕ) :
    (n : ℝ) * (∑ p ∈ Nat.primesLE n, log p / p) ≤ log (n.factorial : ℝ) + (n : ℝ) * log 4 := by
  have htheta : (∑ p ∈ Nat.primesLE n, log p) ≤ (n : ℝ) * log 4 := by
    have hp := primorial_pos n
    have h := log_le_log (by exact_mod_cast hp : (0 : ℝ) < primorial n)
      (by exact_mod_cast primorial_le_four_pow n : (primorial n : ℝ) ≤ (4 : ℝ) ^ n)
    rw [primorial_eq_prod_primesLE, Nat.cast_prod,
      log_prod (fun p hp => by have hp' := (Nat.mem_primesLE.mp hp).2.pos; positivity), log_pow] at h
    exact h
  apply le_trans _ (add_le_add_right htheta _)
  rw [← sum_log_fac, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hv : n / p ≤ n.factorial.factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hpr] at h
    exact (Nat.le_add_left _ _).trans h
  have hlt : n ≤ (n.factorial.factorization p + 1) * p := by
    rw [add_mul, one_mul, mul_comm _ p]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hpr.pos
    have := Nat.mul_le_mul_left p hv
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hb : (n : ℝ) / p ≤ n.factorial.factorization p + 1 :=
    (div_le_iff₀ hp0).mpr (by exact_mod_cast hlt)
  rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc, mul_comm (log p)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hb (log_natCast_nonneg p)

-- Legendre's formula controls the error from small primes by log n per prime.
private theorem digit_error (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    (n : ℝ) * (log p / ((p : ℝ) - 1)) ≤
      (n.factorial.factorization p : ℝ) * log p + log p + log n := by
  have hd := List.sum_le_length_nsmul (p.digits n) (p - 1) fun _ hx =>
    Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hx)
  rw [Nat.length_digits _ _ hp.one_lt hn.ne', smul_eq_mul] at hd
  have hh : n ≤ (n.factorial.factorization p + 1 + Nat.log p n) * (p - 1) := by
    rw [show n.factorial.factorization p + 1 + Nat.log p n =
       (Nat.log p n + 1) + n.factorial.factorization p by omega, add_mul,
       mul_comm (n.factorial.factorization p), Nat.sub_one_mul_factorization_factorial hp]
    omega
  have hcast : (n : ℝ) ≤ ((n.factorial.factorization p : ℝ) + 1 + Nat.log p n) * ((p : ℝ) - 1) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.pos]
    exact_mod_cast hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hp1)).mpr hcast)
    (log_natCast_nonneg p)
  have hpp : (0 : ℝ) < p := by linarith
  have hl := log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ Nat.log p n)
    (by exact_mod_cast Nat.pow_log_le_self p hn.ne' : (p : ℝ) ^ Nat.log p n ≤ (n : ℝ))
  rw [log_pow] at hl
  rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc]
  linarith only [hq, hl]

private theorem tail_error (n p : ℕ) (hp : p.Prime) (h : 47 < p) :
    (n : ℝ) * (log p / ((p : ℝ) - 1)) ≤
      (n.factorial.factorization p : ℝ) * log p + log p + (n : ℝ) / 46 * (log p / p) := by
  have hv : n / p ≤ n.factorial.factorization p := by
    have he := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hp] at he
    exact (Nat.le_add_left _ _).trans he
  have hlt : n ≤ (n.factorial.factorization p + 1) * p := by
    rw [add_mul, one_mul, mul_comm _ p]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp.pos
    have := Nat.mul_le_mul_left p hv
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp47 : (47 : ℝ) < p := by exact_mod_cast h
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hb : (n : ℝ) / p ≤ n.factorial.factorization p + 1 :=
    (div_le_iff₀ hp0).mpr (by exact_mod_cast hlt)
  have he : (n : ℝ) / ((p : ℝ) - 1) ≤ (n : ℝ) / p + n / 46 / p := by
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ (p : ℝ) - 47 by linarith)]
  have hg := mul_le_mul_of_nonneg_right (he.trans (add_le_add_left hb _)) (log_natCast_nonneg p)
  rw [← mul_div_assoc, mul_comm (n : ℝ), mul_div_assoc,
    ← mul_div_assoc ((n : ℝ) / 46), mul_comm ((n : ℝ) / 46), mul_div_assoc]
  linarith only [hg]

private theorem large_upper (n : ℕ) (hn : 1024 ≤ n) : level n ≤ 5 / 4 * log n := by
  have h : (1024 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (69 / 10 : ℝ) ≤ log n := by
    have hx := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 10) (show (2 : ℝ) ^ 10 ≤ n by norm_num; exact hn)
    rw [log_pow] at hx
    norm_num at hx
    linarith [log_two_gt_d9]
  have h4 : log 4 ≤ 14 / 10 := by
    rw [show (4 : ℝ)=2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have htheta : (∑ p ∈ Nat.primesLE n, log p) ≤ (n : ℝ) * log 4 := by
    have hp := primorial_pos n
    have hh := log_le_log (by exact_mod_cast hp : (0 : ℝ) < primorial n)
      (by exact_mod_cast primorial_le_four_pow n : (primorial n : ℝ) ≤ (4 : ℝ) ^ n)
    rw [primorial_eq_prod_primesLE, Nat.cast_prod,
      log_prod (fun p hp => by have hp' := (Nat.mem_primesLE.mp hp).2.pos; positivity), log_pow] at hh
    exact hh
  have heq : (Nat.primesLE n).filter (fun p => p ≤ 47) = Nat.primesLE 47 := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hp⟩, h47⟩ => ⟨h47, hp⟩, fun ⟨h47, hp⟩ => ⟨⟨by omega, hp⟩, h47⟩⟩
  have hv (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      (n : ℝ) * (log p / ((p : ℝ) - 1)) ≤
        (n.factorial.factorization p : ℝ) * log p + log p + (n : ℝ) / 46 * (log p / p) +
          (if p ≤ 47 then log n else 0) := by
    have hp' := (Nat.mem_primesLE.mp hp).2
    split_ifs with hs
    · have hnn : 0 ≤ (n : ℝ) / 46 * (log p / p) := mul_nonneg (by positivity)
        (div_nonneg (log_natCast_nonneg _) (by positivity))
      linarith only [digit_error n p (by omega) hp', hnn]
    · rw [add_zero]
      exact tail_error n p hp' (by omega)
  have hh := sum_le_sum hv
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← sum_filter, heq, sum_const,
    show (Nat.primesLE 47).card = 15 by decide, nsmul_eq_mul, sum_log_fac] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have h1 : (0 : ℝ) < n := by linarith
  apply le_of_mul_le_mul_left _ h1
  unfold level
  have hc := mul_le_mul_of_nonneg_left h4 h1.le
  have ht := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)
  linarith only [log_factorial_upper n (by omega), log_mass n, hh, htheta, hc, ht, h, hl]

-- Integer enclosures in units of log 2 divided by 32768.
private def bits (n : ℕ) : ℕ := (n ^ 32).log2

private def increment (p : ℕ) : ℕ := ((bits p + 1) * 1024) / (p - 1) + 1

-- Beyond 31 a coprimality test may overcount primes, which is safe for an upper bound.
private def candidate (p : ℕ) : Bool :=
  if p ≤ 31 then decide p.Prime else decide (Nat.gcd p 200560490130 = 1)

private theorem candidate_of_prime {p : ℕ} (hp : p.Prime) : candidate p = true := by
  unfold candidate
  split_ifs with h
  · exact decide_eq_true hp
  rw [decide_eq_true_eq, show 200560490130 = primorial 31 by decide]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_primorial_iff.mp hd))

private def score : ℕ → ℕ
  | 0 => 47300
  | n + 1 => score n + if candidate (n + 1) then increment (n + 1) else 0

private def test (n : ℕ) : Bool :=
  decide (24 ≤ n → 4 * score n ≤ 5 * bits n * 1024) &&
  decide (candidate n = true → 4 * score (n - 1) * (n - 1) ≤ 5 * bits n * 1024 * n)

private def scan : ℕ → Bool
  | 0 => test 0
  | n + 1 => scan n && test (n + 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem checked : scan 1024 = true := by decide +kernel

private theorem valid {n : ℕ} (hn : n ≤ 1024) : test n = true := by
  have aux (m : ℕ) (hm : scan m = true) (h : n ≤ m) : test n = true := by
    induction m with
    | zero => rw [show n=0 by omega]; exact hm
    | succ m ih =>
      rw [scan, Bool.and_eq_true] at hm
      rcases h.eq_or_lt with rfl|hlt
      · exact hm.2
      exact ih hm.1 (by omega)
  exact aux _ checked hn

private theorem enclosure (p : ℕ) (hp : 0 < p) :
    (bits p : ℝ) * log 2 ≤ 32 * log p ∧ 32 * log p ≤ ((bits p : ℝ) + 1) * log 2 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (2 : ℝ) ^ bits p ≤ (p : ℝ) ^ 32 := by
    exact_mod_cast (Nat.log2_self_le (pow_ne_zero 32 hp.ne'))
  have h2 : (p : ℝ) ^ 32 < 2 ^ (bits p + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := p ^ 32))
  have h3 := log_le_log (by positivity) h1
  have h4 := log_le_log (by positivity) h2.le
  rw [log_pow, log_pow] at h3 h4
  norm_num at h3 h4
  exact ⟨h3, h4⟩

private theorem inc_le (p : ℕ) (hp : p.Prime) :
    32768 * (log p / ((p : ℝ) - 1)) ≤ (increment p : ℝ) * log 2 := by
  have h0 := hp.two_le
  have h : ((bits p : ℝ) + 1) * 1024 ≤ ((p : ℝ) - 1) * (increment p : ℝ) := by
    have he : ((bits p : ℝ) + 1) * 1024 ≤ ((p - 1 : ℕ) : ℝ) * (increment p : ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ ((bits p + 1) * 1024) (by omega : 0 < p - 1)).le
    rwa [Nat.cast_sub hp.pos, Nat.cast_one] at he
  have h1 : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [← mul_div_assoc, div_le_iff₀ h1]
  linarith only [mul_le_mul_of_nonneg_right h (log_pos (by norm_num : (1 : ℝ) < 2)).le,
    (enclosure p hp.pos).2]

private theorem score_bound (n : ℕ) : 32768 * level n ≤ (score n : ℝ) * log 2 := by
  induction n with
  | zero =>
    norm_num [score, level]
    linarith [log_two_gt_d9]
  | succ n ih =>
    rw [score, Nat.cast_add]
    unfold level at ih ⊢
    rw [Nat.primesLE_succ]
    by_cases hp : (n + 1).Prime
    · rw [ite_eq_left (candidate_of_prime hp), ite_eq_left hp, sum_insert (Nat.notMem_primesLE n)]
      linarith only [ih, inc_le _ hp]
    · rw [ite_eq_right hp]
      apply ih.trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (log_pos (by norm_num : (1 : ℝ) < 2)).le

private theorem small_upper (n : ℕ) (hn : 24 ≤ n) (hn' : n ≤ 1024) : level n ≤ 5 / 4 * log n := by
  have ht := valid hn'
  rw [test, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht
  have h : 4 * (score n : ℝ) ≤ 5 * (bits n : ℝ) * 1024 := by exact_mod_cast ht.1 hn
  have hp : 0 < log 2 := log_pos (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h hp.le, score_bound n, (enclosure n (by omega)).1]

private theorem small_pre (n : ℕ) (hn : (n + 1).Prime) (hn' : n + 1 ≤ 1024) :
    level n * (((n + 1 : ℕ) : ℝ) - 1) ≤ 5 / 4 * log ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
  have ht := valid hn'
  rw [test, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht
  let p := n + 1
  have h : 4 * (score n : ℝ) * n ≤ 5 * (bits p : ℝ) * 1024 * p := by
    exact_mod_cast ht.2 (candidate_of_prime hn)
  have hp : 0 < log 2 := log_pos (by norm_num)
  rw [show ((n + 1 : ℕ) : ℝ) - 1 = n by simp]
  have h1 := mul_le_mul_of_nonneg_right (score_bound n) (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_right (enclosure p (by unfold p; omega)).1 (Nat.cast_nonneg (α := ℝ) p)
  change level n * n ≤ 5 / 4 * log p * p
  linarith only [mul_le_mul_of_nonneg_right h hp.le, h1, h2]

/-- Explicit upper bound on the weight for all cutoffs at least 24. -/
theorem level_upper (n : ℕ) (hn : 24 ≤ n) : level n ≤ 5 / 4 * log n := by
  rcases le_total n 1024 with h|h
  · exact small_upper n hn h
  exact large_upper n h

private theorem step_grow (n : ℕ) (hp : (n + 1).Prime) :
    (1 + 4 / (5 * ((n + 1 : ℕ) : ℝ))) * level n ≤ level (n + 1) := by
  let p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hp2 : 2 ≤ p := by unfold p; exact_mod_cast hp.two_le
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hn := hp.two_le
  have hle : level n * (p - 1) ≤ 5 / 4 * log p * p := by
    by_cases hs : n + 1 ≤ 1024
    · exact small_pre n hp hs
    have hln := level_upper n (by omega)
    have h0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnp : (n : ℝ) ≤ p := by unfold p; simp
    have h := mul_le_mul_of_nonneg_left (log_le_log h0 hnp) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    exact (mul_le_mul_of_nonneg_left (show p - 1 ≤ p by linarith) (level_pos n).le).trans
      (mul_le_mul_of_nonneg_right (hln.trans h) hp0.le)
  have inc : level (n + 1) = level n + log p / (p - 1) := by
    unfold level
    rw [Nat.primesLE_succ, ite_eq_left hp, Finset.sum_insert (Nat.notMem_primesLE n)]
    change 1 + (log p / (p - 1) + _) = _
    ring
  rw [inc]
  change (1 + 4 / (5 * p)) * level n ≤ _
  field_simp
  linarith

/-- Relative error bound at cutoff n for a progression of length parameter X. -/
def err (n : ℕ) (X : ℝ) : ℝ := (20 * level n / log (2 * X)) ^ 20

private theorem err_nn (n : ℕ) (X : ℝ) : 0 ≤ err n X := by
  unfold err
  exact Even.pow_nonneg (by decide : Even 20) _

private theorem err_base (n : ℕ) {X : ℝ} (hX : 1 ≤ X) : 1 ≤ X * err n X := by
  have hX0 : 0 < X := by linarith
  have hl : 0 < log (2 * X) := log_pos (by linarith)
  have hc : 20 ≤ 20 * level n := by linarith [log_two_gt_d9, level_floor n]
  let t := log X / 20
  have hlt : log (2 * X) ≤ exp t * (20 * level n) := by
    rw [log_mul (by norm_num) hX0.ne']
    have hh := mul_le_mul_of_nonneg_left hc (exp_pos t).le
    unfold t at *
    linarith [add_one_le_exp (log X / 20), log_two_lt_d9]
  have he : 1 ≤ exp t * (20 * level n / log (2 * X)) := by
    rw [← mul_div_assoc, le_div_iff₀ hl, one_mul]
    exact hlt
  have he' := one_le_pow₀ he (n := 20)
  rw [mul_pow, ← Real.exp_nat_mul, show ((20 : ℕ) : ℝ) * t = log X by unfold t; norm_num; ring,
      Real.exp_log hX0] at he'
  exact he'

private theorem growth_numeric (p k : ℕ) (hp : p.Prime) (hk : k ≤ 4) (hkp : k < p) :
    1 + 3 * ((k : ℝ) / p) ≤ (1 - (k : ℝ) / p) * (1 + 4 / (5 * (p : ℝ))) ^ 20 := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have hkp' : (k : ℝ) < p := by exact_mod_cast hkp
  have hpos : 0 ≤ 1 - (k : ℝ) / p := by rw [sub_nonneg, div_le_one hp']; exact hkp'.le
  have htwo := hp.two_le
  by_cases h : 12 ≤ p
  · have hp12 : (12 : ℝ) ≤ p := by exact_mod_cast h
    have hg := one_add_mul_le_pow (show (-2 : ℝ) ≤ 4 / (5 * (p : ℝ)) from
      le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)) 5
    have h1 : 1 + 4 / (p : ℝ) ≤ (1 + 4 / (5 * (p : ℝ))) ^ 5 := by
      apply le_trans _ hg
      norm_num
      field_simp
      linarith
    have h2 : 1 + 16 / (p : ℝ) + 96 / (p : ℝ) ^ 2 ≤ (1 + 4 / (5 * (p : ℝ))) ^ 20 := by
      rw [show 20 = 5 * 4 by decide, pow_mul]
      apply le_trans _ (pow_le_pow_left₀ (by positivity) h1 4)
      field_simp
      nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_left h2 hpos)
    have ht : (k : ℝ) / p ≤ 4 / (p : ℝ) := div_le_div_of_nonneg_right hk' hp'.le
    apply le_trans (show 1 + 3 * ((k : ℝ) / p) ≤ 1 + 3 * (4 / (p : ℝ)) by linarith)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 1 - 4 / (p : ℝ) ≤ 1 - (k : ℝ) / p by linarith) (by positivity))
    field_simp
    linarith
  · have hs : p ≤ 11 := by omega
    have hpred : (k : ℝ) + 1 ≤ p := by exact_mod_cast hkp
    interval_cases p <;> norm_num at hpred ⊢ <;> linarith only [hk', hpred]

private theorem err_grow (n k : ℕ) (hp : (n + 1).Prime) (hk : k ≤ 4) (hkp : k < n + 1)
    {X : ℝ} (hX : 1 ≤ X) :
    (1 + 3 * ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) * err n X ≤
      (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) * err (n + 1) X := by
  let p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hp' : 0 < p := by unfold p; positivity
  have hkp' : (k : ℝ) < p := by unfold p; exact_mod_cast hkp
  have hl : 0 < log (2 * X) := log_pos (by linarith)
  have hmul := mul_le_mul_of_nonneg_right (growth_numeric _ _ hp hk hkp) (err_nn n X)
  refine hmul.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one hp').mpr hkp'.le))
  unfold err
  rw [← mul_pow]
  have hn := level_pos n
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc, mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (step_grow n hp) (by norm_num)) hl.le

private theorem err_step (n : ℕ) (hp : (n + 1).Prime) {X : ℝ} (hX : 1 ≤ X)
    (hs : err (n + 1) X < 3 ∨ n + 1 = 5 ∧ err (n + 1) X < 7) :
    1 ≤ X / ((n + 1 : ℕ) : ℝ) ∧ err n (X / ((n + 1 : ℕ) : ℝ)) ≤ 3 * err n X := by
  let p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hp2 : 2 ≤ p := by unfold p; exact_mod_cast hp.two_le
  have hp' : 0 < p := by linarith
  have hX0 : 0 < X := by linarith
  have hl : 0 < log (2 * X) := log_pos (by linarith)
  have hn := level_pos n
  have hlg : log p ≤ level (n + 1) := level_lower _ hp.pos
  have hlogp := log_pos (by linarith : 1 < p)
  have hbig : 94 / 5 * log p < log (2 * X) := by
    by_contra! h
    rcases hs with hs | ⟨h5, hs⟩
    · have hb : (100 : ℝ) / 94 ≤ 20 * level (n + 1) / log (2 * X) :=
        (div_le_div_iff₀ (by norm_num) hl).mpr (by linarith)
      exact hs.not_ge (le_trans (by norm_num : (3 : ℝ) ≤ (100 / 94 : ℝ) ^ 20)
        (pow_le_pow_left₀ (by norm_num) hb 20))
    · have hlevel : 11 / 10 * log p ≤ level (n + 1) := by
        have hl5 := log_le_log (by norm_num : (0 : ℝ) < 5 ^ 3) (by norm_num : (5 : ℝ) ^ 3 ≤ 2 ^ 7)
        rw [log_pow, log_pow] at hl5
        norm_num at hl5
        have h3 := log_natCast_nonneg 3
        norm_num at h3
        unfold p level
        rw [h5, show Nat.primesLE 5 = {2, 3, 5} by decide]
        norm_num
        linarith [log_two_lt_d9]
      have hb : (110 : ℝ) / 94 ≤ 20 * level (n + 1) / log (2 * X) :=
        (div_le_div_iff₀ (by norm_num) hl).mpr (by linarith)
      exact hs.not_ge (le_trans (by norm_num : (7 : ℝ) ≤ (110 / 94 : ℝ) ^ 20)
        (pow_le_pow_left₀ (by norm_num) hb 20))
  have hle : 1 ≤ X / p := by
    rw [one_le_div hp', ← log_le_log_iff hp' hX0]
    rw [log_mul (by norm_num) hX0.ne'] at hbig
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hp2]
  refine ⟨hle, ?_⟩
  have hl' : 0 < log (2 * (X / p)) := log_pos (by linarith)
  have hratio : 20 * level n / log (2 * (X / p)) ≤ 94 / 89 * (20 * level n / log (2 * X)) := by
    have hh : log (2 * (X / p)) = log (2 * X) - log p := by
      rw [← mul_div_assoc, log_div (by positivity) hp'.ne']
    rw [← mul_div_assoc (94 / 89 : ℝ), div_le_div_iff₀ hl' hl, hh]
    nlinarith [mul_lt_mul_of_pos_left hbig hn]
  apply (pow_le_pow_left₀ (by positivity) hratio 20).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num : ((94 : ℝ) / 89) ^ 20 ≤ 3) (err_nn n X)

-- E and F are relative error bounds before and after removing density d.
private theorem step_bound {A S U d E F : ℝ}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hU : S ≤ U) (hd : 0 ≤ d) (hd' : d ≤ 4 / 5)
    (hbudget : (1 + 3 * d) * E ≤ (1 - d) * F)
    (hbefore : |U - A| ≤ A * E)
    (hwhen : F < 3 ∨ 2 / 3 < d ∧ F < 7 → |(U - S) - A * d| ≤ A * d * (3 * E)) :
    |S - A * (1 - d)| ≤ A * (1 - d) * F := by
  have h := mul_le_mul_of_nonneg_left hbudget hA
  obtain ⟨hl, hu⟩ := abs_le.mp hbefore
  by_cases hf : F < 3 ∨ 2 / 3 < d ∧ F < 7
  · obtain ⟨hr, hs⟩ := abs_le.mp (hwhen hf)
    rw [abs_le]
    constructor <;> linarith
  · have hf3 : 3 ≤ F := le_of_not_gt fun h => hf (Or.inl h)
    have hmin : 1 + 3 * d ≤ 3 * (1 - d) * F := by
      by_cases hs : 2 / 3 < d
      · have hf7 : 7 ≤ F := le_of_not_gt fun h => hf (Or.inr ⟨hs, h⟩)
        nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ F - 7 by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith) (show 0 ≤ F - 3 by linarith)]
    have hs : E + d ≤ (1 - d) * F := by
      apply le_of_mul_le_mul_left _ (show 0 < 1 + 3 * d by linarith)
      linarith [mul_le_mul_of_nonneg_left hmin hd]
    have hA' : 0 ≤ A * (1 - d) := mul_nonneg hA (by linarith)
    rw [abs_le]
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show 1 ≤ F by linarith) hA']
    · linarith [mul_le_mul_of_nonneg_left hs hA]

/-- Canonical forbidden residues, at most four per prime, leaving an allowed class. -/
structure Classes where
  bad : ℕ → Finset ℕ
  small : ∀ p : ℕ, p.Prime → (bad p).card ≤ 4
  proper : ∀ p : ℕ, p.Prime → (bad p).card < p
  canonical : ∀ p : ℕ, p.Prime → ∀ r ∈ bad p, r < p

/-- Product of the surviving proportions at all primes up to n. -/
def density (C : Classes) (n : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE n, (1 - ((C.bad p).card : ℝ) / p)

/-- Every prime leaves an allowed class, so the predicted density is positive. -/
theorem density_pos (C : Classes) (n : ℕ) : 0 < density C n := by
  apply Finset.prod_pos
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast h.pos : (0 : ℝ) < p)).mpr
    (by exact_mod_cast C.proper p h))

/-- Integers in [0, N) congruent to r modulo d that avoid all forbidden classes up to n. -/
def survivors (C : Classes) (n N d r : ℕ) : Finset ℕ :=
  (range N).filter fun x => x ≡ r [MOD d] ∧ ∀ p ∈ Nat.primesLE n, x % p ∉ C.bad p

/-- The number of survivors as a real number. -/
def count (C : Classes) (n N d r : ℕ) : ℝ := (survivors C n N d r).card

private theorem base_estimate (C : Classes) (N d r : ℕ) (hd : 0 < d) :
    |count C 1 N d r - (N : ℝ) / d| ≤ 1 := by
  have h1 : Nat.primesLE 1 = ∅ := by decide
  have eq : survivors C 1 N d r = (range N).filter (· ≡ r [MOD d]) := by
    simp [survivors, h1]
  unfold count
  rw [eq, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self N d)
  have hu : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    have h : N < (N / d + 1) * d := by
      rw [add_mul, one_mul, mul_comm (N / d)]
      have := Nat.div_add_mod N d
      have := Nat.mod_lt N hd
      omega
    exact_mod_cast h
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

private theorem decompose (C : Classes) (n N d r : ℕ) (hp : (n + 1).Prime)
    (hc : d.Coprime (n + 1)) :
    count C n N d r - count C (n + 1) N d r =
      ∑ b ∈ C.bad (n + 1), count C n N (d * (n + 1)) (Nat.chineseRemainder hc r b).val := by
  let p := n + 1
  let S := survivors C n N d r
  let T := S.filter (fun x => x % p ∈ C.bad p)
  have hnext : survivors C (n + 1) N d r = S.filter (fun x => x % p ∉ C.bad p) := by
    ext x
    simp only [S, p, survivors, Nat.primesLE_succ, ite_eq_left hp, mem_filter, forall_mem_insert]
    tauto
  have hsum : T.card + (survivors C (n + 1) N d r).card = S.card := by
    rw [hnext]
    exact card_filter_add_card_filter_not _
  have hmap : Set.MapsTo (fun x => x % p) (↑T : Set ℕ) (↑(C.bad p) : Set ℕ) :=
    fun _ hx => (mem_filter.mp hx).2
  have hsplit := Finset.card_eq_sum_card_fiberwise hmap
  have hfib (b : ℕ) (hb : b ∈ C.bad p) :
      T.filter (fun x => x % p = b) =
        survivors C n N (d * p) (Nat.chineseRemainder hc r b).val := by
    have hb' := C.canonical p hp b hb
    have heq (x : ℕ) : x ≡ (Nat.chineseRemainder hc r b).val [MOD d * p] ↔
        x ≡ r [MOD d] ∧ x % p = b := by
      constructor
      · intro h
        obtain ⟨hd, hp'⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
        let hr := Nat.chineseRemainder hc r b
        exact ⟨hd.trans hr.property.1, Eq.trans (hp'.trans hr.property.2) (Nat.mod_eq_of_lt hb')⟩
      · rintro ⟨h1, h2⟩
        exact Nat.chineseRemainder_modEq_unique hc h1 (by
          change x % p = b % p
          rwa [Nat.mod_eq_of_lt hb'])
    ext x
    simp only [S, T, survivors, mem_filter, heq]
    constructor
    · rintro ⟨⟨⟨hx, h1, h2⟩, _⟩, he⟩
      exact ⟨hx, ⟨h1, he⟩, h2⟩
    · rintro ⟨hx, ⟨h1, he⟩, h2⟩
      exact ⟨⟨⟨hx, h1, h2⟩, he.symm ▸ hb⟩, he⟩
  have ht : T.card = ∑ b ∈ C.bad p, (survivors C n N (d * p)
      (Nat.chineseRemainder hc r b).val).card := by
    rw [hsplit]
    exact sum_congr rfl fun b hb => congrArg Finset.card (hfib b hb)
  unfold count
  rw [← Nat.cast_sum, ← ht, show survivors C n N d r = S from rfl, ← hsum, Nat.cast_add]
  ring

-- Counting on all progressions with step coprime to the sieving primes
-- lets the induction pass to a single bad residue without rounding X.
/-- Two-sided sieve estimate on a progression. The main term is the length
parameter N / d multiplied by the product of the surviving proportions. -/
theorem estimate (C : Classes) (n : ℕ) (hn : 1 ≤ n) (N d r : ℕ)
    (hd : 0 < d) (hc : ∀ p : ℕ, p.Prime → p ≤ n → ¬ p ∣ d)
    (hX : 1 ≤ (N : ℝ) / d) :
    |count C n N d r - (N : ℝ) / d * density C n| ≤
      (N : ℝ) / d * density C n * err n ((N : ℝ) / d) := by
  induction n, hn using Nat.le_induction generalizing d r with
  | base =>
    have hdens : density C 1 = 1 := by
      rw [density, show Nat.primesLE 1 = ∅ by decide, Finset.prod_empty]
    rw [hdens, mul_one]
    exact (base_estimate C N d r hd).trans (err_base 1 hX)
  | succ n hn ih =>
    let X := (N : ℝ) / d
    have hX0 : 0 < X := by unfold X; linarith
    have hless : ∀ q : ℕ, q.Prime → q ≤ n → ¬ q ∣ d :=
      fun q hq hqn => hc q hq (by omega)
    have hbefore := ih d r hd hless hX
    have hV := density_pos C n
    by_cases hp : (n + 1).Prime
    · let p := n + 1
      let k := (C.bad p).card
      have hpk : k < p := C.proper _ hp
      have hk : k ≤ 4 := C.small _ hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hc' := (hp.coprime_iff_not_dvd.mpr (hc _ hp le_rfl)).symm
      have hh := decompose C n N d r hp hc'
      have hmono : count C p N d r ≤ count C n N d r :=
        sub_nonneg.mp (hh.symm ▸ (show (0 : ℝ) ≤ ∑ b ∈ C.bad p,
          count C n N (d * p) (Nat.chineseRemainder hc' r b).val from
          sum_nonneg fun _ _ => Nat.cast_nonneg _))
      have hdens : density C p = density C n * (1 - (k : ℝ) / p) := by
        unfold density p
        rw [Nat.primesLE_succ, ite_eq_left hp, Finset.prod_insert (Nat.notMem_primesLE n), mul_comm]
      have hfrac : (k : ℝ) / p ≤ 4 / 5 :=
        (div_le_div_iff₀ hp0 (by norm_num)).mpr (by exact_mod_cast (show k * 5 ≤ 4 * p by omega))
      change |count C p N d r - X * density C p| ≤ X * density C p * err p X
      rw [hdens, ← mul_assoc]
      apply step_bound (mul_nonneg hX0.le hV.le) (show 0 ≤ count C (n + 1) N d r from Nat.cast_nonneg _) hmono
        (by positivity) hfrac (err_grow n k hp hk hpk hX) hbefore
      intro hs
      have hcrit : err (n + 1) X < 3 ∨ n + 1 = 5 ∧ err (n + 1) X < 7 := by
        rcases hs with h|⟨hd', h⟩
        · exact Or.inl h
        have hlt : 2 * p < k * 3 := by
          exact_mod_cast (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) hp0).mp hd'
        right
        have hne : p ≠ 4 := fun h4 => (by decide : ¬ Nat.Prime 4) (h4 ▸ (show p.Prime from hp))
        exact ⟨show p = 5 by omega, h⟩
      obtain ⟨hxp, herr⟩ := err_step n hp hX hcrit
      have he : (N : ℝ) / ((d * p : ℕ) : ℝ) = X / p := by unfold X; rw [Nat.cast_mul]; ring
      have hcnew : ∀ q : ℕ, q.Prime → q ≤ n → ¬ q ∣ d * p := by
        intro q hq hqn hdiv
        have heq := (hq.dvd_mul.mp hdiv).resolve_left (hless _ hq hqn)
        have heqp : p = q := (hp.dvd_iff_eq hq.ne_one).mp heq
        unfold p at heqp
        omega
      let T (b : ℕ) := count C n N (d * p) (Nat.chineseRemainder hc' r b).val
      have hT (b : ℕ) : |T b - X / p * density C n| ≤ X / p * density C n * (3 * err n X) := by
        have h := ih (d * p) (Nat.chineseRemainder hc' r b).val (by positivity) hcnew (by rw [he]; exact hxp)
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_left herr (by positivity))
      have hsum := (Finset.abs_sum_le_sum_abs (fun b => T b - X / p * density C n)
        (C.bad p)).trans (Finset.sum_le_sum fun b _ => hT b)
      rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
      rw [hh]
      change |(∑ b ∈ C.bad p, T b) - X * density C n * ((k : ℝ) / p)| ≤ _
      rw [show X * density C n * ((k : ℝ) / p) = (k : ℝ) * (X / p * density C n) by ring]
      exact hsum.trans_eq (by unfold k; ring)
    · have hp' : Nat.primesLE (n + 1) = Nat.primesLE n := by
        rw [Nat.primesLE_succ, ite_eq_right hp]
      have hdens : density C (n + 1) = density C n := by rw [density, hp']; rfl
      have hc' : count C (n + 1) N d r = count C n N d r := by
        simp only [count, survivors, hp']
      have hlev : level (n + 1) = level n := by unfold level; rw [hp']
      rw [hdens, hc', err, hlev]
      exact hbefore

set_option maxRecDepth 4096 in
/-- Below N there is a simultaneous survivor for every prime through B
when B is at least 24 and B ^ 25 < 2 * N. -/
theorem exists_free (C : Classes) {B N : ℕ} (hB : 24 ≤ B) (hsize : B ^ 25 < 2 * N) :
    ∃ x : ℕ, x < N ∧ ∀ p : ℕ, p.Prime → p ≤ B → x % p ∉ C.bad p := by
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hn : 0 < N := by omega
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < N := by positivity
  have hL : 20 * level B < log (2 * (N : ℝ)) := by
    have hb2 : (B : ℝ) ^ 25 < 2 * (N : ℝ) := by exact_mod_cast hsize
    have hlg := Real.log_lt_log (pow_pos hB' 25) hb2
    rw [log_pow] at hlg
    norm_num at hlg
    linarith only [hlg, level_upper B hB]
  have he : err B N < 1 := by
    have hl := level_pos B
    have hpos : 0 < log (2 * (N : ℝ)) := by linarith only [hL, hl]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hpos).mpr hL) (by decide : 20 ≠ 0)
  have ha := estimate C B (by omega) N 1 0 (by decide)
    (fun q hq _ hd => hq.ne_one (Nat.eq_one_of_dvd_one hd)) (by simpa using hN)
  rw [Nat.cast_one, div_one] at ha
  have hg := (abs_le.mp ha).1
  have hV := density_pos C B
  have hcount : 0 < count C B N 1 0 := by linarith only [hg, mul_lt_mul_of_pos_left he (mul_pos hN0 hV)]
  unfold count at hcount
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcount)
  obtain ⟨hr, _, hx'⟩ := Finset.mem_filter.mp hx
  exact ⟨x, mem_range.mp hr, fun p hp hpB => hx' p (Nat.mem_primesLE.mpr ⟨hpB, hp⟩)⟩

end

end GoldbachCircleToolkit.PowerRangeSieve
