/- Copyright (c) 2026 the goldbach-grh-circle-toolkit contributors. Released under Apache-2.0. -/
import Mathlib

/-!
# Chebyshev's theta and Abel summation for prime sums

`theta n` is the sum of `log p` over the primes `p ≤ n`, the logarithm of the product of the
primes up to `n`. The module provides

* the increment formula `theta n - theta (n - 1) = [n prime] * log n`;
* the summation-by-parts identity for a weighted prime sum over `(A, B]`;
* the epsilon-control converting `theta x / x → 1` into `|theta n - n| ≤ ε n` eventually;
* two asymptotic tools used in weighted prime number estimates: `⌊k n⌋ / n → k` and
  `log₂ n / √n → 0`.

Together these are enough to run Abel summation arguments on prime sums without any further
infrastructure.
-/

namespace GoldbachCircleToolkit.ChebyshevTheta

open Filter
open scoped Topology

/-- Chebyshev's theta: the sum of `log p` over the primes `p ≤ n`. -/
noncomputable def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)

/-- `Nat.primesLE` is the prime filter of the initial range. -/
theorem primesLE_eq_filter (n : ℕ) :
    Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]

/-- Bridge: the discrete sum is Mathlib's `Chebyshev.theta` at natural arguments. -/
theorem theta_eq_chebyshev_theta (n : ℕ) : theta n = Chebyshev.theta (n : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  unfold theta
  rw [primesLE_eq_filter]

/-- Bridge: at floors the discrete sum is Mathlib's `Chebyshev.theta`. -/
theorem theta_floor_eq_chebyshev_theta (x : ℝ) : theta (Nat.floor x) = Chebyshev.theta x := by
  rw [theta_eq_chebyshev_theta]
  exact (Chebyshev.theta_eq_theta_coe_floor x).symm

theorem theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  rw [theta_eq_chebyshev_theta]
  exact Chebyshev.theta_nonneg _

theorem theta_mono : Monotone theta := by
  intro m n hmn
  rw [theta_eq_chebyshev_theta, theta_eq_chebyshev_theta]
  exact Chebyshev.theta_mono (by exact_mod_cast hmn)

theorem theta_succ (m : ℕ) :
    theta (m + 1) = theta m + (if (m + 1).Prime then Real.log ((m + 1) : ℝ) else 0) := by
  unfold theta
  simp only [Finset.sum_filter]
  rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_range_succ]
  push_cast
  ring

/-- The increment of `theta` at `m` is `log m` when `m` is prime and zero otherwise. -/
theorem theta_sub_theta_pred (m : ℕ) :
    theta m - theta (m - 1) = if m.Prime then Real.log (m : ℝ) else 0 := by
  cases m with
  | zero =>
    have h0 : ¬ Nat.Prime 0 := fun h => by have := h.two_le; omega
    simp [theta, h0]
  | succ k =>
    rw [Nat.succ_sub_one, theta_succ k]
    push_cast
    ring

/-- Truncated telescoping of the `theta` increments. -/
theorem sum_range_theta_sub (n : ℕ) :
    ∑ j ∈ Finset.range n, (theta j - theta (j - 1)) = theta (n - 1) := by
  induction n with
  | zero =>
    unfold theta
    rw [Finset.range_one]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_singleton] at hp
    obtain ⟨rfl, hprime⟩ := hp
    exact absurd hprime (fun h' => by have := h'.two_le; omega)
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | k
    · simp [theta]
    · rw [Nat.succ_sub_one, Nat.succ_sub_one]
      ring

/-- Summation by parts for a weighted prime sum over `(A, B]`. -/
theorem abel_prime_sum (A B : ℕ) (hAB : A < B) (g : ℕ → ℝ) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, g p * Real.log (p : ℝ)
      = g B * theta B - g (A + 1) * theta A
        - ∑ i ∈ Finset.Ioc A (B - 1), (g (i + 1) - g i) * theta i := by
  have h := Finset.sum_Ioc_by_parts (R := ℝ) (M := ℝ) g
    (fun i => theta i - theta (i - 1)) hAB
  have hL : ∑ i ∈ Finset.Ioc A B, g i * (theta i - theta (i - 1))
      = ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, g p * Real.log (p : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [theta_sub_theta_pred]
    by_cases hpi : i.Prime
    · rw [ite_eq_left hpi, ite_eq_left hpi]
    · rw [ite_eq_right hpi, ite_eq_right hpi, mul_zero]
  have hR : ∀ i : ℕ, (∑ j ∈ Finset.range (i + 1), (theta j - theta (j - 1))) = theta i := by
    intro i
    have hsub := sum_range_theta_sub (i + 1)
    rwa [Nat.succ_sub_one] at hsub
  simp only [smul_eq_mul] at h
  rw [hL, hR B, hR A] at h
  simpa [hR] using h

/-- From `theta x / x → 1`: for every `ε > 0`, eventually `|theta n - n| ≤ ε n`. -/
theorem theta_tendsto_close
    (h : Tendsto (fun x : ℝ => theta (Nat.floor x) / x) atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |theta n - (n : ℝ)| ≤ ε * (n : ℝ) := by
  intro ε hε
  have hreal : ∀ᶠ x : ℝ in atTop, |theta (Nat.floor x) / x - 1| ≤ ε := by
    have h0 : Tendsto (fun x : ℝ => theta (Nat.floor x) / x - 1) atTop (nhds 0) := by
      simpa using h.sub_const 1
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) ε hε
    refine eventually_atTop.2 ⟨N, fun x hx => ?_⟩
    have hx' := hN x hx
    rw [Real.dist_eq] at hx'
    simpa using le_of_lt hx'
  obtain ⟨X, hX⟩ := eventually_atTop.1 hreal
  refine eventually_atTop.2 ⟨max (Nat.ceil X) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hXle : X ≤ (n : ℝ) := by
    calc X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
      _ ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have h' := hX (n : ℝ) hXle
  have hfloor : Nat.floor ((n : ℝ)) = n := Nat.floor_natCast n
  rw [hfloor] at h'
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [abs_le] at h' ⊢
  constructor
  · have h1 : 1 - ε ≤ theta n / (n : ℝ) := by linarith [h'.1]
    rw [le_div_iff₀ hnpos] at h1
    linarith
  · have h2 : theta n / (n : ℝ) ≤ ε + 1 := by linarith [h'.2]
    rw [div_le_iff₀ hnpos] at h2
    linarith

/-- `⌊k n⌋ / n → k` for `k > 0`. -/
theorem tendsto_floor_mul_div (k : ℝ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (Nat.floor (k * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (nhds k) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨Nat.ceil (1 / ε) + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos : (0 : ℝ) ≤ k * (n : ℝ) := by
    exact mul_nonneg hk.le (by positivity)
  have h1 : (Nat.floor (k * (n : ℝ)) : ℝ) ≤ k * (n : ℝ) := Nat.floor_le hpos
  have h2 : k * (n : ℝ) < (Nat.floor (k * (n : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha : (Nat.floor (k * (n : ℝ)) : ℝ) / (n : ℝ) ≤ k := by
    rw [div_le_iff₀ hnpos]
    linarith
  have hb : k - 1 / (n : ℝ) ≤ (Nat.floor (k * (n : ℝ)) : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have hmul : (k - 1 / (n : ℝ)) * (n : ℝ) = k * (n : ℝ) - 1 := by
      field_simp
    rw [hmul]
    linarith
  have hbig : (1 : ℝ) / ε < (n : ℝ) := by
    have hle : (1 : ℝ) / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hlt2 : (Nat.ceil (1 / ε) : ℝ) < (n : ℝ) := by
      have hlt3 : Nat.ceil (1 / ε) < n := by omega
      exact_mod_cast hlt3
    linarith
  have hlt : (1 : ℝ) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hε] at hbig
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · linarith

/-- `log₂ n / √n → 0`. -/
theorem tendsto_log_two_div_sqrt :
    Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop, (Nat.log 2 n : ℝ) / Real.sqrt (n : ℝ)
      ≤ (Real.log (n : ℝ) / Real.log 2) / Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn0
    have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 n)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
    have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hdiv : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      hlo.tendsto_div_nhds_zero
    have hcomp : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (nhds 0) :=
      hdiv.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.sqrt_eq_rpow]
  have hdom : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / Real.log 2) / Real.sqrt (n : ℝ))
      atTop (nhds 0) := by
    have := hlog.const_mul (1 / Real.log 2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  exact squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity)) hbound hdom

/-- The `Chebyshev.theta` form of `theta_tendsto_close`: it is enough to assume
`Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)`. -/
theorem chebyshev_theta_tendsto_close
    (h : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, |theta n - (n : ℝ)| ≤ ε * (n : ℝ) := by
  have h' : Tendsto (fun x : ℝ => theta (Nat.floor x) / x) atTop (nhds 1) := by
    refine h.congr' ?_
    filter_upwards with x
    rw [theta_floor_eq_chebyshev_theta]
  exact theta_tendsto_close h'

attribute [simp] theta_eq_chebyshev_theta

end GoldbachCircleToolkit.ChebyshevTheta
