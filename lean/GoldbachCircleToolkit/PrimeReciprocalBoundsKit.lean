/-
# Prime reciprocal sums: dyadic block bounds

Upper bounds for the prime reciprocal sum.  The key estimate is the dyadic block
bound: on `(2^k, 2^(k+1)]` each prime contributes `1/p <= (log p) / (p * k log 2)`,
and the total `sum log p` over the block is dominated by Chebyshev's theta at
`2^(k+1)`, which Mathlib bounds by `log 4 * 2^(k+1)`.  Hence the block mass is
`O(1/k)`, and summing over the `log_2 N` blocks gives `O(log log N)`.

Independently authored for the Goldbach research desk tooling; Apache-2.0;
Mathlib only.
-/
import Mathlib

namespace GoldbachCircleToolkit.PrimeReciprocalBounds

open Finset
open scoped Nat.Prime

/-- Indicator weight `1/p` on primes and `0` elsewhere. -/
noncomputable def primeWeight (p : ℕ) : ℝ := if p.Prime then (1 : ℝ) / (p : ℝ) else 0

/-- Prime reciprocal sum truncated at `N`. -/
noncomputable def primeRecipUpTo (N : ℕ) : ℝ := ∑ p ∈ Finset.Ioc 0 N, primeWeight p

theorem primeWeight_nonneg (p : ℕ) : 0 ≤ primeWeight p := by
  unfold primeWeight
  split_ifs with hp
  · exact div_nonneg zero_le_one (Nat.cast_nonneg p)
  · exact le_refl 0

/-- **Dyadic block bound.** The prime reciprocal mass on `(2^k, 2^(k+1)]` is at
most `2 log 4 / (k log 2)` for `k >= 1`. -/
theorem block_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ioc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)
      ≤ (2 * Real.log 4) / ((k : ℝ) * Real.log 2) := by
  classical
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hklog : (0 : ℝ) < (k : ℝ) * Real.log 2 := mul_pos (by linarith) hlog2
  have hpow : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ k := by positivity
  have h2k : 2 ≤ (2 : ℕ) ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  set A := (Finset.Ioc ((2 : ℕ) ^ k) ((2 : ℕ) ^ (k + 1))).filter Nat.Prime with hA
  -- stage 1: `1/p <= (1/(k log 2)) * (log p / p)`
  have stage1 : ∑ p ∈ A, (1 : ℝ) / (p : ℝ)
      ≤ (1 / ((k : ℝ) * Real.log 2)) * ∑ p ∈ A, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hI, hpp⟩ := hp
    have hgt : (2 : ℕ) ^ k < p := (Finset.mem_Ioc.mp hI).1
    have hp2 : 2 ≤ p := by omega
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hlogp : (k : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      have h1 : ((2 : ℕ) : ℝ) ^ k < (p : ℝ) := by exact_mod_cast hgt
      have h2 : Real.log (((2 : ℕ) : ℝ) ^ k) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) h1.le
      rw [Real.log_pow] at h2
      have h3 : Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
      rw [h3] at h2
      simpa using h2
    have hd : (1 / ((k : ℝ) * Real.log 2)) * (Real.log (p : ℝ) / (p : ℝ)) - 1 / (p : ℝ)
        = (Real.log (p : ℝ) - (k : ℝ) * Real.log 2) / (((k : ℝ) * Real.log 2) * (p : ℝ)) := by
      field_simp
    have hnn : (0 : ℝ) ≤ (Real.log (p : ℝ) - (k : ℝ) * Real.log 2)
        / (((k : ℝ) * Real.log 2) * (p : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  -- stage 2: `log p / p <= (1/2^k) * log p`
  have stage2 : ∑ p ∈ A, Real.log (p : ℝ) / (p : ℝ)
      ≤ (1 / ((2 : ℕ) : ℝ) ^ k) * ∑ p ∈ A, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hI, hpp⟩ := hp
    have hgt : (2 : ℕ) ^ k < p := (Finset.mem_Ioc.mp hI).1
    have hp2 : 2 ≤ p := by omega
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hlogp : (0 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have hpowle : ((2 : ℕ) : ℝ) ^ k < (p : ℝ) := by exact_mod_cast hgt
    have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 / ((2 : ℕ) : ℝ) ^ k := by
      apply one_div_le_one_div_of_le hpow
      exact hpowle.le
    calc Real.log (p : ℝ) / (p : ℝ) = (1 / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (1 / ((2 : ℕ) : ℝ) ^ k) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hinv hlogp
  -- stage 3: the block log-mass is at most Chebyshev's theta at `2^(k+1)`
  have stage3 : ∑ p ∈ A, Real.log (p : ℝ) ≤ Real.log 4 * (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) := by
    have hsub : A ⊆ Nat.primesLE ((2 : ℕ) ^ (k + 1)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hI, hpp⟩ := hp
      have hb : p ≤ (2 : ℕ) ^ (k + 1) := (Finset.mem_Ioc.mp hI).2
      exact Nat.mem_primesLE.mpr ⟨hb, hpp⟩
    have hmono : ∑ p ∈ A, Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ((2 : ℕ) ^ (k + 1)), Real.log (p : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro p hp _
      obtain ⟨-, hpp⟩ := Nat.mem_primesLE.mp hp
      exact Real.log_nonneg (by exact_mod_cast hpp.one_le)
    have htheta : ∑ p ∈ Nat.primesLE ((2 : ℕ) ^ (k + 1)), Real.log (p : ℝ)
        = Chebyshev.theta ((((2 : ℕ) ^ (k + 1) : ℕ) : ℝ)) :=
      (Chebyshev.theta_eq_sum_primesLE_log ((2 : ℕ) ^ (k + 1))).symm
    have hbound : Chebyshev.theta ((((2 : ℕ) ^ (k + 1) : ℕ) : ℝ))
        ≤ Real.log 4 * (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    linarith [hmono, htheta.le, htheta.ge, hbound]
  -- final arithmetic
  have hfinal : (1 / ((k : ℝ) * Real.log 2)) * ((1 / ((2 : ℕ) : ℝ) ^ k) *
        (Real.log 4 * (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ)))
      = (2 * Real.log 4) / ((k : ℝ) * Real.log 2) := by
    have hcast : (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ k * 2 := by
      push_cast
      rw [pow_succ]
    rw [hcast]
    field_simp
  calc ∑ p ∈ A, (1 : ℝ) / (p : ℝ)
      ≤ (1 / ((k : ℝ) * Real.log 2)) * ∑ p ∈ A, Real.log (p : ℝ) / (p : ℝ) := stage1
    _ ≤ (1 / ((k : ℝ) * Real.log 2)) * ((1 / ((2 : ℕ) : ℝ) ^ k) * ∑ p ∈ A, Real.log (p : ℝ)) := by
          refine mul_le_mul_of_nonneg_left stage2 ?_
          positivity
    _ ≤ (1 / ((k : ℝ) * Real.log 2)) * ((1 / ((2 : ℕ) : ℝ) ^ k) *
          (Real.log 4 * (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left stage3 ?_
          positivity
    _ = (2 * Real.log 4) / ((k : ℝ) * Real.log 2) := hfinal

/-- Monotonicity of the truncated prime reciprocal sum. -/
theorem primeRecipUpTo_mono {N M : ℕ} (h : N ≤ M) : primeRecipUpTo N ≤ primeRecipUpTo M := by
  unfold primeRecipUpTo
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p hp
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hp).1, le_trans (Finset.mem_Ioc.mp hp).2 h⟩
  · intro p _ _
    exact primeWeight_nonneg p

/-- The dyadic block bound in terms of the indicator weight `primeWeight`. -/
theorem block_weight_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ Finset.Ioc ((2 : ℕ) ^ n) ((2 : ℕ) ^ (n + 1)), primeWeight p
      ≤ (2 * Real.log 4) / ((n : ℝ) * Real.log 2) := by
  unfold primeWeight
  rw [← Finset.sum_filter]
  exact block_le hn

/-- **Explicit logarithmic upper bound.** The prime reciprocal sum up to `N` is at
most `1 + log (N + 1)`. -/
theorem primeRecipUpTo_le_log_add_one (N : ℕ) :
    primeRecipUpTo N ≤ 1 + Real.log ((N : ℝ) + 1) := by
  have hI : Finset.Ioc 0 N = Finset.Icc 1 N := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hstep : primeRecipUpTo N ≤ ∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹ := by
    unfold primeRecipUpTo
    rw [hI]
    refine Finset.sum_le_sum ?_
    intro p hp
    unfold primeWeight
    split_ifs with hpp
    · rw [one_div]
    · exact inv_nonneg.mpr (Nat.cast_nonneg p)
  have hharm : (∑ n ∈ Finset.Icc 1 N, ((n : ℝ))⁻¹) = harmonic N := by
    simp [harmonic_eq_sum_Icc]
  have hb : harmonic N ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N
  have hlog : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos0
    · subst h0
      simp
    · have hx : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hpos0
      exact Real.log_le_log hx (by linarith)
  linarith

end GoldbachCircleToolkit.PrimeReciprocalBounds
