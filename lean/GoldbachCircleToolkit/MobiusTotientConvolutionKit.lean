/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import Mathlib

/-!
# Exact Möbius–Totient Dirichlet Convolution and Smooth–Rough Divisor Decoupling

Pure-Mathlib arithmetic-function identities decoupling the coprime Möbius–totient weight
`1_{(n, m) = 1} * μ(n) / φ(n)` into a Dirichlet convolution with `μ(n) / n`:

1. `mobiusTotientKernel m`: the multiplicative arithmetic function `h_m : ArithmeticFunction ℝ`
   taking values on prime powers `p ^ j` (`j ≥ 1`) given by
   * `h_m(p ^ j) = p ^ (-j)` when `p ∣ m`,
   * `h_m(p ^ j) = -((p - 1) * p ^ j)⁻¹` when `¬ p ∣ m`.
2. `coprimeMobiusDivTotient_eq_mul` and `coprime_mobius_div_totient_eq_sum_divisors`:
   exact Dirichlet convolution identity
   `(if n.Coprime m then (μ n : ℝ) / φ n else 0) = ∑ d ∈ n.divisors, h_m(d) * (μ(n / d) / (n / d))`
   for every `n ≥ 1` and `m : ℕ`.
3. `mobiusTotientKernel_prime_power_partial_sum_dvd` / `..._not_dvd` and
   `mobiusTotientKernel_prime_power_hasSum_dvd` / `..._not_dvd`:
   exact finite partial sums and local Euler-factor limits `p / (p - 1)` (for `p ∣ m`) and
   `1 - 1 / (p - 1) ^ 2` (for `¬ p ∣ m`), plus `abs_mobiusTotientKernel_prime_pow_le`.
4. `smooth_rough_divisor_sum_eq_left`: for coprime `a, b` with every prime factor of `b`
   exceeding `Y`, any divisor sum truncated at `d ≤ Y` over `a * b` equals the truncated
   divisor sum over `a` alone.

Pure Mathlib (`Lean 4.36.0`), zero `sorry`, standard axioms only.
-/

open Finset BigOperators ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace GoldbachCircleToolkit.MobiusTotientConvolution

/-- Prime-power local value of the Möbius–totient convolution kernel `h_m` at `p ^ j`. -/
def localKernelFactor (m p j : ℕ) : ℝ :=
  if j = 0 then 1
  else if p ∣ m then ((p : ℝ) ^ j)⁻¹
  else -(((p : ℝ) - 1) * (p : ℝ) ^ j)⁻¹

/-- The multiplicative kernel `h_m : ArithmeticFunction ℝ` such that
`(1_{(·, m) = 1} * μ / φ) = h_m * (μ / id)`. -/
def mobiusTotientKernel (m : ℕ) : ArithmeticFunction ℝ where
  toFun n :=
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors, localKernelFactor m p (n.factorization p)
  map_zero' := rfl

/-- The arithmetic function `n ↦ if n.Coprime m then μ(n) / φ(n) else 0` (with `0 ↦ 0`). -/
def coprimeMobiusDivTotient (m : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else if n.Coprime m then (μ n : ℝ) / (Nat.totient n : ℝ) else 0
  map_zero' := rfl

/-- The arithmetic function `n ↦ μ(n) / n` (with `0 ↦ 0`). -/
def mobiusDivId : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (μ n : ℝ) / (n : ℝ)
  map_zero' := rfl

private lemma localKernelFactor_zero (m p : ℕ) : localKernelFactor m p 0 = 1 := by
  simp [localKernelFactor]

/-- Explicit value of `mobiusTotientKernel m` at `1`. -/
theorem mobiusTotientKernel_one (m : ℕ) : mobiusTotientKernel m 1 = 1 := by
  simp [mobiusTotientKernel]

/-- Explicit value of `mobiusTotientKernel m` on a prime power `p ^ j` with `j ≥ 1`. -/
theorem mobiusTotientKernel_prime_pow (m p j : ℕ) (hp : p.Prime) (hj : 0 < j) :
    mobiusTotientKernel m (p ^ j) =
      if p ∣ m then ((p : ℝ) ^ j)⁻¹ else -(((p : ℝ) - 1) * (p : ℝ) ^ j)⁻¹ := by
  have hne : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
  have hpf : (p ^ j).primeFactors = {p} := Nat.primeFactors_pow p hj.ne' ▸ hp.primeFactors
  have hfac : (p ^ j).factorization p = j := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  simp only [mobiusTotientKernel, ArithmeticFunction.coe_mk, ite_eq_right hne, hpf, Finset.prod_singleton,
    hfac, localKernelFactor, ite_eq_right hj.ne']

/-- `mobiusTotientKernel m` is multiplicative. -/
theorem mobiusTotientKernel_isMultiplicative (m : ℕ) :
    (mobiusTotientKernel m).IsMultiplicative := by
  refine ⟨mobiusTotientKernel_one m, ?_⟩
  intro a b hcop
  by_cases ha : a = 0
  · subst ha; simp [mobiusTotientKernel]
  by_cases hb : b = 0
  · subst hb; simp [mobiusTotientKernel]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [mobiusTotientKernel, ArithmeticFunction.coe_mk, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
  have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hb0 : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hb0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have ha0 : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, ha0, zero_add]

private lemma coprimeMobiusDivTotient_isMultiplicative (m : ℕ) :
    (coprimeMobiusDivTotient m).IsMultiplicative := by
  refine ⟨by simp [coprimeMobiusDivTotient], ?_⟩
  intro a b hcop
  by_cases ha : a = 0
  · subst ha; simp [coprimeMobiusDivTotient]
  by_cases hb : b = 0
  · subst hb; simp [coprimeMobiusDivTotient]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [coprimeMobiusDivTotient, ArithmeticFunction.coe_mk, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
  by_cases hca : a.Coprime m
  · by_cases hcb : b.Coprime m
    · have hcab : (a * b).Coprime m := hca.mul_left hcb
      simp only [ite_eq_left hca, ite_eq_left hcb, ite_eq_left hcab]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        Nat.totient_mul hcop]
      push_cast
      ring
    · have hcab : ¬ (a * b).Coprime m := fun h => hcb (Nat.coprime_mul_iff_left.mp h).2
      simp [hcb, hcab]
  · have hcab : ¬ (a * b).Coprime m := fun h => hca (Nat.coprime_mul_iff_left.mp h).1
    simp [hca, hcab]

private lemma mobiusDivId_isMultiplicative : mobiusDivId.IsMultiplicative := by
  refine ⟨by simp [mobiusDivId], ?_⟩
  intro a b hcop
  by_cases ha : a = 0
  · subst ha; simp [mobiusDivId]
  by_cases hb : b = 0
  · subst hb; simp [mobiusDivId]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [mobiusDivId, ArithmeticFunction.coe_mk, ite_eq_right ha, ite_eq_right hb, ite_eq_right hab]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  push_cast
  ring

private lemma mobiusDivId_prime_pow (p k : ℕ) (hp : p.Prime) :
    mobiusDivId (p ^ k) =
      if k = 0 then 1 else if k = 1 then -((p : ℝ)⁻¹) else 0 := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [mobiusDivId, ArithmeticFunction.coe_mk, ite_eq_right hne]
  rcases k with _ | _ | k
  · simp
  · simp [ArithmeticFunction.moebius_apply_prime hp, div_eq_mul_inv]
  · have hge : 2 ≤ k + 2 := by omega
    have hmu : μ (p ^ (k + 2)) = 0 := by
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
      intro hsq
      have hdvd : p * p ∣ p ^ (k + 2) := by
        rw [← sq]
        exact pow_dvd_pow p hge
      exact hp.not_isUnit (hsq p hdvd)
    simp [hmu]

private lemma conv_on_prime_pow (m p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (mobiusTotientKernel m * mobiusDivId) (p ^ k) = coprimeMobiusDivTotient m (p ^ k) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
    mobiusTotientKernel m d * mobiusDivId e), Nat.divisors_prime_pow hp,
    Finset.sum_map, Function.Embedding.coeFn_mk]
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hterm : ∀ i ∈ Finset.range (k + 1),
      mobiusTotientKernel m (p ^ i) * mobiusDivId (p ^ k / p ^ i) =
        mobiusTotientKernel m (p ^ i) * mobiusDivId (p ^ (k - i)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div hik hp.pos]
  rw [Finset.sum_congr rfl hterm]
  have hcollapse :
      ∑ i ∈ Finset.range (k + 1), mobiusTotientKernel m (p ^ i) * mobiusDivId (p ^ (k - i)) =
        mobiusTotientKernel m (p ^ k) - mobiusTotientKernel m (p ^ (k - 1)) * (p : ℝ)⁻¹ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest :
        ∑ i ∈ Finset.range r,
          mobiusTotientKernel m (p ^ i) * mobiusDivId (p ^ (r + 1 - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hge2 : r + 1 - i ≠ 0 ∧ r + 1 - i ≠ 1 := by omega
      rw [mobiusDivId_prime_pow p (r + 1 - i) hp, ite_eq_right hge2.1, ite_eq_right hge2.2, mul_zero]
    rw [hrest, zero_add]
    have h1 : r + 1 - r = 1 := by omega
    have h0 : r + 1 - (r + 1) = 0 := by omega
    have hr1 : r.succ - 1 = r := by omega
    rw [h1, h0, hr1, mobiusDivId_prime_pow p 1 hp, mobiusDivId_prime_pow p 0 hp]
    simp only [Nat.succ_eq_add_one, one_ne_zero, ↓reduceIte, mul_one]
    ring
  rw [hcollapse]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · -- k = 1
    rw [mobiusTotientKernel_prime_pow m p 1 hp (by omega)]
    simp only [pow_one, Nat.sub_self, pow_zero, mobiusTotientKernel_one, one_mul]
    have hne : p ≠ 0 := hp.ne_zero
    simp only [coprimeMobiusDivTotient, ArithmeticFunction.coe_mk, ite_eq_right hne]
    by_cases hpm : p ∣ m
    · have hncop : ¬ p.Coprime m := fun hc => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
      simp only [ite_eq_left hpm, ite_eq_right hncop]
      ring
    · have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
      simp only [ite_eq_right hpm, ite_eq_left hcop, ArithmeticFunction.moebius_apply_prime hp,
        Nat.totient_prime hp]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      rw [hcast]
      field_simp [hp0, hpm1]
      ring
  · -- k ≥ 2
    have hk1 : 0 < k - 1 := by omega
    rw [mobiusTotientKernel_prime_pow m p k hp hk,
      mobiusTotientKernel_prime_pow m p (k - 1) hp hk1]
    have hpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hmu0 : μ (p ^ k) = 0 := by
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
      intro hsq
      have hdvd : p * p ∣ p ^ k := by
        rw [← sq]
        exact pow_dvd_pow p hk2
      exact hp.not_isUnit (hsq p hdvd)
    simp only [coprimeMobiusDivTotient, ArithmeticFunction.coe_mk, ite_eq_right hne, hmu0, Int.cast_zero,
      zero_div, ite_self]
    by_cases hpm : p ∣ m
    · simp only [ite_eq_left hpm, hpow]
      field_simp [hp0]
      ring
    · simp only [ite_eq_right hpm, hpow]
      field_simp [hp0, hpm1]
      ring

/-- **Exact Dirichlet convolution factorization of `1_{(n, m) = 1} μ(n) / φ(n)`.**
In `ArithmeticFunction ℝ`, `coprimeMobiusDivTotient m = mobiusTotientKernel m * mobiusDivId`. -/
theorem coprimeMobiusDivTotient_eq_mul (m : ℕ) :
    coprimeMobiusDivTotient m = mobiusTotientKernel m * mobiusDivId := by
  have hm1 : (coprimeMobiusDivTotient m).IsMultiplicative :=
    coprimeMobiusDivTotient_isMultiplicative m
  have hm2 : (mobiusTotientKernel m * mobiusDivId).IsMultiplicative :=
    (mobiusTotientKernel_isMultiplicative m).mul mobiusDivId_isMultiplicative
  exact ((ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hm1 _ hm2).2 fun p k hp => by
    rcases k with _ | k
    · simp [hm1.map_one, hm2.map_one]
    · exact (conv_on_prime_pow m p (k + 1) hp (Nat.succ_pos k)).symm)

/-- **Pointwise divisor-sum form of the Möbius–totient Dirichlet convolution.**
For every `n ≥ 1` and `m : ℕ`,
`(if n.Coprime m then μ(n) / φ(n) else 0) = ∑ d ∈ n.divisors, h_m(d) * (μ(n / d) / (n / d))`. -/
theorem coprime_mobius_div_totient_eq_sum_divisors (m n : ℕ) (hn : 0 < n) :
    (if n.Coprime m then (μ n : ℝ) / (Nat.totient n : ℝ) else 0) =
      ∑ d ∈ n.divisors, mobiusTotientKernel m d * ((μ (n / d) : ℝ) / ((n / d : ℕ) : ℝ)) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (coprimeMobiusDivTotient_eq_mul m)
  simp only [coprimeMobiusDivTotient, ArithmeticFunction.coe_mk, ite_eq_right hn.ne'] at h
  rw [h, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
    mobiusTotientKernel m d * mobiusDivId e)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_mem_divisors hd)
  simp [mobiusDivId, hqpos.ne']

/-- Pointwise absolute bound on prime powers: `|h_m(p ^ j)| ≤ p ^ (-j)` for every prime `p`
and `j ≥ 1`. -/
theorem abs_mobiusTotientKernel_prime_pow_le (m p j : ℕ) (hp : p.Prime) (hj : 0 < j) :
    |mobiusTotientKernel m (p ^ j)| ≤ ((p : ℝ) ^ j)⁻¹ := by
  rw [mobiusTotientKernel_prime_pow m p j hp hj]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  have hpm1_ge : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  split_ifs with hpm
  · rw [abs_of_nonneg (inv_nonneg.mpr hp_pos.le)]
  · rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg (by linarith) hp_pos.le))]
    exact inv_anti₀ hp_pos (le_mul_of_one_le_left hp_pos.le hpm1_ge)

/-- Exact finite local Euler partial sum at a prime `p ∣ m`:
`1 + ∑_{j=1}^K h_m(p ^ j) = (p - p ^ (-K)) / (p - 1)`. -/
theorem mobiusTotientKernel_prime_power_partial_sum_dvd
    (m p K : ℕ) (hp : p.Prime) (hpm : p ∣ m) :
    (∑ j ∈ Finset.range (K + 1), mobiusTotientKernel m (p ^ j)) =
      ((p : ℝ) - ((p : ℝ) ^ K)⁻¹) / ((p : ℝ) - 1) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1mp : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
  have hinv1 : (p : ℝ)⁻¹ - 1 ≠ 0 := ne_of_lt (sub_neg.mpr (inv_lt_one_of_one_lt₀ hpR))
  have hgeom :
      (∑ j ∈ Finset.range (K + 1), mobiusTotientKernel m (p ^ j)) =
        ∑ j ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases j with _ | j
    · simp [mobiusTotientKernel_one]
    · rw [mobiusTotientKernel_prime_pow m p (j + 1) hp (Nat.succ_pos j), ite_eq_left hpm, inv_pow]
  rw [hgeom, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hpR)), inv_pow]
  field_simp [hp0, hpm1, h1mp, hinv1]
  ring

/-- Exact finite local Euler partial sum at a prime `¬ p ∣ m`:
`1 + ∑_{j=1}^K h_m(p ^ j) = 1 - (1 - p ^ (-K)) / (p - 1) ^ 2`. -/
theorem mobiusTotientKernel_prime_power_partial_sum_not_dvd
    (m p K : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) :
    (∑ j ∈ Finset.range (K + 1), mobiusTotientKernel m (p ^ j)) =
      1 - (1 - ((p : ℝ) ^ K)⁻¹) / ((p : ℝ) - 1) ^ 2 := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1mp : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
  have hinv1 : (p : ℝ)⁻¹ - 1 ≠ 0 := ne_of_lt (sub_neg.mpr (inv_lt_one_of_one_lt₀ hpR))
  rw [Finset.sum_range_succ', pow_zero, mobiusTotientKernel_one]
  have htail :
      (∑ j ∈ Finset.range K, mobiusTotientKernel m (p ^ (j + 1))) =
        -(((p : ℝ) - 1) * (p : ℝ))⁻¹ * ∑ j ∈ Finset.range K, ((p : ℝ)⁻¹) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mobiusTotientKernel_prime_pow m p (j + 1) hp (Nat.succ_pos j), ite_eq_right hpm, pow_succ',
      inv_pow]
    field_simp [hp0, hpm1]
  rw [htail, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hpR)), inv_pow]
  field_simp [hp0, hpm1, h1mp, hinv1]
  ring

/-- Local Euler factor series at a prime `p ∣ m` sums to `p / (p - 1)`. -/
theorem mobiusTotientKernel_prime_power_hasSum_dvd
    (m p : ℕ) (hp : p.Prime) (hpm : p ∣ m) :
    HasSum (fun j : ℕ => mobiusTotientKernel m (p ^ j)) ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpR
  have hgeom := hasSum_geometric_of_lt_one (by positivity) hinv_lt
  have hval : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hpm1]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun j => ?_
  rcases j with _ | j
  · simp [mobiusTotientKernel_one]
  · rw [mobiusTotientKernel_prime_pow m p (j + 1) hp (Nat.succ_pos j), ite_eq_left hpm, inv_pow]

/-- Local Euler factor series at a prime `¬ p ∣ m` sums to `1 - 1 / (p - 1) ^ 2`. -/
theorem mobiusTotientKernel_prime_power_hasSum_not_dvd
    (m p : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) :
    HasSum (fun j : ℕ => mobiusTotientKernel m (p ^ j)) (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpR
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hinv_lt).mul_left
    (-(((p : ℝ) - 1) * (p : ℝ))⁻¹)
  have htail :
      HasSum (fun j : ℕ => mobiusTotientKernel m (p ^ (j + 1))) (-(1 / ((p : ℝ) - 1) ^ 2)) := by
    have hval : -(((p : ℝ) - 1) * (p : ℝ))⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = -(1 / ((p : ℝ) - 1) ^ 2) := by
      field_simp [hp0, hpm1]
    rw [hval] at hgeom
    refine hgeom.congr_fun fun j => ?_
    rw [mobiusTotientKernel_prime_pow m p (j + 1) hp (Nat.succ_pos j), ite_eq_right hpm, pow_succ',
      inv_pow]
    field_simp [hp0, hpm1]
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one, mobiusTotientKernel_one] using htail

/-- **Smooth–rough divisor-sum decoupling.**
If `a, b : ℕ` are coprime (`a ≠ 0`, `b ≠ 0`) and every prime divisor of `b` strictly exceeds
the truncation cutoff `Y`, then the truncated divisor sum `∑_{d ∣ a * b, d ≤ Y} v(d)` depends
only on the smooth part `a`. -/
theorem smooth_rough_divisor_sum_eq_left
    {R : Type*} [AddCommMonoid R]
    (a b Y : ℕ) (hb : b ≠ 0) (hrough : ∀ p : ℕ, p.Prime → p ∣ b → Y < p) (v : ℕ → R) :
    (∑ d ∈ (a * b).divisors.filter (· ≤ Y), v d) =
      ∑ d ∈ a.divisors.filter (· ≤ Y), v d := by
  by_cases ha : a = 0
  · subst ha; simp
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, _⟩, hdY⟩
    refine ⟨⟨?_, ha⟩, hdY⟩
    have hcop : d.Coprime b := by
      refine Nat.coprime_of_dvd fun p hp hpd hpb => ?_
      have hle : p ≤ d := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb))) hpd
      have hgt : Y < p := hrough p hp hpb
      omega
    exact hcop.dvd_of_dvd_mul_right hdvd
  · rintro ⟨⟨hdvd, _⟩, hdY⟩
    exact ⟨⟨dvd_mul_of_dvd_left hdvd b, mul_ne_zero ha hb⟩, hdY⟩

end GoldbachCircleToolkit.MobiusTotientConvolution
