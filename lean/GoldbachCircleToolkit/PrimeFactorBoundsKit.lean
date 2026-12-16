import Mathlib

/-!
# Elementary bounds on prime factors and divisors

SPDX-License-Identifier: Apache-2.0

Five elementary upper bounds that many upstream task files re-prove locally.

* `GoldbachCircleToolkit.PrimeFactorBounds.two_pow_card_le`: `2 ^ ω d ≤ d` for `d ≠ 0`.
* `GoldbachCircleToolkit.PrimeFactorBounds.log2_le_four_log`: `Nat.log 2 (n + 2) ≤ 4 * log n`
  for `2 ≤ n`.
* `GoldbachCircleToolkit.PrimeFactorBounds.sum_log_primeFactors_le`: `∑_{p ∣ q} log p ≤ log q`.
* `GoldbachCircleToolkit.PrimeFactorBounds.weighted_harmonic`: `∑_{p ≤ y} log p / p ≤ 2 * log y`
  for `1 ≤ y`.
* `GoldbachCircleToolkit.PrimeFactorBounds.divisors_card_le_two_sqrt`: `d(q) ≤ 2 * √q`
  for `1 ≤ q`.

The comparison `Nat.log 2 X ≤ 2 * log X` is public as
`GoldbachCircleToolkit.RealProdSumBasic.nat_log_two_le` (pull request #771); here it is a
private step in the proof of `log2_le_four_log`.

Everything is proved from the product of the distinct prime factors, from counting the
multiples of a prime up to `y`, and from splitting the divisors of `q` at `√q`.  Nothing from
the prime number theorem or from Chebyshev's bounds is used.

The number of distinct prime factors of `q` is bounded more strongly, by `log q / log 2`, in
the conditional module `TwistedPrimeSumGRH.TwistedPrimeSumGRH`
(`TwistedGRHResidue.card_primeFactors_le`); that module depends on the upstream GRH package,
while the present module depends on the standard library only.

Attribution.  All five public statements, and the private step, are the statements of upstream task files of
`CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e5bc64dbdfb38f1774c72b0ea4f41ada8`, whose licence is Apache-2.0.  The licence notices
carried by those files are reproduced here:

  Original component Conjectures.Goldbach.KcOmegaSatheTarget.TypeIAux.
  Source SHA256 86a4e4fb864703e0864fdf0f237af9945c22a5be0353bd24033575de26ab96d7; Git blob 175cfd7d338d8b1d7415ab271d861981e51689f4.
  Original notices remain below; full upstream license accompanies provenance.

  Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
  Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
  revision b14ada53228d59e2661e74f85d35b9da774ed4db.
  Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
  revision af7eef3704114b0076e335a928102ff6200cab17.

  Part of the circle-method framework is adapted from goldbach-proofs #2489
  (xuanyou-li, 653f53ba55eea5e3ce3bd067ece0d7e30e37cba2) and #2468
  (3d9be84b446f4e30f46b52e1c83dc7e49e4535d9). The latter draws on
  openai/math GeometricCharacterBound (3344da59991ed94f9ba711217b29c1d760badfa6).
  Some arithmetic and character estimates draw on kimihiro64/bombieri-vinogradov
  (7a1748306e026825ed6a5555516cc2f28989b2ac). These sources are under Apache-2.0.

  Weighted prime sum from the Goldbach project, revision 5a7853e, adapted there from
  PrimeNumberTheoremAnd, IEANTN/Mertens.lean, c39a751132c88b6e8080b74c74023fd95b3d8be0 (Apache-2.0).
  The reciprocal sum and prime product arguments are excerpted from Sushaan Kandukoori,
  erdos-straus-lean, revision f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660 (Apache-2.0).

  SPDX-License-Identifier: Apache-2.0
  Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
  https://github.com/openai/math
  Source OAI.NumberTheory.Jacobsthal.Siegel.SumLogPrimeFactors

Which proofs are upstream's and which are rewritten, and which upstream files carry no
licence line of their own, is recorded in `docs/attribution.d/PrimeFactorBoundsKit.md`.
-/

open Finset
open scoped BigOperators

namespace GoldbachCircleToolkit.PrimeFactorBounds

/-! ### The number of distinct prime factors -/

/-- The product of the distinct prime factors of a positive integer `d` is at least `2` to the
power of their number, so `2 ^ ω d ≤ d`.  Related results:
`GoldbachCircleToolkit.DIZeroFrequencyEps.two_pow_card_primeFactors_le_rpow_of_threshold` and
`GoldbachCircleToolkit.DIZeroFrequencyEps.exists_two_pow_card_primeFactors_le_rpow` bound the
real power `(2 : ℝ) ^ ω n` by a constant times `n ^ ε`, a statement of a different shape, proved
by splitting the prime factors at a threshold; with
`GoldbachCircleToolkit.SelbergApp.card_divisors_of_squarefree` the present bound gives
`d(M) ≤ M` for squarefree `M`. -/
theorem two_pow_card_le (d : ℕ) (hd : d ≠ 0) : 2 ^ d.primeFactors.card ≤ d := by
  calc 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ d.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp; exact (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)

/-- The real logarithm controls the base-two integer logarithm: `Nat.log 2 X ≤ 2 * log X`
for `1 ≤ X`, because `2 ^ Nat.log 2 X ≤ X` and `log 2 ≥ 1 / 2`.  Private: the same statement
is public as `GoldbachCircleToolkit.RealProdSumBasic.nat_log_two_le` (pull request #771), and
this copy only serves the proof of `log2_le_four_log`. -/
private theorem nat_log2_le_two_log {X : ℕ} (hX : 1 ≤ X) :
    (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h2pow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h2pow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left hlog2 hnonneg
  linarith

/-- `Nat.log 2 (n + 2) ≤ 4 * log n` for `2 ≤ n`: apply `nat_log2_le_two_log` at `n + 2` and use
`n + 2 ≤ n ^ 2`.  For comparisons among real logarithms see
`GoldbachCircleToolkit.ChebyshevKernelSieve.log_le_tangent` and `TwistedGRHResidue.log_ge_18`. -/
theorem log2_le_four_log (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have h1 := nat_log2_le_two_log (show 1 ≤ n + 2 by omega)
  push_cast at h1
  have hx : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : ((n : ℝ) + 2) ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have hlog := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) hsq
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- The logarithm of `q` is at least the sum of the logarithms of its distinct prime factors,
because their product divides `q`.  The companion bound on their number,
`TwistedGRHResidue.card_primeFactors_le` (`ω q ≤ log q / log 2`), lives in the conditional module
`TwistedPrimeSumGRH.TwistedPrimeSumGRH`. -/
theorem sum_log_primeFactors_le (q : ℕ) :
    ∑ p ∈ q.primeFactors, Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hp : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  rw [← Real.log_prod (fun p hp' => (hp p hp').ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)

/-- The weighted prime harmonic sum up to `y` is at most `2 * log y` for `1 ≤ y`: count the
multiples of each prime `p ≤ y` among `1, …, y` and bound each row by `sum_log_primeFactors_le`.
This is the elementary weak form of Mertens' second theorem with the constant `2`.  For the
unweighted harmonic sum see `GoldbachCircleToolkit.harmonic_sum_le_one_add_log` and
`GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_inv_Ico_le_log`.
`GoldbachCircleToolkit.MertensElementary.sum_log_prime_div_le` (pull request #767) bounds the
same prime sum by `log x + log 4 + 4`, through Chebyshev's bound on `ψ`; the present constant
`2` is smaller and the proof counts multiples only. -/
theorem weighted_harmonic (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (y : ℝ) := by
  classical
  have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  -- The total mass, obtained by counting multiples of each prime.
  have hmass : (∑ p ∈ y.primesLE, ((y / p : ℕ) : ℝ) * Real.log (p : ℝ))
      ≤ (y : ℝ) * Real.log (y : ℝ) := by
    have hrow : ∀ k ∈ Finset.Ioc 0 y,
        (∑ p ∈ y.primesLE, if p ∣ k then Real.log (p : ℝ) else 0) ≤ Real.log (y : ℝ) := by
      intro k hk
      obtain ⟨hkpos, hky⟩ := Finset.mem_Ioc.mp hk
      rw [← Finset.sum_filter]
      have heq : (y.primesLE.filter (fun p => p ∣ k)) = k.primeFactors := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
        exact ⟨fun h => ⟨h.1.2, h.2, hkpos.ne'⟩,
          fun h => ⟨⟨(Nat.le_of_dvd hkpos h.2.1).trans hky, h.1⟩, h.2.1⟩⟩
      rw [heq]
      exact (sum_log_primeFactors_le k).trans
        (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hky))
    calc (∑ p ∈ y.primesLE, ((y / p : ℕ) : ℝ) * Real.log (p : ℝ))
        = ∑ p ∈ y.primesLE, ∑ k ∈ Finset.Ioc 0 y, if p ∣ k then Real.log (p : ℝ) else 0 := by
          refine sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      _ = ∑ k ∈ Finset.Ioc 0 y, ∑ p ∈ y.primesLE, if p ∣ k then Real.log (p : ℝ) else 0 :=
        Finset.sum_comm
      _ ≤ ∑ _k ∈ Finset.Ioc 0 y, Real.log (y : ℝ) := sum_le_sum fun k hk => hrow k hk
      _ = (y : ℝ) * Real.log (y : ℝ) := by simp [Nat.card_Ioc]
  -- Term by term, `y` is at most `2 * (y / p) * p`.
  apply (le_of_mul_le_mul_left (a := (y : ℝ)) ?_ hyR)
  calc ((y : ℝ) * ∑ p ∈ y.primesLE, Real.log (p : ℝ) / (p : ℝ))
      = ∑ p ∈ y.primesLE, (y : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ y.primesLE, 2 * (((y / p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hpy, hprime⟩ := Nat.mem_primesLE.mp hp
        have hpR0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
        have hplog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
        have hd : 1 ≤ y / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa using hpy)
        have hdiv : y ≤ 2 * ((y / p) * p) := by
          have h1 : (y / p) * p + y % p = y := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod y p
          have h2 : y % p < p := Nat.mod_lt y hprime.pos
          have h3 : p ≤ (y / p) * p := by
            simpa using Nat.mul_le_mul hd (le_refl p)
          linarith
        have hrR : (y : ℝ) ≤ 2 * (((y / p : ℕ) : ℝ) * (p : ℝ)) := by exact_mod_cast hdiv
        rw [← mul_div_assoc, div_le_iff₀ hpR0]
        calc ((y : ℝ) * Real.log (p : ℝ))
            ≤ (2 * (((y / p : ℕ) : ℝ) * (p : ℝ))) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hrR hplog
          _ = 2 * (((y / p : ℕ) : ℝ) * Real.log (p : ℝ)) * (p : ℝ) := by ring
    _ = 2 * (∑ p ∈ y.primesLE, ((y / p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ((y : ℝ) * Real.log (y : ℝ)) := mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ = (y : ℝ) * (2 * Real.log (y : ℝ)) := by ring

/-! ### The number of divisors -/

/-- The divisor function satisfies `d(q) ≤ 2 * √q` for `1 ≤ q`: every divisor is at most `√q`,
or is `q / e` for a divisor `e ≤ √q`.  Compare `GoldbachCircleToolkit.divisor_card_le_rpow`
(`d(n) ≤ C * n ^ ε`) and `GoldbachCircleToolkit.IntervalMultiplicativeEnergy.card_divisors_mul_le`
(`d(a * m) ≤ d(a) * d(m)`); neither gives the square-root bound. -/
theorem divisors_card_le_two_sqrt (q : ℕ) (hq : 1 ≤ q) :
    (q.divisors.card : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
  classical
  have hq0 : 0 < q := by omega
  have hsub : q.divisors ⊆
      Finset.Icc 1 q.sqrt ∪ (Finset.Icc 1 q.sqrt).image (fun d => q / d) := by
    intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdq, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq0
    by_cases hle : d ≤ q.sqrt
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd_pos, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q / d, ?_, Nat.div_div_self hdq hq0.ne'⟩)
      have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd_pos
      have hqd_le : q / d ≤ q.sqrt := by
        by_contra hgt
        have h1 : (q.sqrt + 1) * (q.sqrt + 1) ≤ d * (q / d) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h2 : d * (q / d) = q := Nat.mul_div_cancel' hdq
        have h3 : q < (q.sqrt + 1) * (q.sqrt + 1) := Nat.lt_succ_sqrt q
        omega
      exact Finset.mem_Icc.mpr ⟨hqd_pos, hqd_le⟩
  have hc : q.divisors.card ≤ 2 * q.sqrt := by
    calc q.divisors.card ≤ (Finset.Icc 1 q.sqrt ∪ (Finset.Icc 1 q.sqrt).image (fun d => q / d)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 q.sqrt).card + ((Finset.Icc 1 q.sqrt).image (fun d => q / d)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 q.sqrt).card + (Finset.Icc 1 q.sqrt).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * q.sqrt := by rw [Nat.card_Icc]; omega
  have hs_le : ((q.sqrt : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le q
  have hcR : ((q.divisors.card : ℕ) : ℝ) ≤ 2 * ((q.sqrt : ℕ) : ℝ) := by
    exact_mod_cast hc
  linarith

end GoldbachCircleToolkit.PrimeFactorBounds
