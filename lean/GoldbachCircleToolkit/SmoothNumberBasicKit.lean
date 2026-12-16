/-
Smooth numbers, squarefree products and divisor-tuple sums: elementary facts (pure Mathlib).

This module collects the short facts about natural numbers whose prime factors lie in a
small set, and about multiplicative functions on them, that the upstream task files each
re-prove:

* `smooth_sum_le_euler_product`: a nonnegative sum over a finite set of `N`-smooth numbers,
  for a function that is multiplicative on coprime pairs and has summable local prime-power
  series, is at most the finite Euler product over the primes below `N`;
* `squarefree_prod_distinct_primes`: the product of a finite family of pairwise distinct
  primes is squarefree, and its prime factors are exactly the members of the family;
* `divisorTupleCount`, the ordered `k`-tuple divisor count written as the `k`-th Dirichlet
  power of `zeta`, with its value on squarefree numbers (`divisorTupleCount_squarefree`) and
  its summatory bounds `divisorTuple_harmonic_le`, `divisorTuple_sum_le`,
  `divisorTuple_sum_le_log`;
* `sum_squarefree_pow_le`: on a finite set of squarefree numbers below `N`, the sum of
  `k ^ (number of prime factors)` is at most `N * (1 + log N) ^ k`.

The truncated harmonic convolution bound behind the summatory estimate is not repeated here:
the module takes `GoldbachCircleToolkit.DivisorHyperbola.harmonic_convolution_le` from the
divisor hyperbola kit.

Mathematical source: classical elementary number theory.  The statements and proofs marked
upstream in the docstrings are adapted from `CGandGameEngineLearner/goldbach-proofs` at commit
`1e0dc60e` (Apache-2.0), from `lean/Conjectures/Goldbach/CentralPositiveDensity.lean`, whose
header says, verbatim:

The finite Goldbach Selberg sieve and smooth-number Euler product bounds below are adapted
from OpenAI, openai/math (Apache License 2.0), revision 3344da59991ed94f9ba711217b29c1d760badfa6.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
The modules are combined for verification with the pinned toolchain. The cutoff and denominator estimates are derived here.

and from `lean/Conjectures/Goldbach/ChowlaHadicBadStateRemoval.lean`, which carries no licence
notice.  `docs/attribution.d/SmoothNumberBasicKit.md` records which statements and proofs are
upstream's and which are new.
-/
import Mathlib
import GoldbachCircleToolkit.DivisorHyperbolaKit

namespace GoldbachCircleToolkit.SmoothNumberBasic

open scoped BigOperators
open Finset ArithmeticFunction

/-! ### Products of pairwise distinct primes -/

/-- A prime dividing a finite product of natural numbers divides one of the factors. -/
private theorem prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact (hp.not_dvd_one hdvd).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hid⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

/-- The product of a finite family of pairwise distinct primes is squarefree, and its set
of prime factors is exactly the image of the family.  Upstream statement and proof
(`Goldbach/ChowlaHadicBadStateRemoval.lean`, line 121, there a private lemma).  For the
identity family the first half is `MajorArcGRH.squarefree_prod_primes`, in the conditional
`TwistedPrimeSumGRH` tree; the second half, and a general family `f`, are not there. -/
theorem squarefree_prod_distinct_primes {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hprime : ∀ i ∈ s, (f i).Prime) (hinj : Set.InjOn f (s : Set ι)) :
    Squarefree (∏ i ∈ s, f i) ∧
      (∏ i ∈ s, f i).primeFactors = s.image f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hpa : (f a).Prime := hprime a (Finset.mem_insert_self a s)
    have hps : ∀ i ∈ s, (f i).Prime := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinjs : Set.InjOn f (s : Set ι) :=
      hinj.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    obtain ⟨hsq_s, hpf_s⟩ := ih hps hinjs
    have hprod_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos fun i hi => (hps i hi).pos
    have hnotdvd : ¬ f a ∣ ∏ i ∈ s, f i := by
      intro hdvd
      obtain ⟨i, hi, hid⟩ := prime_dvd_finset_prod hpa hdvd
      have heq : f a = f i := (Nat.prime_dvd_prime_iff_eq hpa (hps i hi)).mp hid
      exact ha ((hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) heq) ▸ hi)
    have hcop : Nat.Coprime (f a) (∏ i ∈ s, f i) := hpa.coprime_iff_not_dvd.mpr hnotdvd
    rw [Finset.prod_insert ha, Finset.image_insert]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree, hsq_s⟩, ?_⟩
    rw [Nat.primeFactors_mul hpa.ne_zero hprod_pos.ne', hpa.primeFactors, hpf_s]
    ext x; simp

/-! ### The finite Euler product over smooth numbers -/

/-- A finite nonnegative sum over smooth numbers is bounded by the finite Euler product.
Only the local prime-power series need to be summable.  Upstream statement and proof
(`Goldbach/CentralPositiveDensity.lean`, line 1751); the work is done by
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum`.  For the weight
`n ↦ n ^ (-σ)` the right side is evaluated in
`GoldbachCircleToolkit.LargeValuesRankinSieve.smooth_rpow_inv_sum_le_euler_prod`; here the
local series are only assumed summable. -/
theorem smooth_sum_le_euler_product
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, f n) ≤ ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := by
  classical
  obtain ⟨_, hprod⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum N
  calc
    (∑ n ∈ s, f n) = ∑ n ∈ s.subtype (fun n => n ∈ N.smoothNumbers), f n :=
      (Finset.sum_subtype_of_mem f hs).symm
    _ ≤ ∑' n : N.smoothNumbers, f n :=
      hprod.summable.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := hprod.tsum_eq

/-! ### Divisor-tuple counts -/

/-- Ordered positive factor tuples, expressed as the `k`-th Dirichlet power of `zeta`:
`divisorTupleCount k n` counts the `k`-tuples of positive integers with product `n`.
Upstream definition (`Goldbach/CentralPositiveDensity.lean`, line 642). -/
def divisorTupleCount (k n : ℕ) : ℕ :=
  (ArithmeticFunction.zeta ^ k) n

/-- The harmonic sum of `zeta` below `N` is the harmonic number `H_N`. -/
private theorem zeta_harmonic_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ) / n) =
      (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hn0]

/-- The harmonic sum over ordered `k`-factor tuples has at most the expected
`k` logarithmic factors.  Upstream statement and proof
(`Goldbach/CentralPositiveDensity.lean`, line 712); the convolution step is
`GoldbachCircleToolkit.DivisorHyperbola.harmonic_convolution_le`.  The general Abel
summation lemma
`GoldbachCircleToolkit.RamanujanModelTransfer.sum_le_harmonic_of_weighted_prefix` passes from
a linear bound to a harmonic one; this is the concrete bound for `zeta ^ k`, proved by
induction on `k` instead. -/
theorem divisorTuple_harmonic_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n) ≤
      (harmonic N : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [divisorTupleCount, pow_zero, ArithmeticFunction.one_apply]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp [this]
  | succ k ih =>
    have h := GoldbachCircleToolkit.DivisorHyperbola.harmonic_convolution_le
      (ArithmeticFunction.zeta ^ k) ArithmeticFunction.zeta N
    rw [zeta_harmonic_sum] at h
    calc
      _ ≤ (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n) *
          (harmonic N : ℝ) := by
        simpa [divisorTupleCount, pow_succ] using h
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by rw [harmonic, Rat.cast_sum]; positivity)
      _ = _ := (pow_succ _ _).symm

/-- A uniform summatory bound, with one harmless extra logarithmic factor.
It holds also at `N = 0` and requires no squarefreeness restriction.  Upstream statement and
proof (`Goldbach/CentralPositiveDensity.lean`, line 736).  Compared with
`GoldbachCircleToolkit.RamanujanModelTransfer.sum_le_harmonic_of_weighted_prefix`, the
hypothesis is dropped by evaluating the weight at `N` rather than by Abel summation. -/
theorem divisorTuple_sum_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ)) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ k := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * ((divisorTupleCount k n : ℝ) / n) := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      rw [← mul_div_assoc, le_div_iff₀ hn0]
      nlinarith [show (0 : ℝ) ≤ (divisorTupleCount k n : ℝ) by positivity]
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (divisorTuple_harmonic_le k N) (by positivity)

/-- At a prime, there are exactly `k` ordered `k`-factor tuples. -/
private theorem divisorTupleCount_prime (k p : ℕ) (hp : p.Prime) :
    divisorTupleCount k p = k := by
  induction k with
  | zero => simp [divisorTupleCount, hp.ne_one]
  | succ k ih =>
    have h1 : (ArithmeticFunction.zeta ^ k) 1 = 1 := isMultiplicative_zeta.pow.1
    change (ArithmeticFunction.zeta ^ (k + 1)) p = k + 1
    rw [pow_succ, mul_zeta_apply, hp.divisors]
    change (ArithmeticFunction.zeta ^ k) p = k at ih
    simp [hp.ne_one.symm, h1, ih, Nat.add_comm]

/-- A squarefree number has one independent choice among `k` tuple positions
for every prime factor.  Upstream statement and proof
(`Goldbach/CentralPositiveDensity.lean`, line 766).  For `k = 2` this is
`GoldbachCircleToolkit.SelbergApp.card_divisors_of_squarefree`, since `zeta * zeta` counts
the divisors. -/
theorem divisorTupleCount_squarefree (k n : ℕ) (hn : Squarefree n) :
    divisorTupleCount k n = k ^ n.primeFactors.card := by
  have hmult := (isMultiplicative_zeta.pow (k := k)).prod_primeFactors hn
  change (ArithmeticFunction.zeta ^ k) n = _
  rw [← hmult]
  calc
    _ = ∏ p ∈ n.primeFactors, k := by
      apply prod_congr rfl
      intro p hp
      exact divisorTupleCount_prime k p (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

/-- Explicit elementary logarithmic summatory majorant.  Upstream statement and proof
(`Goldbach/CentralPositiveDensity.lean`, line 780).  The last step is Mathlib's
`harmonic_le_one_add_log`; `GoldbachCircleToolkit.harmonic_sum_le_one_add_log` is the same
bound over `Icc 1 N`.  For `k = 1`,
`GoldbachCircleToolkit.IntervalMultiplicativeEnergy.sum_card_divisors_le` is this bound for
the divisor count, with `N + 1` in place of `N`. -/
theorem divisorTuple_sum_le_log (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ)) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  refine (divisorTuple_sum_le k N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by rw [harmonic, Rat.cast_sum]; positivity)
    (harmonic_le_one_add_log N) k

/-- A finite squarefree support has a power-of-prime-count sum bounded by an elementary
divisor-tuple sum.  Upstream statement and proof
(`Goldbach/CentralPositiveDensity.lean`, line 790): `divisorTuple_sum_le_log` read on
squarefree numbers through `divisorTupleCount_squarefree`. -/
theorem sum_squarefree_pow_le (S : Finset ℕ) (k N : ℕ)
    (hS : ∀ n ∈ S, Squarefree n) (hSN : S ⊆ Icc 1 N) :
    (∑ n ∈ S, (k : ℝ) ^ n.primeFactors.card) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  calc
    _ = ∑ n ∈ S, (divisorTupleCount k n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      rw [divisorTupleCount_squarefree k n (hS n hn), Nat.cast_pow]
    _ ≤ ∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSN (by intros; positivity)
    _ ≤ _ := divisorTuple_sum_le_log k N

end GoldbachCircleToolkit.SmoothNumberBasic
