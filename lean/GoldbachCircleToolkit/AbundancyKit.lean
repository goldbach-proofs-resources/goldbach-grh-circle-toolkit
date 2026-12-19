/-
General abundancy-index toolkit (pure Mathlib).

The abundancy index of a natural number is the rational number `abundancy(n) = σ(n)/n`,
where `σ` is the divisor sum `SigmaKit.sumDivisors`.  It measures how far `n` is from being
perfect: `abundancy(n) = 2` for perfect numbers, `> 2` for abundant numbers and `< 2` for
deficient numbers.  Nothing here is specialised to a particular application: the statements
hold for arbitrary natural numbers.

Main results:
* `abundancy`: the definition `σ(n)/n` as a rational number (total on `ℕ`, with
  `abundancy 0 = 0` by the convention `x / 0 = 0` on `ℚ`);
* `abundancy_eq_abundancyIndex`: the definition agrees with Mathlib's
  `Nat.abundancyIndex`, so all Mathlib facts about that function are available;
* `abundancy_nonneg` / `abundancy_pos`: nonnegativity, and positivity for `n > 0`;
* `perfect_iff_abundancy_eq_two`, `abundant_iff_two_lt_abundancy` and
  `deficient_iff_abundancy_lt_two`: the three classical classifications of `n` recast as
  statements about the abundancy index;
* `abundancy_le_of_dvd` / `abundancy_le_mul_left`: divisibility monotonicity;
* `abundancy_mul_coprime`: `σ` is multiplicative on coprime arguments, hence so is `σ/n`;
* `abundancy_prime_pow`: the closed form for the abundancy index of a prime power, via the
  geometric sum `σ(p^e) = (p^(e+1) - 1)/(p - 1)`.

Mathematical source: classical elementary number theory (multiplicativity of the divisor
sum, the geometric-sum formula for the divisor sum of a prime power, and the classical
equivalence between perfect/abundant/deficient numbers and their abundancy index).  No
external axiom is used.

Attribution: an independent formalization written for this repository, built on the in-repo
`GoldbachCircleToolkit.SigmaKit` (`sumDivisors`) and on Mathlib's `Nat.abundancyIndex` and
`Nat.Abundant` / `Nat.Deficient` / `Nat.Perfect` definitions.  Those Mathlib definitions are
not redefined here; this module only bridges them to the rational abundancy index and adds
the multiplicativity and prime-power closed-form API listed above.  No third-party source is
copied wholesale.  Full attribution lives in `docs/attribution.d/AbundancyKit.md`.
-/
import Mathlib
import GoldbachCircleToolkit.SigmaKit

namespace GoldbachCircleToolkit.AbundancyKit

open scoped BigOperators

/-- The abundancy index `σ(n)/n` of a natural number, as a rational number.  The divisor sum
`σ` is `GoldbachCircleToolkit.SigmaKit.sumDivisors`; the value at `n = 0` is `0` by the
convention `x / 0 = 0` on `ℚ`. -/
def abundancy (n : ℕ) : ℚ := (SigmaKit.sumDivisors n : ℚ) / (n : ℚ)

/-- The abundancy index is Mathlib's `Nat.abundancyIndex`. -/
lemma abundancy_eq_abundancyIndex (n : ℕ) : abundancy n = n.abundancyIndex := by
  rw [abundancy, Nat.abundancyIndex, SigmaKit.sumDivisors]

/-- The abundancy index is nonnegative. -/
lemma abundancy_nonneg (n : ℕ) : 0 ≤ abundancy n := by
  rw [abundancy]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For `n > 0` the abundancy index is positive: the divisor `1` makes `σ(n) ≥ 1`. -/
lemma abundancy_pos {n : ℕ} (hn : 0 < n) : 0 < abundancy n := by
  have h1 : (1 : ℚ) ≤ (SigmaKit.sumDivisors n : ℚ) := by
    exact_mod_cast SigmaKit.one_le_sumDivisors hn
  have hn' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [abundancy]
  exact div_pos (lt_of_lt_of_le zero_lt_one h1) hn'

/-- A positive natural number is perfect iff its abundancy index equals `2`. -/
lemma perfect_iff_abundancy_eq_two {n : ℕ} (hn : 0 < n) :
    Nat.Perfect n ↔ abundancy n = 2 := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn, abundancy, SigmaKit.sumDivisors,
    div_eq_iff hnq]
  constructor
  · intro h
    rw [h]
    push_cast
    ring
  · intro h
    exact_mod_cast h

/-- A natural number is abundant iff its abundancy index exceeds `2`. -/
lemma abundant_iff_two_lt_abundancy (n : ℕ) : Nat.Abundant n ↔ 2 < abundancy n := by
  rw [abundancy_eq_abundancyIndex]
  exact Nat.abundant_iff_two_lt_abundancyIndex

/-- A positive natural number is deficient iff its abundancy index is below `2`. -/
lemma deficient_iff_abundancy_lt_two {n : ℕ} (hn : 0 < n) :
    Nat.Deficient n ↔ abundancy n < 2 := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [Nat.Deficient, abundancy, SigmaKit.sumDivisors,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, div_lt_iff₀ hnq, Nat.cast_add]
  constructor
  · intro h
    have h' : ((∑ i ∈ n.properDivisors, i : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast h
    linarith
  · intro h
    have h' : ((∑ i ∈ n.properDivisors, i : ℕ) : ℚ) < (n : ℚ) := by linarith
    exact_mod_cast h'

/-- Divisibility is monotone for the abundancy index: if `m ∣ n` and `n ≠ 0`, then
`abundancy(m) ≤ abundancy(n)`. -/
lemma abundancy_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) :
    abundancy m ≤ abundancy n := by
  rw [abundancy_eq_abundancyIndex, abundancy_eq_abundancyIndex]
  exact Nat.abundancyIndex_le_of_dvd hn hd

/-- Multiplying by a nonzero factor does not decrease the abundancy index. -/
lemma abundancy_le_mul_left {m n : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    abundancy n ≤ abundancy (m * n) :=
  abundancy_le_of_dvd (mul_ne_zero hm hn) (Nat.dvd_mul_left n m)

/-- The abundancy index is multiplicative on coprime arguments:
`abundancy(m * n) = abundancy(m) * abundancy(n)` for `m.Coprime n`. -/
lemma abundancy_mul_coprime {m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0) :
    abundancy (m * n) = abundancy m * abundancy n := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [abundancy, abundancy, abundancy, SigmaKit.sumDivisors_mul_coprime hmn]
  push_cast
  field_simp

/-- The abundancy index of a prime power, in closed form:
`abundancy(p^e) = ((p^(e+1) - 1)/(p - 1)) / p^e`. -/
lemma abundancy_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abundancy (p ^ e) =
      (((p ^ (e + 1) - 1) / (p - 1) : ℕ) : ℚ) / (p ^ e : ℚ) := by
  rw [abundancy, SigmaKit.sumDivisors, Nat.sum_divisors_prime_pow (f := fun i : ℕ => i) hp,
    Nat.geomSum_eq hp.two_le (e + 1), ← Nat.cast_pow]

end GoldbachCircleToolkit.AbundancyKit
