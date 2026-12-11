import GoldbachCircleToolkit.DIZeroFrequencyKit

set_option maxHeartbeats 1000000

/-!
# Uniform absorption of the zero-frequency factor

Printed p.257 of Deshouillers--Iwaniec, in the case `u = A`, states

  `|Σ_{δ₁} e(((m₁−m₂)/c) δ₁)| = |S_aa(0, m₁−m₂; c)| ≦ (m₁−m₂, c)`.

The coefficient-one bound for the formal sum `cuspKloostermanSum P A 0 n` is false at an
explicit cusp; that refutation lives in a separate shard, `DIZeroFrequencyPrintRefuteKit`,
which is not in the closure of this module.  Neither shard formalises the identification of
the formal sum with the printed `S_aa(0,n;c)`.  Upstream
`DIZeroFrequency.norm_cuspKloostermanSum_zero_le` proves the corrected estimate

  `‖cuspKloostermanSum P A 0 n‖ ≤ 2 ^ P.gcdWQ.primeFactors.card * (n.gcd P.modulusC)`.

The factor `2 ^ P.gcdWQ.primeFactors.card` depends on the cusp, so a constant that is uniform
in the cusp cannot simply treat it as a constant: the factor has to be paid for with an
explicit `c ^ ε` loss.  This module does not formalise that the factor is unbounded over the
cusps; it proves the uniform estimate below, which is the arithmetic input for that loss at a
fixed `ε > 0`:

  for every `ε > 0` there is `C > 0` with `2 ^ n.primeFactors.card ≤ C * n ^ ε` for
  every `n ≥ 1`,

and combines it with `DIZeroFrequency.gcdWQ_dvd_modulusC` to obtain the zero-frequency
bound with an explicit `c ^ ε` factor, where `C` depends on `ε` alone.

## Page / equation map

`p. NNN` always means the printed page.  The tag `not printed` marks a declaration that is
this module's own route to a printed `≪`, not a transcription of a printed line.

| Lean declaration | paper |
| :--- | :--- |
| `two_pow_card_primeFactors_le_rpow_of_threshold` | **not printed**: the threshold argument behind `2 ^ ω(n) ≪_ε n ^ ε` |
| `exists_two_pow_card_primeFactors_le_rpow` | **not printed**: `2 ^ ω(n) ≪_ε n ^ ε` for `n ≥ 1`, with the constant quantified before `n` |
| `norm_cuspKloostermanSum_zero_le_eps` | **not printed**: the zero-frequency line of printed p.257 with an explicit `c ^ ε` factor |
| `norm_cuspKloostermanSum_zero_le_eps_of_le` | **not printed**: the same bound with `c ^ ε` replaced by `N ^ ε` for `c ≤ N` |

## Relation to existing toolkit results

`GoldbachCircleToolkit.divisor_card_le_rpow`, declared in `ArithmeticDivisorConstantsKit`,
already gives `n.divisors.card ≤ C * n ^ δ` for every `δ > 0` and `n ≥ 1`, with the same
threshold shape.  That is a bound on the divisor
count, not on `2 ^ n.primeFactors.card`; the elementary inequality
`2 ^ n.primeFactors.card ≤ n.divisors.card` would turn it into a second route to
`exists_two_pow_card_primeFactors_le_rpow`, and is **not** formalised here.  This module does
not depend on `ArithmeticDivisorConstantsKit`, so the closure of `DIZeroFrequencyKit` is
unchanged.

## What this module does not claim

* It does not prove estimate (1.27) of Proposition 3.  The frozen statement
  `DIProposition3Oscillatory.proposition3Estimate127` is still unproved, and the
  declarations here are one arithmetic ingredient towards it, not a discharge of it.
* It does not identify `cuspKloostermanSum P A 0 n` with the printed `S_aa(0,n;c)`.  That
  identification is a reading of (2.14) at `m = 0` and is not formalised here.
* It does not prove that the factor `2 ^ P.gcdWQ.primeFactors.card` is optimal, and it
  does not formalise the unboundedness of the ratio over all cusps.
* The constant produced by `exists_two_pow_card_primeFactors_le_rpow` is `2 ^ (y + 1)` for
  a natural number `y` above `2 ^ (1/ε)`; it is not optimised.
-/

public section

open scoped BigOperators

namespace GoldbachCircleToolkit
namespace DIZeroFrequencyEps

open DICuspKloosterman DIZeroFrequency

/-- Split the prime divisors of `n` at a threshold `y`.  The part above `y` contributes at
most `n ^ ε` to `2 ^ n.primeFactors.card` once `2 ≤ y ^ ε`, because every prime above `y` is
at least `y` and their product divides `n`; the part at or below `y` has at most `y + 1`
elements, because it is contained in `Finset.range (y + 1)`. -/
theorem two_pow_card_primeFactors_le_rpow_of_threshold
    (ε : ℝ) (hε : 0 < ε) (n y : ℕ) (hn : 1 ≤ n) (hy : 2 ≤ (y : ℝ) ^ ε) :
    (2 : ℝ) ^ n.primeFactors.card ≤ (2 : ℝ) ^ (y + 1) * (n : ℝ) ^ ε := by
  classical
  set S := n.primeFactors
  set S₁ := S.filter (fun p => p ≤ y)
  set S₂ := S.filter (fun p => ¬ p ≤ y)
  have hcard : S.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not (fun p : ℕ => p ≤ y) (s := S)).symm
  have hsub₁ : S₁ ⊆ Finset.range (y + 1) := by
    intro p hp
    have hpy : p ≤ y := (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hpy)
  have hcard₁ : S₁.card ≤ y + 1 := by
    calc S₁.card ≤ (Finset.range (y + 1)).card := Finset.card_le_card hsub₁
      _ = y + 1 := Finset.card_range (y + 1)
  have hsub₂ : S₂ ⊆ S := Finset.filter_subset _ _
  have hprod₂ : y ^ S₂.card ≤ S₂.prod id := by
    refine Finset.pow_card_le_prod S₂ id y ?_
    intro p hp
    exact (Nat.lt_of_not_le (Finset.mem_filter.mp hp).2).le
  have hdvd₂ : S₂.prod id ∣ n :=
    (Finset.prod_dvd_prod_of_subset S₂ S id hsub₂).trans (Nat.prod_primeFactors_dvd n)
  have hyle : (y : ℝ) ^ S₂.card ≤ (n : ℝ) := by
    have hnat : y ^ S₂.card ≤ n := hprod₂.trans (Nat.le_of_dvd (by omega) hdvd₂)
    exact_mod_cast hnat
  have htwo₂ : (2 : ℝ) ^ S₂.card ≤ (n : ℝ) ^ ε := by
    calc (2 : ℝ) ^ S₂.card
        ≤ ((y : ℝ) ^ ε) ^ S₂.card := pow_le_pow_left₀ (by norm_num) hy S₂.card
      _ = ((y : ℝ) ^ S₂.card) ^ ε := by
          rw [← Real.rpow_natCast ((y : ℝ) ^ ε) S₂.card,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ y) ε (S₂.card : ℝ),
              mul_comm ε (S₂.card : ℝ),
              Real.rpow_mul (by positivity : (0 : ℝ) ≤ y) (S₂.card : ℝ) ε,
              Real.rpow_natCast (y : ℝ) S₂.card]
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hyle hε.le
  calc (2 : ℝ) ^ S.card
      = (2 : ℝ) ^ (S₁.card + S₂.card) := by rw [hcard]
    _ = (2 : ℝ) ^ S₁.card * (2 : ℝ) ^ S₂.card := pow_add _ _ _
    _ ≤ (2 : ℝ) ^ (y + 1) * (n : ℝ) ^ ε :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hcard₁) htwo₂ (by positivity) (by positivity)

/-- For every `ε > 0` there is `C > 0` with `2 ^ n.primeFactors.card ≤ C * n ^ ε` for every
`n ≥ 1`.  The constant is `2 ^ (y + 1)` for a natural number `y` above `2 ^ (1/ε)`, so it
depends on `ε` alone.  This is `two_pow_card_primeFactors_le_rpow_of_threshold` at that
threshold.  The hypothesis `1 ≤ n` is necessary: `Nat.primeFactors 0` is empty, so at
`n = 0` the left-hand side is `1` while the right-hand side is `0`. -/
theorem exists_two_pow_card_primeFactors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨y, hy⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / ε))
  have hyε : 2 ≤ (y : ℝ) ^ ε := by
    have hbase : (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hε),
          Real.rpow_one]
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := hbase
      _ ≤ (y : ℝ) ^ ε :=
          Real.rpow_le_rpow (Real.rpow_pos_of_pos (by norm_num) (1 / ε)).le hy.le hε.le
  exact ⟨(2 : ℝ) ^ (y + 1), by positivity,
    fun n hn => two_pow_card_primeFactors_le_rpow_of_threshold ε hε n y hn hyε⟩

/-- The zero-frequency bound with an explicit `c ^ ε` factor: for every `ε > 0` there is
`C > 0`, depending on `ε` alone, such that

  `‖cuspKloostermanSum P A 0 n‖ ≤ C * (P.modulusC : ℝ) ^ ε * (n.gcd P.modulusC)`

for every cusp `P`, every selector `A` and every frequency `n`.  This is
`DIZeroFrequency.norm_cuspKloostermanSum_zero_le` with the cusp-dependent factor
`2 ^ P.gcdWQ.primeFactors.card` absorbed by `exists_two_pow_card_primeFactors_le_rpow` and
`DIZeroFrequency.gcdWQ_dvd_modulusC`. -/
theorem norm_cuspKloostermanSum_zero_le_eps (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : CuspParameters) (A : AlphaSelector P) (n : ℕ),
        ‖cuspKloostermanSum P A 0 n‖ ≤
          C * (P.modulusC : ℝ) ^ ε * ((n.gcd P.modulusC : ℕ) : ℝ) := by
  obtain ⟨C, hC, hω⟩ := exists_two_pow_card_primeFactors_le_rpow ε hε
  refine ⟨C, hC, fun P A n => ?_⟩
  have h1 : 1 ≤ P.gcdWQ := P.gcdWQ_pos
  have htwo : (2 : ℝ) ^ P.gcdWQ.primeFactors.card ≤ C * (P.modulusC : ℝ) ^ ε := by
    calc (2 : ℝ) ^ P.gcdWQ.primeFactors.card
        ≤ C * (P.gcdWQ : ℝ) ^ ε := hω P.gcdWQ h1
      _ ≤ C * (P.modulusC : ℝ) ^ ε := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          exact Real.rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.cast_le.mpr (Nat.le_of_dvd P.modulusC_pos (gcdWQ_dvd_modulusC P))) hε.le
  exact le_trans (norm_cuspKloostermanSum_zero_le P A n)
    (mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg _))

/-- The form of `norm_cuspKloostermanSum_zero_le_eps` used when the Kloosterman modulus is
bounded by a parameter `N`: for every `ε > 0` there is `C > 0`, depending on `ε` alone, such
that

  `‖cuspKloostermanSum P A 0 n‖ ≤ C * N ^ ε * (n.gcd P.modulusC)`

whenever `(P.modulusC : ℝ) ≤ N`.  This is a corollary of
`norm_cuspKloostermanSum_zero_le_eps`.  Printed p.256 begins the proof of (1.27) for
`c ≦ N^{1−ε}` (printed p.257 completes it), and the printed hypothesis of (1.27) on `c` is
`0 < c < N` (printed p.229 also requires `θ < 2`), so `c ≤ N` is the modulus range in force
there. -/
theorem norm_cuspKloostermanSum_zero_le_eps_of_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : CuspParameters) (A : AlphaSelector P) (n : ℕ) (N : ℝ),
        (P.modulusC : ℝ) ≤ N →
        ‖cuspKloostermanSum P A 0 n‖ ≤ C * N ^ ε * ((n.gcd P.modulusC : ℕ) : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := norm_cuspKloostermanSum_zero_le_eps ε hε
  refine ⟨C, hC, fun P A n N hN => ?_⟩
  have hpow : (P.modulusC : ℝ) ^ ε ≤ N ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hN hε.le
  exact le_trans (hmain P A n)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (Nat.cast_nonneg _))

end DIZeroFrequencyEps
end GoldbachCircleToolkit
