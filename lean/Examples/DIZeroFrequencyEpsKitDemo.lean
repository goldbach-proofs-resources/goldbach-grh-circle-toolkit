import GoldbachCircleToolkit.DIZeroFrequencyEpsKit

/-!
# Worked example for `DIZeroFrequencyEpsKit`

Concrete instances of the uniform absorption of the cusp-dependent factor
`2 ^ P.gcdWQ.primeFactors.card` that `DIZeroFrequency.norm_cuspKloostermanSum_zero_le`
carries in the corrected zero-frequency bound.  The printed p.257 line is coefficient-one and
is not what that theorem states.  The module does not prove estimate (1.27) of Proposition 3.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DIZeroFrequencyEps

/-- The uniform bound on `2 ^ n.primeFactors.card`, restated with the constant made
explicit and quantified before `n`. -/
theorem exists_two_pow_card_primeFactors_le_rpowDemo (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ n.primeFactors.card ≤ C * (n : ℝ) ^ ε :=
  exists_two_pow_card_primeFactors_le_rpow ε hε

/-- The zero-frequency bound with an explicit `c ^ ε` factor. -/
theorem norm_cuspKloostermanSum_zero_le_epsDemo (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : GoldbachCircleToolkit.DICuspKloosterman.CuspParameters)
        (A : GoldbachCircleToolkit.DICuspKloosterman.AlphaSelector P) (n : ℕ),
        ‖GoldbachCircleToolkit.DICuspKloosterman.cuspKloostermanSum P A 0 n‖ ≤
          C * (P.modulusC : ℝ) ^ ε * ((n.gcd P.modulusC : ℕ) : ℝ) :=
  norm_cuspKloostermanSum_zero_le_eps ε hε

/-- The same bound with `c ^ ε` replaced by `N ^ ε` for `c ≤ N`. -/
theorem norm_cuspKloostermanSum_zero_le_eps_of_leDemo (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : GoldbachCircleToolkit.DICuspKloosterman.CuspParameters)
        (A : GoldbachCircleToolkit.DICuspKloosterman.AlphaSelector P) (n : ℕ) (N : ℝ),
        (P.modulusC : ℝ) ≤ N →
        ‖GoldbachCircleToolkit.DICuspKloosterman.cuspKloostermanSum P A 0 n‖ ≤
          C * N ^ ε * ((n.gcd P.modulusC : ℕ) : ℝ) :=
  norm_cuspKloostermanSum_zero_le_eps_of_le ε hε

end GoldbachCircleToolkitExamples
