import GoldbachCircleToolkit.DIZeroFrequencyPrintRefuteKit

/-!
# Worked example for `DIZeroFrequencyPrintRefuteKit`

Concrete instances of the counterexample to the printed coefficient-one zero-frequency
line of Deshouillers--Iwaniec p.257.  The module refutes that line; it does not prove the
printed line and does not claim agreement with it.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DIZeroFrequencyPrintRefute

/-- The admissible set of the witness has fourteen classes. -/
theorem witnessDeltaSet_cardDemo : witnessDeltaSet.card = 14 :=
  witnessDeltaSet_card

/-- Every admissible class of the witness is `±1` modulo `7`. -/
theorem witnessDeltaSet_modDemo : ∀ δ ∈ witnessDeltaSet, δ % 7 = 1 ∨ δ % 7 = 6 :=
  witnessDeltaSet_mod

/-- The witness satisfies the formalised necessary range condition `gcd(w, q/w) ∣ γ`. -/
theorem witnessParams_gcdWQ_dvd_gammaDemo : witnessParams.gcdWQ ∣ witnessParams.γ :=
  witnessParams_gcdWQ_dvd_gamma

/-- The printed coefficient-one bound fails at an explicit instance. -/
theorem exists_printed_zero_frequency_bound_falseDemo :
    ∃ (P : GoldbachCircleToolkit.DICuspKloosterman.CuspParameters),
      P.gcdWQ ∣ P.γ ∧
      ∃ (A : GoldbachCircleToolkit.DICuspKloosterman.AlphaSelector P) (n : ℕ),
        ((n.gcd P.modulusC : ℕ) : ℝ) <
          ‖GoldbachCircleToolkit.DICuspKloosterman.cuspKloostermanSum P A 0 n‖ :=
  exists_printed_zero_frequency_bound_false

end GoldbachCircleToolkitExamples
