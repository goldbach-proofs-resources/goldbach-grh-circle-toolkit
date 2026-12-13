import GoldbachCircleToolkit.CardFactorsFibreKit

/-!
# End-to-end demo for `CardFactorsFibreKit`

Two calls into the kit: the four-class damped expansion at `t = -1/4`, and the `minFac`
power bound turned into a bound on `Ω`.
-/

namespace GoldbachCircleToolkit.CardFactorsFibreDemo

open Finset

/-- Four-class damped expansion at `t = -1/4`, expanded into explicit rational weights. -/
theorem cardFactorsFibreKitDemo (s : Finset ℕ)
    (hpos : ∀ n ∈ s, 1 ≤ ArithmeticFunction.cardFactors n)
    (hK : ∀ n ∈ s, ArithmeticFunction.cardFactors n ≤ 4) :
    ∑ n ∈ s, (-1 / 4 : ℝ) ^ ArithmeticFunction.cardFactors n
      = (s.filter (fun n => ArithmeticFunction.cardFactors n = 1)).card * (-1 / 4)
        + (s.filter (fun n => ArithmeticFunction.cardFactors n = 2)).card * (1 / 16)
        + (s.filter (fun n => ArithmeticFunction.cardFactors n = 3)).card * (-1 / 64)
        + (s.filter (fun n => ArithmeticFunction.cardFactors n = 4)).card * (1 / 256) := by
  rw [GoldbachCircleToolkit.CardFactorsFibre.sum_pow_cardFactors hpos hK (-1 / 4)]
  norm_num

/-- The `minFac` window feeds directly into a bound on `Ω`. -/
theorem cardFactorsFibreKitDemoMinFac {n : ℕ} (hn : 1 < n) (h : n < n.minFac ^ 5) :
    ArithmeticFunction.cardFactors n < 5 :=
  GoldbachCircleToolkit.CardFactorsFibre.cardFactors_lt_of_minFac_pow_lt hn h

end GoldbachCircleToolkit.CardFactorsFibreDemo
