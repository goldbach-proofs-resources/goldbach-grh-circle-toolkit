import GoldbachCircleToolkit.DIZeroFrequencyKit

/-!
# Worked example for `DIZeroFrequencyKit`

Concrete instances of the lift arithmetic lemmas.  The module proves the corrected
zero-frequency bound, carrying the factor `2 ^ P.gcdWQ.primeFactors.card`; that bound is
not the printed line of Deshouillers--Iwaniec p.257.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.DIZeroFrequency

/-- `lift_add_lt_pow` at `p = 5`, `j = 2`, `k = 4`, `delta = 3`, `t = 4`. -/
theorem lift_add_lt_powDemo : 3 + 5 ^ 2 * 4 < 5 ^ 4 :=
  lift_add_lt_pow (p := 5) (j := 2) (k := 4) (δ := 3) (t := 4) (by decide) (by decide)
    (by decide)

/-- `div_lt_pow_sub` at `p = 5`, `j = 2`, `k = 4`, `z = 600`. -/
theorem div_lt_pow_subDemo : 600 / 5 ^ 2 < 5 ^ (4 - 2) :=
  div_lt_pow_sub (p := 5) (j := 2) (k := 4) (z := 600) (by decide) (by decide)

end GoldbachCircleToolkitExamples
