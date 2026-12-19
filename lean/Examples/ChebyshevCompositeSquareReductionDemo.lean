import GoldbachCircleToolkit.ChebyshevCompositeSquareReduction

/-!
# Worked example for `GoldbachCircleToolkit.ChebyshevCompositeSquareReduction`

Instantiates the `y = 0` quotient law at `k = 1`.
-/

namespace GoldbachCircleToolkitExamples.ChebyshevCompositeSquareReductionDemo

open GoldbachCircleToolkit.ChebyshevPolyPrimeLaw
open GoldbachCircleToolkit.ChebyshevCompositeSquareReduction

theorem ChebyshevCompositeSquareReductionDemo (k : Nat) :
    chebWk k 0 = (-1 : Int) ^ k * ((2 * k + 1 : Nat) : Int) :=
  chebW_zero k

end GoldbachCircleToolkitExamples.ChebyshevCompositeSquareReductionDemo
