import GoldbachCircleToolkit.ZPhiW5CubicReduction

/-!
# Worked example for `GoldbachCircleToolkit.ZPhiW5CubicReduction`

Records the ring commutativity law for `Z[phi]`.
-/

namespace GoldbachCircleToolkitExamples.ZPhiW5CubicReductionDemo

theorem ZPhiW5CubicReductionDemo
    (x y : GoldbachCircleToolkit.ZPhiW5CubicReduction.ZPhi) :
    x * y = y * x :=
  GoldbachCircleToolkit.ZPhiW5CubicReduction.ZPhi.mul_comm x y

end GoldbachCircleToolkitExamples.ZPhiW5CubicReductionDemo
