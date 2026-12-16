import GoldbachCircleToolkit.ZSqrt2UFD

/-!
# Worked example for `GoldbachCircleToolkit.ZSqrt2UFD`

Records the ring commutativity law for `Z[sqrt 2]`.
-/

namespace GoldbachCircleToolkitExamples.ZSqrt2UFDDemo

theorem ZSqrt2UFDDemo
    (x y : GoldbachCircleToolkit.ZSqrt2UFD.ZSqrt2) :
    x * y = y * x :=
  GoldbachCircleToolkit.ZSqrt2UFD.ZSqrt2.mul_comm x y

end GoldbachCircleToolkitExamples.ZSqrt2UFDDemo
