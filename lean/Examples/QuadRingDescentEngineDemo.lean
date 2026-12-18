import GoldbachCircleToolkit.QuadRingDescentEngine

/-!
# Worked example for `GoldbachCircleToolkit.QuadRingDescentEngine`

Records the ring commutativity law for `QR.Zs D`.
-/

namespace GoldbachCircleToolkitExamples.QuadRingDescentEngineDemo

theorem QuadRingDescentEngineDemo (D : Int)
    (x y : GoldbachCircleToolkit.QR.Zs D) :
    x * y = y * x :=
  GoldbachCircleToolkit.QR.Zs.mul_comm x y

end GoldbachCircleToolkitExamples.QuadRingDescentEngineDemo
