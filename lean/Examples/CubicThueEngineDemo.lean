import GoldbachCircleToolkit.CubicThueEngine

/-!
# Worked example for `GoldbachCircleToolkit.CubicThueEngine`

Records the commutativity law of the generic cubic ring instantiated by parameters.
-/

namespace GoldbachCircleToolkitExamples.CubicThueEngineDemo

theorem CubicThueEngineDemo (P Q : Int)
    (x y : GoldbachCircleToolkit.CubicThueEngine.Cubic P Q) :
    x * y = y * x :=
  GoldbachCircleToolkit.CubicThueEngine.Cubic.mul_comm x y

end GoldbachCircleToolkitExamples.CubicThueEngineDemo
