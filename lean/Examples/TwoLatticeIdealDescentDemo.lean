import GoldbachCircleToolkit.TwoLatticeIdealDescent

/-!
# Worked example for `GoldbachCircleToolkit.TwoLatticeIdealDescent`

Records the ring commutativity law for `QElem B`.
-/

namespace GoldbachCircleToolkitExamples.TwoLatticeIdealDescentDemo

theorem TwoLatticeIdealDescentDemo (B : Int)
    (x y : GoldbachCircleToolkit.TwoLatticeIdealDescent.QElem B) :
    x * y = y * x :=
  GoldbachCircleToolkit.TwoLatticeIdealDescent.QElem.mul_comm x y

end GoldbachCircleToolkitExamples.TwoLatticeIdealDescentDemo
