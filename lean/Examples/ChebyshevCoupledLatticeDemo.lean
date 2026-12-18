import GoldbachCircleToolkit.ChebyshevCoupledLattice

/-!
# Worked example for `GoldbachCircleToolkit.ChebyshevCoupledLattice`

Instantiates the odd-index endpoint square factorization at `k = 1`.
-/

namespace GoldbachCircleToolkitExamples.ChebyshevCoupledLatticeDemo

open GoldbachCircleToolkit.ChebyshevPolyPrimeLaw
open GoldbachCircleToolkit.ChebyshevCoupledLattice

theorem ChebyshevCoupledLatticeDemo (y : Int) (k : Nat) :
    chebT (2 * k + 1) y - 1 = (y - 1) * chebS k y ^ 2 :=
  chebT_odd_sub_one_eq_mul_sq y k

end GoldbachCircleToolkitExamples.ChebyshevCoupledLatticeDemo
