import GoldbachCircleToolkit.ChebyshevPrimeTreeDescent

/-!
# Worked example for `GoldbachCircleToolkit.ChebyshevPrimeTreeDescent`

States the divisor-lattice away-from-prime projection for an arbitrary odd factor.
-/

namespace GoldbachCircleToolkitExamples.ChebyshevPrimeTreeDescentDemo

open GoldbachCircleToolkit.ChebyshevPolyPrimeLaw
open GoldbachCircleToolkit.ChebyshevPrimeTreeDescent

theorem ChebyshevPrimeTreeDescentDemo (k r : Nat) (a : Int)
    (hpow : IsPowerfulInt (chebT ((2 * k + 1) * r) a)) :
    IsPowerfulAwayFrom (2 * k + 1) (chebT r a) ∧
      IsPowerfulAwayFrom (2 * k + 1) (chebWk k (chebT r a)) :=
  powerful_chebT_divisor_away hpow

end GoldbachCircleToolkitExamples.ChebyshevPrimeTreeDescentDemo
