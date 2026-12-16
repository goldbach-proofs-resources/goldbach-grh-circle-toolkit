import GoldbachCircleToolkit.ChebyshevOddPrimeSplitting

/-!
# Worked example for `GoldbachCircleToolkit.ChebyshevOddPrimeSplitting`

Instantiates the prime-index powerful splitting law at `q = 7` (`k = 3`).
-/

namespace GoldbachCircleToolkitExamples.ChebyshevOddPrimeSplittingDemo

open GoldbachCircleToolkit.ChebyshevPolyPrimeLaw
open GoldbachCircleToolkit.ChebyshevOddPrimeSplitting

theorem ChebyshevOddPrimeSplittingDemo {y : Int} (hnd : ¬ ((7 : Int) ∣ y))
    (hpow : IsPowerfulInt (chebT 7 y)) :
    IsPowerfulInt y ∧ IsPowerfulInt (chebWk 3 y) :=
  powerful_chebT_prime_not_dvd (k := 3) isPrime7 hnd hpow

end GoldbachCircleToolkitExamples.ChebyshevOddPrimeSplittingDemo
