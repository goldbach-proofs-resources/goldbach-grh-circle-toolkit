import GoldbachCircleToolkit.ChebyshevPrimePropagation

/-!
# Worked example for `GoldbachCircleToolkit.ChebyshevPrimePropagation`

Instantiates the exact parity law `T_{2k}(a)` odd at `k = 1, a = 2`.
-/

namespace GoldbachCircleToolkitExamples.ChebyshevPrimePropagationDemo

open GoldbachCircleToolkit.ChebyshevPolyPrimeLaw
open GoldbachCircleToolkit.ChebyshevPrimePropagation

theorem ChebyshevPrimePropagationDemo : chebT (2 * 1) 2 % 2 = 1 :=
  chebT_even_is_odd 2 1

end GoldbachCircleToolkitExamples.ChebyshevPrimePropagationDemo
