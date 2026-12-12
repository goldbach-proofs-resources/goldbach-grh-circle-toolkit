/-
Examples for `PrimitiveRootsSumKit`: the sum of the primitive `n`-th roots of unity is the
Möbius value `μ n`.

Each theorem is a use of a public theorem of the kit.  The two concrete cases `n = 0` and
`n = 1` are derived from `primitiveRootsSumDemo` rather than restating their proofs, and they
pin down the degenerate conventions (`primitiveRoots 0 = ∅`, `μ 0 = 0`; `primitiveRoots 1 =
{1}`, `μ 1 = 1`).
-/
import GoldbachCircleToolkit.PrimitiveRootsSumKit

open scoped BigOperators

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.PrimitiveRootsSum

/-- The main identity for every `n`: the primitive `n`-th roots of unity sum to `μ n`. -/
theorem primitiveRootsSumDemo (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) :=
  sum_primitiveRoots_eq_moebius n

/-- The degenerate case `n = 0`: the sum over the empty finset is `0`, and `μ 0 = 0`. -/
theorem primitiveRootsZeroDemo : (∑ z ∈ primitiveRoots 0 ℂ, z) = 0 := by
  rw [primitiveRootsSumDemo 0]
  simp

/-- The case `n = 1`: the only primitive first root of unity is `1`, and `μ 1 = 1`. -/
theorem primitiveRootsOneDemo : (∑ z ∈ primitiveRoots 1 ℂ, z) = 1 := by
  rw [primitiveRootsSumDemo 1]
  simp

/-- The general-domain form: any primitive `n`-th root of unity in `ℂ` gives the identity. -/
theorem primitiveRootsSumDomainDemo {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) :=
  sum_primitiveRoots_eq_moebius_of_isPrimitiveRoot hζ

end GoldbachCircleToolkitExamples
