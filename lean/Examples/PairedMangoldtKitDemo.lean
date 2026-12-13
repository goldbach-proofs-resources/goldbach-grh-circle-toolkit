import GoldbachCircleToolkit.PairedMangoldtKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.PairedMangoldtKit
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The sum is independent of the positive exponent, including for even exponents. -/
theorem pairedMangoldtDemo {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ x ∈ (p ^ (k + 1)).divisorsAntidiagonal.filter (fun x => x.1 < x.2),
      ((μ x.1 : ℝ) - (μ x.2 : ℝ)) * (Real.log x.2 - Real.log x.1)) =
        2 * Real.log p := by
  rw [← half_mangoldt, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]

end GoldbachCircleToolkitExamples
