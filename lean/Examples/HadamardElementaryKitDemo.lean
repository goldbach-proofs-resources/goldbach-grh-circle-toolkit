import GoldbachCircleToolkit.HadamardElementaryKit

namespace GoldbachCircleToolkitExamples

open Complex

/-- The `C = 1` case of the dyadic majorant `∑ (j + 2) / 2^j`. -/
theorem hadamardElementaryDemo :
    Summable (fun j : ℕ => ((j : ℝ) + 2) / (2 : ℝ) ^ j) := by
  simpa using GoldbachHadamard.summable_dyadic_log (C := 1) (by norm_num)

/-- The algebraic form of the Hadamard term `1/(z - ρ) + 1/ρ = z/(ρ(z - ρ))`. -/
theorem hadamardTermDemo {z ρ : ℂ} (hz : z ≠ ρ) (hρ : ρ ≠ 0) :
    1 / (z - ρ) + 1 / ρ = z / (ρ * (z - ρ)) :=
  GoldbachHadamard.hadamard_term_eq hz hρ

end GoldbachCircleToolkitExamples
