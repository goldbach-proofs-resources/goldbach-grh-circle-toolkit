import GoldbachCircleToolkit.RealPolynomialWeylKit

namespace GoldbachCircleToolkit.RealPolynomialWeylDemo

open Finset

/-- A real quadratic at the upper endpoint of a rational approximation interval. -/
theorem quadratic_upper_endpoint {L T q : ℕ} {r lo hi : ℤ} (P : Polynomial ℝ) (hdeg : P.natDegree = 2)
    (hL : 1 ≤ L) (hlen : (Icc lo hi).card ≤ L) (hq : 1 ≤ q) (hcop : r.natAbs.Coprime q)
    (hcoeff : P.leadingCoeff = (r : ℝ) / q + 1 / (q : ℝ) ^ 2)
    (hT : 1 ≤ T) (hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ L → m.divisors.card ≤ T) :
    ‖∑ x ∈ Icc lo hi, phase (P.eval (x : ℝ))‖ ^ 2 ≤ weylRealBudget 2 L T q := by
  have leading : P.coeff 2 = P.leadingCoeff := by rw [← hdeg, Polynomial.coeff_natDegree]
  have happrox : |P.coeff 2 - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [leading, hcoeff, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact weyl_sum_real_polynomial_bound P hdeg.le (by decide) hL hlen hq hcop happrox hT
    (by simpa using hdiv)

end GoldbachCircleToolkit.RealPolynomialWeylDemo
