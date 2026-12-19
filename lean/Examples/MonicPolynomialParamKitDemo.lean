import GoldbachCircleToolkit.MonicPolynomialParamKit

/-!
# End-to-end demo for `MonicPolynomialParamKit`

The parametrisation is used the way the upstream tasks use it.

* The first two degrees are written out, and a monic quadratic is recovered from its own
  coefficients (`polyOf_of_monic`).
* Over `ZMod 2`, the kit's counts give `8` monic cubics and `7` monic polynomials of degree at
  most `2`, the latter also through the closed form.
* A sum over the monic cubics is rewritten as a sum over the eight coefficient vectors, and the
  sum of all constant coefficients is then decided.
-/

namespace GoldbachCircleToolkit.MonicPolynomialParamDemo

open Polynomial Finset MonicPolynomialParam

/-- Degree one: `polyOf 1 c` is `X` plus the constant term. -/
theorem monicPolynomialParamDemo_one {F : Type*} [Field F] (a : F) :
    polyOf 1 (fun _ => a) = X + C a :=
  polyOf_one _

/-- Degree two, written out: the parameter vector is the list of lower coefficients. -/
theorem monicPolynomialParamDemo_two {F : Type*} [Field F] (a b : F) :
    polyOf 2 (fun i => ![b, a] i) = X ^ 2 + C a * X + C b := by
  simp [polyOf, Fin.sum_univ_two]
  ac_rfl

/-- The round trip: a monic polynomial is `polyOf` of its own coefficients. -/
theorem monicPolynomialParamDemo_of_monic {F : Type*} [Field F] (a b : F) :
    polyOf 2 (fun i => (X ^ 2 + C a * X + C b).coeff (i : ℕ)) = X ^ 2 + C a * X + C b := by
  have h : polyOf 2 (fun i => (![b, a] : Fin 2 → F) i) = X ^ 2 + C a * X + C b := by
    simp [polyOf, Fin.sum_univ_two]
    ac_rfl
  rw [← h, polyOf_of_monic 2 (polyOf_monic 2 _) (polyOf_natDegree 2 _)]

/-- Over `ZMod 2` there are exactly `2 ^ 3 = 8` monic cubics. -/
theorem monicPolynomialParamDemo_card_MD : (MD (F := ZMod 2) 3).card = 8 := by
  rw [card_MD]
  norm_num

/-- …and `1 + 2 + 4 = 7` monic polynomials of degree at most `2`. -/
theorem monicPolynomialParamDemo_card_MDle : (MDle (F := ZMod 2) 2).card = 7 := by
  rw [card_MDle]
  norm_num

/-- The closed form of the same count. -/
theorem monicPolynomialParamDemo_card_MDle_rat :
    ((MDle (F := ZMod 2) 2).card : ℚ) = (2 ^ 3 - 1) / (2 - 1) := by
  rw [card_MDle_rat _ (by norm_num)]
  norm_num

/-- A sum over the monic cubics is a sum over the eight coefficient vectors, and at `0` each
polynomial contributes its constant coefficient. -/
theorem monicPolynomialParamDemo_sum_eval_zero :
    (∑ p ∈ MD (F := ZMod 2) 3, p.eval 0) = ∑ c : Fin 3 → ZMod 2, c 0 := by
  rw [sum_MD]
  exact Finset.sum_congr rfl fun c _ => polyOf_eval_zero 3 (by norm_num) c

/-- That sum is `0`: of the eight vectors, four have constant coefficient `1`. -/
theorem monicPolynomialParamDemo_sum_eval_zero_eq :
    (∑ p ∈ MD (F := ZMod 2) 3, p.eval 0) = 0 := by
  rw [monicPolynomialParamDemo_sum_eval_zero]
  decide

end GoldbachCircleToolkit.MonicPolynomialParamDemo
