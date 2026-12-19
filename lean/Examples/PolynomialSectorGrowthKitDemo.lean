import GoldbachCircleToolkit.PolynomialSectorGrowthKit

namespace GoldbachCircleToolkitExamples

open MvPolynomial
open GoldbachCircleToolkit.PolynomialSectorGrowth

/-- The growth bound instantiated at the concrete point `(2, 3)` with bound `4`. -/
theorem polynomialSectorGrowthDemo (f : MvPolynomial (Fin 2) ℝ) :
    |MvPolynomial.eval ![(2 : ℝ), 3] f| ≤ (∑ s ∈ f.support, |f.coeff s|) * 4 ^ f.totalDegree := by
  have hM : ∀ i : Fin 2, |(![(2 : ℝ), 3] : Fin 2 → ℝ) i| ≤ 4 := by
    intro i
    fin_cases i
    · norm_num
    · norm_num
  exact abs_eval_le f ![(2 : ℝ), 3] 4 hM (by norm_num)

/-- The rectangle `[R/2, R] x [0, floor (alpha * (R/2))]` lies in the sector. -/
theorem polynomialSectorRectangleDemo (α : ℝ) (hα : 0 < α) (R : ℕ) :
    ∀ z ∈ (Finset.Icc (R / 2) R ×ˢ Finset.range (Nat.floor (α * ((R / 2 : ℕ) : ℝ)) + 1)),
      z ∈ sector α :=
  rectangle_subset_sector hα (R / 2) R

/-- The slice of a polynomial evaluates as the polynomial at `(1, x)`. -/
theorem polynomialSectorSliceDemo (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (sliceOne f).eval x = MvPolynomial.eval ![1, x] f :=
  sliceOne_eval f x

/-- A homogeneous polynomial scales along rays. -/
theorem polynomialSectorRayDemo (F : MvPolynomial (Fin 2) ℝ) (hF : F.IsHomogeneous 3)
    (x : ℝ) (hx : x ≠ 0) (y : ℝ) :
    MvPolynomial.eval ![x, y] F = x ^ 3 * MvPolynomial.eval ![1, y / x] F :=
  eval_homogeneous_ray F hF hx y

/-- A polynomial is Lipschitz on a compact interval. -/
theorem polynomialSectorLipschitzDemo (Q : Polynomial ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      |Q.eval s - Q.eval t| ≤ L * |s - t| :=
  exists_lipschitz_on_Icc Q a b hab

/-- A strip around `r` contains at most `2 delta m + 2` lattice points. -/
theorem polynomialSectorStripDemo (m : ℕ) (hm : 0 < m) (r δ : ℝ) (hδ : 0 < δ) :
    (((Finset.range (m + 1)).filter
        (fun n : ℕ => |(n : ℝ) / (m : ℝ) - r| < δ)).card : ℝ) ≤ 2 * δ * (m : ℝ) + 2 := by
  refine card_strip_le m hm r δ hδ _ (fun n hn => ?_)
  exact (Finset.mem_filter.mp hn).2

end GoldbachCircleToolkitExamples
