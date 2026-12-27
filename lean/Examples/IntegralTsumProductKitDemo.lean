import GoldbachCircleToolkit.IntegralTsumProductKit

namespace GoldbachCircleToolkit.Examples

open MeasureTheory Set Filter IntegralTsumProduct

/-- A nonzero product-majorised family: `F (n,m) θ = 2^{-n} 3^{-m} exp(π θ i)`,
with `a n = 2^{-n}` and `b m = 3^{-m}`. -/
theorem integralTsumProductDemo :
    (∫ θ in Set.Icc (-1 : ℝ) 1,
        ∑' p : ℕ × ℕ,
          ((((1 / 2 : ℝ) ^ p.1) * ((1 / 3 : ℝ) ^ p.2) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) =
      ∑' p : ℕ × ℕ,
        ∫ θ in Set.Icc (-1 : ℝ) 1,
          ((((1 / 2 : ℝ) ^ p.1) * ((1 / 3 : ℝ) ^ p.2) : ℝ) : ℂ) *
            Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
  have ha : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : Summable (fun m : ℕ => ((1 / 3 : ℝ) ^ m)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine integral_tsum_prod_of_bound (E := ℂ)
    (F := fun p θ =>
      ((((1 / 2 : ℝ) ^ p.1) * ((1 / 3 : ℝ) ^ p.2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I))
    (a := fun n => (1 / 2 : ℝ) ^ n) (b := fun m => (1 / 3 : ℝ) ^ m)
    ha hb (by intro n; positivity) (by intro m; positivity) ?_ ?_
  · intro p
    refine Continuous.aestronglyMeasurable ?_
    · fun_prop
  · intro p θ hθ
    have hnorm : ‖((((1 / 2 : ℝ) ^ p.1) * ((1 / 3 : ℝ) ^ p.2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)‖ =
        ((1 / 2 : ℝ) ^ p.1) * ((1 / 3 : ℝ) ^ p.2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (((Real.pi * θ : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))]
    rw [hnorm]

end GoldbachCircleToolkit.Examples
