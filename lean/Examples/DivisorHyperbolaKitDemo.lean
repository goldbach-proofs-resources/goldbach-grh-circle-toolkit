import GoldbachCircleToolkit.DivisorHyperbolaKit

/-!
# Small-case checks for `DivisorHyperbolaKit`

Each identity is read on the cutoff `N = 6`, and both sides are evaluated separately:
natural-valued sums with `decide`, real-valued sums with `norm_num` after the interval has been
turned into an initial segment.  The harmonic bound and Dirichlet's hyperbola method are checked
on `N = 6` as well.
-/

namespace GoldbachCircleToolkit.DivisorHyperbolaDemo

open Finset
open GoldbachCircleToolkit.DivisorHyperbola

/-- The divisor counts `d(n)` for `1 ≤ n ≤ 6`. -/
def d6 : ℕ → ℕ :=
  fun n => if n = 1 then 1 else if n = 2 then 2 else if n = 3 then 2 else if n = 4 then 3 else
    if n = 5 then 2 else 4

/-- On `1 ≤ n ≤ 6` the convolution `ζ * ζ` is the divisor-counting function. -/
theorem zetaMulZetaSix : ∀ n ∈ Finset.Icc 1 6,
    ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) n : ℕ) = d6 n := by
  intro n hn
  obtain ⟨_, hn6⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> simp [ArithmeticFunction.mul_apply, d6] <;> decide

/-- The hyperbola below 6 has 14 points, one for each divisor of 1, 2, 3, 4, 5, 6. -/
theorem hyperbolaSixCard : (hyperbola 6).card = 14 := by decide

/-- The fiber sum, the hyperbola and the nested sum give the same 14 points on `N = 6`
(`sum_divisor_fibers`, then `sum_hyperbola_eq_nested`). -/
theorem divisorHyperbolaDemo :
    (∑ n ∈ Finset.Icc 1 6, ∑ _ab ∈ n.divisorsAntidiagonal, (1 : ℕ)) = 14 ∧
      (∑ _a ∈ Finset.Icc 1 6, ∑ _b ∈ Finset.Icc 1 (6 / _a), (1 : ℕ)) = 14 ∧
      (∑ n ∈ Finset.Icc 1 6, ∑ _ab ∈ n.divisorsAntidiagonal, (1 : ℕ)) =
        ∑ a ∈ Finset.Icc 1 6, ∑ _b ∈ Finset.Icc 1 (6 / a), (1 : ℕ) := by
  refine ⟨by decide, by decide, ?_⟩
  exact (sum_divisor_fibers 6 (fun _ _ _ => (1 : ℕ))).trans
    (sum_hyperbola_eq_nested 6 (fun _ _ => (1 : ℕ)))

/-- The same count through the divisors (`finite_divisor_hyperbola`), with the weight
`a + (m / a)` on `N = 6`. -/
theorem finiteDivisorHyperbolaDemo :
    (∑ m ∈ Finset.Icc 1 6, ∑ _a ∈ m.divisors, (1 : ℕ)) = 14 ∧
      (∑ m ∈ Finset.Icc 1 6, ∑ a ∈ m.divisors, (a + (m / a) : ℕ)) =
        ∑ a ∈ Finset.Icc 1 6, ∑ b ∈ Finset.Icc 1 (6 / a), (a + b : ℕ) := by
  refine ⟨by decide, ?_⟩
  exact finite_divisor_hyperbola 6 (fun a b => (a + b : ℕ))

/-- Swapping the two coordinates of the nested sum (`finite_hyperbola_comm`) with the weight
`a + b` on `N = 6`. -/
theorem finiteHyperbolaCommDemo :
    (∑ a ∈ Finset.Icc 1 6, ∑ b ∈ Finset.Icc 1 (6 / a), (a + b : ℕ)) =
      ∑ p ∈ Finset.Icc 1 6, ∑ a ∈ Finset.Icc 1 (6 / p), (a + p : ℕ) :=
  finite_hyperbola_comm 6 (fun a b => (a + b : ℕ))

/-- The truncated convolution `ζ * ζ` with the constant weight is the number of points of the
hyperbola (`sum_convolution_hyperbola`), namely 14. -/
theorem convolutionDemo :
    (∑ n ∈ Finset.Icc 1 6, (ArithmeticFunction.zeta * ArithmeticFunction.zeta) n * (1 : ℕ)) =
      (hyperbola 6).card := by
  rw [sum_convolution_hyperbola, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨ha, hb, _⟩ := mem_hyperbola.mp hab
  simp [ArithmeticFunction.zeta_apply_ne (by omega : a ≠ 0),
    ArithmeticFunction.zeta_apply_ne (by omega : b ≠ 0)]

/-- The hyperbola below 6 with both coordinates above 1 has 3 points, the pairs
`(2, 2)`, `(2, 3)`, `(3, 2)` (`long_hyperbola_eq_filtered_product`). -/
theorem longHyperbolaDemo :
    ((Finset.Ioc 1 6 ×ˢ Finset.Ioc 1 6).filter (fun d : ℕ × ℕ => d.1 * d.2 ≤ 6)).card = 3 ∧
      ((hyperbola 6).filter (fun d => 1 < d.1 ∧ 1 < d.2)).card = 3 := by
  refine ⟨by decide, ?_⟩
  rw [long_hyperbola_eq_filtered_product 6 1 1]
  decide

/-- The harmonic number `H_6` is `49 / 20`. -/
theorem harmonicSumSix :
    (∑ a ∈ Finset.Icc 1 6, (ArithmeticFunction.zeta a : ℝ) / a) = (49 : ℝ) / 20 := by
  have hIcc : (Finset.Icc 1 6 : Finset ℕ) = Finset.Ico 1 7 := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, ArithmeticFunction.zeta_apply]

/-- The truncated harmonic convolution `∑ (ζ * ζ)(n) / n` on `N = 6` is `269 / 60`. -/
theorem harmonicConvolutionSix :
    (∑ n ∈ Finset.Icc 1 6, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) n : ℝ) / n) =
      (269 : ℝ) / 60 := by
  calc
    (∑ n ∈ Finset.Icc 1 6, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta) n : ℝ) / n)
        = ∑ n ∈ Finset.Icc 1 6, ((d6 n : ℕ) : ℝ) / n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [zetaMulZetaSix n hn]
    _ = (269 : ℝ) / 60 := by
      have hIcc : (Finset.Icc 1 6 : Finset ℕ) = Finset.Ico 1 7 := by
        ext x
        simp only [mem_Icc, mem_Ico]
        omega
      rw [hIcc, Finset.sum_Ico_eq_sum_range]
      norm_num [Finset.sum_range_succ, d6]

/-- `harmonic_convolution_le` on `N = 6` for `ζ`: `269 / 60 ≤ (49 / 20) ^ 2`. -/
theorem harmonicConvolutionDemo : (269 : ℝ) / 60 ≤ ((49 : ℝ) / 20) ^ 2 := by
  have h := harmonic_convolution_le ArithmeticFunction.zeta ArithmeticFunction.zeta 6
  rw [harmonicConvolutionSix, harmonicSumSix] at h
  simpa only [sq] using h

/-- The classical divisor identity on `N = 6` (`sum_card_divisors_add_sqrt_sq`):
`14 + 2 ^ 2 = 2 * (6 + 3) = 18`. -/
theorem dirichletHyperbolaDemo :
    (∑ n ∈ Finset.Icc 1 6, n.divisors.card) + (6 : ℕ).sqrt ^ 2 =
      2 * ∑ d ∈ Finset.Icc 1 (6 : ℕ).sqrt, 6 / d ∧
      (∑ n ∈ Finset.Icc 1 6, n.divisors.card) = 14 ∧ (6 : ℕ).sqrt = 2 ∧
        ∑ d ∈ Finset.Icc 1 (6 : ℕ).sqrt, 6 / d = 9 := by
  refine ⟨sum_card_divisors_add_sqrt_sq 6, by decide, by norm_num, ?_⟩
  rw [show (6 : ℕ).sqrt = 2 by norm_num]
  decide

/-- Dirichlet's hyperbola method on `N = 6` with `u = v = 2`, so that `u * v = 4 ≤ 6 < 9 = (u + 1) * (v + 1)`:
the convolution sum is `14`, each strip is `9`, the rectangle is `4`, and `14 + 4 = 9 + 9`
(`sum_Icc_convolution_add_rectangle`; the natural numbers are not a ring, so the subtractive
forms of the identity are not instantiated here). -/
theorem hyperbolaMethodDemo :
    (∑ n ∈ Finset.Icc 1 6, LSeries.convolution (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ)) n) = 14 ∧
      (∑ d ∈ Finset.Icc 1 2, (1 : ℕ) * ∑ _m ∈ Finset.Icc 1 (6 / d), (1 : ℕ)) = 9 ∧
      (∑ m ∈ Finset.Icc 1 2, (∑ _d ∈ Finset.Icc 1 (6 / m), (1 : ℕ)) * (1 : ℕ)) = 9 ∧
      ((∑ _d ∈ Finset.Icc 1 2, (1 : ℕ)) * (∑ _m ∈ Finset.Icc 1 2, (1 : ℕ))) = 4 := by
  have h := sum_Icc_convolution_add_rectangle (fun _ => (1 : ℕ)) (fun _ => (1 : ℕ))
    (u := 2) (v := 2) (N := 6) (by decide) (by decide)
  have hA : (∑ d ∈ Finset.Icc 1 2, (fun _ => (1 : ℕ)) d *
      ∑ m ∈ Finset.Icc 1 (6 / d), (fun _ => (1 : ℕ)) m) = 9 := by decide
  have hB : (∑ m ∈ Finset.Icc 1 2, (∑ d ∈ Finset.Icc 1 (6 / m), (fun _ => (1 : ℕ)) d) *
      (fun _ => (1 : ℕ)) m) = 9 := by decide
  have hR : ((∑ d ∈ Finset.Icc 1 2, (fun _ => (1 : ℕ)) d) *
      (∑ m ∈ Finset.Icc 1 2, (fun _ => (1 : ℕ)) m)) = 4 := by decide
  rw [hA, hB, hR] at h
  refine ⟨?_, hA, hB, hR⟩
  linarith [h]

end GoldbachCircleToolkit.DivisorHyperbolaDemo
