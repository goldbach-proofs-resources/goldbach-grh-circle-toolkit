import GoldbachCircleToolkit.SextupleSumKit

/-!
# Worked examples for `SextupleSumKit`

Each public statement is read on a small concrete instance.

* The seven-fold rearrangement is checked on `Q = A = B = {0, 1}` and `C = {0, 1, 2}` with the
  sum of all seven indices (`1296` on both sides), and the product of two three-fold sums on
  smaller index sets (`16` on both sides); the triangle inequality (`0 ≤ 8`) is checked with two
  of the index sets of size two.
* Two hyperbolic columns `2 m ≤ 6` and `3 m ≤ 6` over `m ∈ [1, 6]` meet in `[1, 2]`; the cutoff
  correlation identity evaluates to `5` on both sides.
* The bilinear energy bound is read on the all-ones `2 × 2` matrix, where the row cap is `4`
  and both sides equal `16`.
* The von Mangoldt values on `(0, 5]` are `log 2`, `log 3`, `log 2`, `log 5`, and the second
  moment is bounded by `5 (log 5)²`.
* The powerset moment is read on `{1, 2}` with `g i = i`, `l i = 1`: both sides equal `7`.
* The binomial tangent bound is read at `C(5, 2)` from `n = 3` and from `n = 7`.
* The interval integral of the constant `1` on `[0, 2]` splits along `[0, 1)`.
-/

namespace GoldbachCircleToolkit.SextupleSumDemo

open Finset ComplexConjugate MeasureTheory
open scoped BigOperators

open GoldbachCircleToolkit.SextupleSum

/-! ### Six- and seven-fold sums -/

/-- The sum of all seven indices over `Q = A = B = M = R = {0, 1}`, `C = {0, 1, 2}`, with `q`
outermost, equals the same sum with `q` innermost. -/
theorem sumComm7Demo :
    (∑ q ∈ ({0, 1} : Finset ℕ), ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ),
      ∑ m ∈ ({0, 1} : Finset ℕ), ∑ r ∈ ({0, 1} : Finset ℕ), ∑ n ∈ ({0, 1, 2} : Finset ℕ),
      ∑ s ∈ ({0, 1, 2} : Finset ℕ), (q + a + b + m + r + n + s : ℤ)) =
    ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ),
      ∑ r ∈ ({0, 1} : Finset ℕ), ∑ n ∈ ({0, 1, 2} : Finset ℕ), ∑ s ∈ ({0, 1, 2} : Finset ℕ),
      ∑ q ∈ ({0, 1} : Finset ℕ), (q + a + b + m + r + n + s : ℤ) :=
  sum_comm7 _ _ _ _ _

/-- Both sides of that rearrangement evaluate to `1296`: five indices contribute `144` each
and the two indices running over three values contribute `288` each. -/
theorem sumComm7DemoValue :
    (∑ q ∈ ({0, 1} : Finset ℕ), ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ),
      ∑ m ∈ ({0, 1} : Finset ℕ), ∑ r ∈ ({0, 1} : Finset ℕ), ∑ n ∈ ({0, 1, 2} : Finset ℕ),
      ∑ s ∈ ({0, 1, 2} : Finset ℕ), (q + a + b + m + r + n + s : ℤ)) = 1296 := by
  decide

/-- The product of two three-fold sums, each of `a + m + n`, expands to the six-fold sum. -/
theorem sum3MulSum3Demo :
    (∑ a ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ), ∑ n ∈ ({0} : Finset ℕ),
        ((a + m + n : ℕ) : ℤ)) *
      (∑ b ∈ ({0, 1} : Finset ℕ), ∑ r ∈ ({0, 1} : Finset ℕ), ∑ s ∈ ({0} : Finset ℕ),
        ((b + r + s : ℕ) : ℤ)) =
    ∑ a ∈ ({0, 1} : Finset ℕ), ∑ b ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ),
      ∑ r ∈ ({0, 1} : Finset ℕ), ∑ n ∈ ({0} : Finset ℕ), ∑ s ∈ ({0} : Finset ℕ),
        ((a + m + n : ℕ) : ℤ) * ((b + r + s : ℕ) : ℤ) :=
  sum3_mul_sum3 _ _ _ _ _

/-- Both sides of that expansion evaluate to `16`: each factor is `0 + 1 + 1 + 2`. -/
theorem sum3MulSum3DemoValue :
    (∑ a ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ), ∑ n ∈ ({0} : Finset ℕ),
        ((a + m + n : ℕ) : ℤ)) *
      (∑ b ∈ ({0, 1} : Finset ℕ), ∑ r ∈ ({0, 1} : Finset ℕ), ∑ s ∈ ({0} : Finset ℕ),
        ((b + r + s : ℕ) : ℤ)) = 16 := by
  decide

/-- The triangle inequality on the six-fold sum of `a - m` over `A = B = {0, 1}`, `C = {0}`:
the left side is `0` and the right side is `8`. -/
theorem normSum6LeDemo :
    ‖∑ a ∈ ({0, 1} : Finset ℕ), ∑ _b ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ),
      ∑ _r ∈ ({0, 1} : Finset ℕ), ∑ _n ∈ ({0} : Finset ℕ), ∑ _s ∈ ({0} : Finset ℕ),
      ((a - m : ℤ) : ℂ)‖ ≤
    ∑ a ∈ ({0, 1} : Finset ℕ), ∑ _b ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ),
      ∑ _r ∈ ({0, 1} : Finset ℕ), ∑ _n ∈ ({0} : Finset ℕ), ∑ _s ∈ ({0} : Finset ℕ),
      ‖((a - m : ℤ) : ℂ)‖ :=
  norm_sum6_le {0, 1} {0, 1} {0} fun a _b m _r _n _s => ((a - m : ℤ) : ℂ)

/-- Both sides of that instance, evaluated: `0` and `8`. -/
theorem normSum6LeDemoValue :
    ‖∑ a ∈ ({0, 1} : Finset ℕ), ∑ _b ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ),
      ∑ _r ∈ ({0, 1} : Finset ℕ), ∑ _n ∈ ({0} : Finset ℕ), ∑ _s ∈ ({0} : Finset ℕ),
      ((a - m : ℤ) : ℂ)‖ = 0 ∧
    ∑ a ∈ ({0, 1} : Finset ℕ), ∑ _b ∈ ({0, 1} : Finset ℕ), ∑ m ∈ ({0, 1} : Finset ℕ),
      ∑ _r ∈ ({0, 1} : Finset ℕ), ∑ _n ∈ ({0} : Finset ℕ), ∑ _s ∈ ({0} : Finset ℕ),
      ‖((a - m : ℤ) : ℂ)‖ = 8 := by
  constructor
  · simp
  · simp
    norm_num

/-! ### Hyperbolic cutoff -/

/-- Over `m ∈ [1, 6]`, the columns `2 m ≤ 6` and `3 m ≤ 6` meet in `[1, 2]`. -/
theorem filterCommonSupportDemo :
    (Finset.Icc (1 : ℕ) 6).filter (fun m => m * 2 ≤ 6 ∧ m * 3 ≤ 6) = Finset.Icc 1 2 :=
  filter_common_support 6 1 6 2 3 (by norm_num)

/-- The common support is the two-point set `{1, 2}`. -/
theorem filterCommonSupportDemoValue :
    ((Finset.Icc 1 6).filter (fun m => m * 2 ≤ 6 ∧ m * 3 ≤ 6) : Finset ℕ) = {1, 2} := by
  decide

/-- The cutoff correlation identity on that instance: both sides equal `5`. -/
theorem cutoffCorrelationDemo :
    (∑ m ∈ Finset.Icc (1 : ℕ) 6,
      (if m * 2 ≤ 6 then (m : ℂ) else 0) * conj (if m * 3 ≤ 6 then (m : ℂ) else 0)) = 5 := by
  rw [cutoff_correlation 6 1 6 2 3 (by norm_num) (fun m : ℕ => (m : ℂ))
    (fun m : ℕ => (m : ℂ))]
  norm_num [Finset.sum_Icc_succ_top]

/-! ### Bilinear energy with a constant row cap -/

/-- On the all-ones `2 × 2` matrix every correlation row sums to `4`. -/
theorem normBilinearSqLeEnergyDemo :
    ‖∑ _m : Fin 2, (1 : ℂ) * ∑ _n : Fin 2, (1 : ℂ) * 1‖ ^ 2 ≤
      (∑ _m : Fin 2, ‖(1 : ℂ)‖ ^ 2) * 4 * (∑ _n : Fin 2, ‖(1 : ℂ)‖ ^ 2) :=
  norm_bilinear_sq_le_energy Finset.univ Finset.univ (fun _ => 1) (fun _ => 1) (fun _ _ => 1) 4
    (by
      intro _ _
      simp
      norm_num)

/-- Both sides of that bound equal `16`: the bound is attained. -/
theorem normBilinearSqLeEnergyDemoValue :
    ‖∑ _m : Fin 2, (1 : ℂ) * ∑ _n : Fin 2, (1 : ℂ) * 1‖ ^ 2 = 16 ∧
      (∑ _m : Fin 2, ‖(1 : ℂ)‖ ^ 2) * 4 * (∑ _n : Fin 2, ‖(1 : ℂ)‖ ^ 2) = 16 := by
  constructor
  · simp
    norm_num
  · simp
    norm_num

/-! ### von Mangoldt column energy -/

/-- The von Mangoldt values on `(0, 5]` are `log 2`, `log 3`, `log 2`, `log 5`. -/
theorem mangoldtColumnDemoValues :
    (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 ∧
      (ArithmeticFunction.vonMangoldt 3 : ℝ) = Real.log 3 ∧
      (ArithmeticFunction.vonMangoldt 4 : ℝ) = Real.log 2 ∧
      (ArithmeticFunction.vonMangoldt 5 : ℝ) = Real.log 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  · exact ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  · have h : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num)]
    exact ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)
  · exact ArithmeticFunction.vonMangoldt_apply_prime (by norm_num)

/-- The second moment over `(0, 5]` is at most `5 (log 5)²`. -/
theorem mangoldtColumnEnergyLeDemo :
    (∑ n ∈ Finset.Ioc 0 5, ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ^ 2) ≤
      (5 : ℝ) * (Real.log 5) ^ 2 :=
  mangoldt_column_energy_le 0 5

/-! ### Powerset moment -/

/-- On `{1, 2}` with `g i = i` and `l i = 1`, the left side of the moment identity is `7`. -/
theorem powersetMomentDemo :
    (∑ t ∈ ({1, 2} : Finset ℕ).powerset, (∏ i ∈ t, (i : ℝ)) * (∑ _i ∈ t, (1 : ℝ))) = 7 := by
  rw [powerset_moment {1, 2} (fun i => (i : ℝ)) (fun _ => 1) (by
    intro i hi
    have hi12 : i = 1 ∨ i = 2 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hi
    rcases hi12 with rfl | rfl <;> norm_num)]
  norm_num

/-- The right side of the identity on that instance: `6 * (1/2 + 2/3) = 7`. -/
theorem powersetMomentDemoValue :
    (∏ i ∈ ({1, 2} : Finset ℕ), (1 + (i : ℝ))) *
      (∑ i ∈ ({1, 2} : Finset ℕ), (i : ℝ) / (1 + (i : ℝ)) * (1 : ℝ)) = 7 := by
  norm_num

/-! ### Binomial tangent bound -/

/-- At `A = 2`, `B = 5`, `n = 3`: `5 * 3 + 10 ≤ 3 + 5 * 5`. -/
theorem chooseKeyPointwiseDemo :
    Nat.choose 5 (2 - 1) * 3 + Nat.choose 5 2 ≤ Nat.choose 3 2 + Nat.choose 5 (2 - 1) * 5 :=
  choose_key_pointwise 2 5 (by norm_num) (by norm_num) 3

/-- Both sides of that bound, evaluated: `25 ≤ 28`. -/
theorem chooseKeyPointwiseDemoValue :
    Nat.choose 5 (2 - 1) * 3 + Nat.choose 5 2 = 25 ∧
      Nat.choose 3 2 + Nat.choose 5 (2 - 1) * 5 = 28 := by
  constructor
  · decide
  · decide

/-- At `A = 2`, `B = 5`, `n = 7`, past the anchor: `5 * 7 + 10 ≤ 21 + 25`. -/
theorem chooseKeyPointwiseDemoFar :
    Nat.choose 5 (2 - 1) * 7 + Nat.choose 5 2 ≤ Nat.choose 7 2 + Nat.choose 5 (2 - 1) * 5 :=
  choose_key_pointwise 2 5 (by norm_num) (by norm_num) 7

/-- Both sides of that bound, evaluated: `45 ≤ 46`. -/
theorem chooseKeyPointwiseDemoFarValue :
    Nat.choose 5 (2 - 1) * 7 + Nat.choose 5 2 = 45 ∧
      Nat.choose 7 2 + Nat.choose 5 (2 - 1) * 5 = 46 := by
  constructor
  · decide
  · decide

/-! ### Indicator split of an interval integral -/

/-- The constant `1` on `[0, 2]` splits along `[0, 1)` and its complement; both sides are `2`. -/
theorem indicatorIntegralSplitDemo :
    (∫ x in 0..2, (Set.Ico 0 1).indicator (fun _ : ℝ => (1 : ℂ)) x) +
        (∫ x in 0..2, (Set.Ico 0 1)ᶜ.indicator (fun _ : ℝ => (1 : ℂ)) x) = 2 := by
  rw [indicator_integral_split (f := fun _ : ℝ => (1 : ℂ)) (s := Set.Ico 0 1)
    measurableSet_Ico (by simp)]
  simp

end GoldbachCircleToolkit.SextupleSumDemo
