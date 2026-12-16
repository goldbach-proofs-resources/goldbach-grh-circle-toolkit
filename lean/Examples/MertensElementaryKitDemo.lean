import GoldbachCircleToolkit.MertensElementaryKit

/-!
# End-to-end demo for `MertensElementaryKit`

The kit is read on small cases.

* At `x = 6` the von Mangoldt average `∑ d ≤ 6, Λ d * ⌊6 / d⌋` is `log 720 = log (6!)`.
* The prime series `E₁` is at least its first term `log 2 / 2`.
* The Mertens bounds are read at `x = 10` and `x = 100`, and the tail integral at `x = 2`.
-/

namespace GoldbachCircleToolkit.MertensElementaryDemo

open Finset MertensElementary

/-- At `x = 6`: `0 * 6 + (log 2) * 3 + (log 3) * 2 + (log 2) * 1 + (log 5) * 1 + 0 * 1 = log 720`. -/
theorem mertensElementaryDemo_sum_log_eq_sum_mangoldt :
    ∑ d ∈ Ioc (0 : ℕ) 6, ArithmeticFunction.vonMangoldt d * (6 / d : ℕ) = Real.log 720 := by
  have h : ∑ n ∈ Ioc (0 : ℕ) 6, (Real.log n : ℝ) =
      ∑ d ∈ Ioc (0 : ℕ) 6, ArithmeticFunction.vonMangoldt d * ⌊(6 : ℝ) / (d : ℝ)⌋₊ := by
    simpa using sum_log_eq_sum_mangoldt (x := (6 : ℝ))
  rw [Real.sum_log_eq_log_factorial] at h
  have hfloor : ∀ d : ℕ, ⌊(6 : ℝ) / (d : ℝ)⌋₊ = 6 / d := by
    intro d
    have h1 : ⌊(6 : ℝ) / (d : ℝ)⌋₊ = ⌊(6 : ℝ)⌋₊ / d := Nat.floor_div_natCast (6 : ℝ) d
    rw [h1]
    exact congrArg (fun n => n / d) (Nat.floor_natCast 6)
  simp_rw [hfloor] at h
  have hf : (6 : ℕ).factorial = 720 := by decide
  rw [hf] at h
  linarith

/-- The prime series `E₁` is at least the contribution of the prime `2`. -/
theorem mertensElementaryDemo_E₁_ge : Real.log 2 / 2 ≤ E₁ := by
  have h := E₁_summable.sum_le_tsum ({2} : Finset ℕ) (fun p _ ↦ E₁_summand_nonneg p)
  simp only [Finset.sum_singleton, Nat.prime_two, ite_true] at h
  norm_num at h
  exact h

/-- Mertens' bound for `∑ Λ d / d` at `x = 10`. -/
theorem mertensElementaryDemo_sum_mangoldt_div :
    |∑ d ∈ Ioc (0 : ℕ) 10, ArithmeticFunction.vonMangoldt d / (d : ℝ) - Real.log 10| ≤ Real.log 4 + 4 := by
  simpa using sum_mangoldt_div_eq_log (x := 10) (by norm_num)

/-- Mertens' second theorem for `∑ log p / p` at `x = 100`. -/
theorem mertensElementaryDemo_sum_log_prime_div :
    |(∑ p ∈ Ioc (0 : ℕ) 100 with p.Prime, Real.log p / (p : ℝ)) - Real.log 100| ≤ Real.log 4 + 4 := by
  simpa using sum_log_prime_div_eq_log (x := 100) (by norm_num)

/-- The tail integral of `1 / (t * log t ^ 2)` beyond `2` is `1 / log 2`. -/
theorem mertensElementaryDemo_integ_div_mul_log_sq :
    ∫ t in Set.Ioi 2, (1 : ℝ) / (t * Real.log t ^ 2) = 1 / Real.log 2 :=
  integ_div_mul_log_sq 1 (by norm_num)

end GoldbachCircleToolkit.MertensElementaryDemo
