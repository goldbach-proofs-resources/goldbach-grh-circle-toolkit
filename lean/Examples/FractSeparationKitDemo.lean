import GoldbachCircleToolkit.FractSeparationKit

/-!
# Examples for `FractSeparationKit`

Concrete instances of the separation bound: `q = 3` with `α = 1 / 3`, `q = 5` with
`α = 2 / 5`, and `q = 101` with `α = 1 / 101`. Each theorem applies one of the named kit
lemmas and then evaluates the fractional part numerically with `norm_num`.

The kit is a distillation of repeated Apache-2.0 upstream proofs; see
`docs/attribution.d/FractSeparationKit.md`. Apache-2.0; Mathlib only.
-/

open GoldbachCircleToolkit.FractSeparation

namespace GoldbachCircleToolkitExamples.FractSeparation

/-- `q = 3`, `a = 1`, `α = 1 / 3`, `h = 1`: the distance to `ℤ` is at least `1 / 6`. -/
theorem separation_q3_p1 :
    (1 : ℝ) / 6 ≤ |(1 : ℝ) / 3 * 1 - 0| := by
  have h := separation_of_rational_approximation (1 / 3 : ℝ) 1 3 (by norm_num)
    isCoprime_one_left (by norm_num) 1 (by norm_num) (by norm_num) 0
  convert h using 1 <;> norm_num

/-- `q = 3`, `a = 1`, `α = 1 / 3`, `h = 1`: `fract (α * h) = 1 / 3`, so it is `1 / 6` away
from `0`. -/
theorem from_zero_q3_p1 :
    (1 : ℝ) / 6 ≤ Int.fract ((1 : ℝ) / 3) := by
  have h := fract_separation_from_zero (1 / 3 : ℝ) 1 3 (by norm_num) isCoprime_one_left
    (by norm_num) 1 (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

/-- `q = 3`, `α = 1 / 3`, `h = 1`: the same point is `1 / 6` away from both `0` and `1`. -/
theorem endpoints_q3_p1 :
    (1 : ℝ) / 6 ≤ Int.fract ((1 : ℝ) / 3) ∧
      (1 : ℝ) / 6 ≤ 1 - Int.fract ((1 : ℝ) / 3) := by
  obtain ⟨h1, h2⟩ := fract_separation_endpoints (1 / 3 : ℝ) 1 3 (by norm_num)
    isCoprime_one_left (by norm_num) 1 (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩ <;> norm_num at h1 h2 ⊢

/-- `q = 5`, `a = 2`, `α = 2 / 5`, `m = 1`, `n = 0`: the two fractional parts differ by at
least `1 / 10`. -/
theorem separation_q5_p2 :
    (1 : ℝ) / 10 ≤
      |Int.fract ((2 : ℝ) / 5 * 1) - Int.fract ((2 : ℝ) / 5 * 0)| := by
  have h := fract_separation (2 / 5 : ℝ) 2 5 (by norm_num)
    (by norm_num : IsCoprime (2 : ℤ) 5) (by norm_num) 1 0 (by norm_num) (by norm_num)
  convert h using 1 <;> norm_num

/-- `q = 3`, `α = 1 / 3`: consecutive indices `0` and `1` are separated by `1 / 6`. -/
theorem adjacent_q3_p1 :
    (1 : ℝ) / 6 ≤
      |Int.fract ((1 : ℝ) / 3 * ((0 + 1 : ℤ) : ℝ)) -
        Int.fract ((1 : ℝ) / 3 * (0 : ℝ))| := by
  have h := fract_separation_adjacent (1 / 3 : ℝ) 1 3 (by norm_num) isCoprime_one_left
    (by norm_num) (by norm_num) 0
  convert h using 1 <;> norm_num

/-- `q = 101`, `a = 1`, `α = 1 / 101`, `h = 50`: a large denominator still gives the bound
`1 / 202`, while `fract (α * h) = 50 / 101`. -/
theorem from_zero_q101_p1 :
    (1 : ℝ) / 202 ≤ Int.fract ((1 : ℝ) / 101 * 50) := by
  have h := fract_separation_from_zero (1 / 101 : ℝ) 1 101 (by norm_num)
    isCoprime_one_left (by norm_num) 50 (by norm_num) (by norm_num)
  convert h using 1; norm_num

end GoldbachCircleToolkitExamples.FractSeparation
