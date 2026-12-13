import GoldbachCircleToolkit.CubicDefectModulusKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.CubicDefectModulus

/-! ## Worked examples for `CubicDefectModulusKit`

The triples `(1, 2, 10)` and `(4, 6, 9)` have equal cube sums, `1009`, and index sums `13`
and `19`.  This pair is both the smallest instance of the defect phenomenon and the
sharpness witness: its defect is `-6`, a nonzero multiple of the maximal modulus `6`.

The examples run the kit end to end: the point congruence `six_dvd_cube_sub_self`, the
maximality theorem `dvd_cube_sub_self_iff` (used below to refute `q = 4`), the defect
theorem `six_dvd_defect`, its existential form `eq_cubes_defect_mem_six`, the sharpness
witness `defect_six_attained` and the empty-band lemma `no_six_multiple_in_band`. -/

/-- The point congruence at `x = 100`: `6 ∣ 100 ^ 3 - 100`, i.e. `6 ∣ 999900`. -/
theorem cubicDefectModulusPointwiseDemo :
    (6 : ℤ) ∣ (100 : ℤ) ^ 3 - 100 :=
  six_dvd_cube_sub_self 100

/-- `4` is **not** a universal modulus: `dvd_cube_sub_self_iff` reduces the claim to
`4 ∣ 6`, which is false.  Together with `six_dvd_cube_sub_self` this pins the universal
modulus at `6`. -/
theorem cubicDefectModulusFourIsNotUniversalDemo :
    ¬ ∀ x : ℤ, (4 : ℤ) ∣ x ^ 3 - x := by
  rw [dvd_cube_sub_self_iff]
  norm_num

/-- The defect theorem on the concrete pair: equal cube sums of `(1, 2, 10)` and
`(4, 6, 9)` force `6 ∣ 13 - 19`, i.e. `6 ∣ -6`. -/
theorem cubicDefectModulusDemo :
    (6 : ℤ) ∣ ((1 + 2 + 10 : ℤ) - (4 + 6 + 9)) :=
  six_dvd_defect (a := 1) (b := 2) (c := 10) (x := 4) (y := 6) (z := 9) (by decide)

/-- The same pair through the existential form, with the witness `k = -1`. -/
theorem cubicDefectModulusDefectMemSixDemo :
    ∃ k : ℤ, (1 + 2 + 10 : ℤ) - (4 + 6 + 9) = 6 * k :=
  eq_cubes_defect_mem_six 1 2 10 4 6 9 (by decide)

/-- The sharpness witness: the defect `-6` is really attained, so no modulus larger than
`6` can divide every defect. -/
theorem cubicDefectModulusSharpnessDemo :
    (1 + 2 + 10 : ℤ) - (4 + 6 + 9) = -6 :=
  defect_six_attained.2

/-- The half-open band `[3, 6)` contains no multiple of `6`, so a collision count whose
defect was restricted to that band is empty. -/
theorem cubicDefectModulusEmptyBandDemo :
    ∀ k : ℤ, ¬ (3 ≤ 6 * k ∧ 6 * k < 2 * 3) := by
  intro k h
  exact no_six_multiple_in_band 3 k (by norm_num) (by norm_num) h.1 h.2

end GoldbachCircleToolkitExamples
