/-
Worked numerical examples for `RotatedSquareContainmentKit` (pure Mathlib).

Every public lemma of the kit is instantiated with concrete numbers: the Pythagorean scaling
`A = 3`, `B = 4`, `D = 5` (so the corner margin is `(3 + 4) / (2 * 5) = 7/10`), the unit
orientation `(a, b) = (3/5, 4/5)` (a rotation by `arctan(4/3) ≈ 53.13°`), and two axis-aligned
unit squares whose centres are two units apart.
-/
import GoldbachCircleToolkit.RotatedSquareContainmentKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.RotatedSquareContainment

/-- `A = 3`, `B = 4`, `D = 5`: the linear form `(3 * u - 4 * v) / 5` stays in `[0, L]` on the unit
square exactly when the centre keeps the margin `(3 + 4) / (2 * 5) = 7/10`. -/
theorem scaledBoxExtremaDemo (x L : ℝ) :
    (∀ u v : ℝ, inUnitSquare u v →
        0 ≤ x + (3 * u - 4 * v) / 5 ∧ x + (3 * u - 4 * v) / 5 ≤ L) ↔
      (7 : ℝ) / 10 ≤ x ∧ x ≤ L - 7 / 10 := by
  have h := scaled_box_extrema (A := 3) (B := 4) (D := 5) (x := x) (L := L)
    (by norm_num) (by norm_num) (by norm_num)
  have hR : (3 + 4) / (2 * 5 : ℝ) = 7 / 10 := by norm_num
  rw [hR] at h
  exact h

/-- The same margin on both axes: `(3 * u - 4 * v) / 5` and `(4 * u + 3 * v) / 5` stay in `[0, L]`
exactly when both coordinates of the centre keep the margin `7/10`. -/
theorem scaledBoxTwoAxesDemo (x y L : ℝ) :
    (∀ u v : ℝ, inUnitSquare u v →
        0 ≤ x + (3 * u - 4 * v) / 5 ∧ x + (3 * u - 4 * v) / 5 ≤ L ∧
        0 ≤ y + (4 * u + 3 * v) / 5 ∧ y + (4 * u + 3 * v) / 5 ≤ L) ↔
      (7 : ℝ) / 10 ≤ x ∧ x ≤ L - 7 / 10 ∧ (7 : ℝ) / 10 ≤ y ∧ y ≤ L - 7 / 10 := by
  have h := scaled_box_two_axes (A := 3) (B := 4) (D := 5) (x := x) (y := y) (L := L)
    (by norm_num) (by norm_num) (by norm_num)
  have hR : (3 + 4) / (2 * 5 : ℝ) = 7 / 10 := by norm_num
  rw [hR] at h
  exact h

/-- The unit square rotated by `(3/5, 4/5)` fits in the frame `[0, 7/5]²` shifted by
`(7/10, 7/10)` exactly; all four margins are `|3/5| + |4/5| = 7/5`. -/
theorem rotatedSquareContainmentDemo :
    (∀ u v : ℝ, inUnitSquare u v →
        0 ≤ 7 / 10 + 3 / 5 * u - 4 / 5 * v ∧ 7 / 10 + 3 / 5 * u - 4 / 5 * v ≤ 7 / 5 ∧
        0 ≤ 7 / 10 + 4 / 5 * u + 3 / 5 * v ∧ 7 / 10 + 4 / 5 * u + 3 / 5 * v ≤ 7 / 5) ↔
      |(3 : ℝ) / 5| + |4 / 5| ≤ 2 * (7 / 10) ∧ |(3 : ℝ) / 5| + |4 / 5| ≤ 2 * (7 / 5 - 7 / 10) ∧
        |(3 : ℝ) / 5| + |4 / 5| ≤ 2 * (7 / 10) ∧
          |(3 : ℝ) / 5| + |4 / 5| ≤ 2 * (7 / 5 - 7 / 10) := by
  have h := rotated_square_containment (x := 7 / 10) (y := 7 / 10) (s := 7 / 5)
    (a := 3 / 5) (b := 4 / 5) (by norm_num)
  exact h

/-- The bound above is attained: `|3/5| + |4/5| = 2 * (7/10) = 7/5`. -/
theorem rotatedSquareContainmentSharpDemo :
    |(3 : ℝ) / 5| + |4 / 5| = 2 * (7 / 10) := by norm_num

/-- The interior point `(X, Y) = (2/5, 0)` of the square rotated by `(3/5, 4/5)` has rotated
coordinates `(6/25, -8/25)`, both below `1/2` in absolute value, so its displacement along
`(1, 0)` is bounded by `projectionRadius (3/5) (4/5) 1 0 = 7/10`. -/
theorem projectionInteriorBoundDemo : |(2 : ℝ) / 5| < 7 / 10 := by
  have h := projection_interior_bound (x := 0) (y := 0) (a := 3 / 5) (b := 4 / 5)
    (u := 1) (v := 0) (X := 2 / 5) (Y := 0)
    (by norm_num) (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  have hr : projectionRadius (3 / 5) (4 / 5) 1 0 = 7 / 10 := by norm_num [projectionRadius]
  rw [hr] at h
  simpa using h

/-- Two axis-aligned unit squares with centres `(0, 0)` and `(2, 0)`: both projection radii on the
axis `(1, 0)` are `1/2`, and `1/2 + 1/2 = 1 ≤ 2`, so no point is interior to both squares. -/
theorem separationCertificateDemo :
    ∀ X Y : ℝ, |X| < 1 / 2 → |Y| < 1 / 2 → ¬ (|X - 2| < 1 / 2 ∧ |Y| < 1 / 2) := by
  have h := separation_certificate (x := 0) (y := 0) (a := 1) (b := 0) (z := 2) (w := 0)
    (c := 1) (d := 0) (u := 1) (v := 0) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by norm_num [projectionRadius])
  simpa using h

/-- The coordinate form of the same certificate: two interior points of those squares, one taken
from each, cannot coincide. -/
theorem axisDotCertificateDemo :
    ∀ i j m n : ℝ, |i| < 1 / 2 → |j| < 1 / 2 → |m| < 1 / 2 → |n| < 1 / 2 →
      ((i, j) : ℝ × ℝ) ≠ (2 + m, n) := by
  intro i j m n hi hj hm hn
  have h := axis_dot_certificate (a := 1) (b := 0) (c := 1) (s := 0) (k := 1) (l := 0)
    (x := 0) (y := 0) (u := 2) (v := 0) (i := i) (j := j) (m := m) (n := n)
    hi hj hm hn (by norm_num [projectionRadius]) (by norm_num [projectionRadius])
    (by norm_num [projectionRadius])
  simpa using h

end GoldbachCircleToolkitExamples
