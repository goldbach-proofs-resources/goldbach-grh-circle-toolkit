/-
Containment and separation criteria for a rotated unit square (pure Mathlib).

The layer is built on the closed unit square `inUnitSquare` (`|u| ≤ 1/2`, `|v| ≤ 1/2`) and on the
shadow half-width `projectionRadius a b u v = (|u * a + v * b| + |v * a - u * b|) / 2` of a unit
square rotated by the unit vector `(a, b)`, viewed in direction `(u, v)`.

* `scaled_box_extrema`, `scaled_box_two_axes`: for `A, B ≥ 0`, `D > 0` the translated forms
  `(A * u - B * v) / D` and `(B * u + A * v) / D` stay in `[0, L]` on the square exactly when the
  centre keeps the margin `(A + B) / (2 * D)`; `rotated_square_containment` is the sharp
  four-sided criterion for a unit-length rotation `(a, b)`, `a ^ 2 + b ^ 2 = 1`.
* `projection_interior_bound`: an interior point is displaced by strictly less than
  `projectionRadius a b u v` in every direction `(u, v) ≠ 0`; `separation_certificate` turns that
  into disjointness of two rotated squares whose radii add up to at most the gap between their
  centres, and `axis_dot_certificate` is its coordinate expansion.

Apart from the two original proofs just named, the lemmas and the two private helpers are adapted
from an Apache-2.0 square-packing development; the exact sources are listed in
`docs/attribution.d/RotatedSquareContainmentKit.md`.
-/
import Mathlib

namespace GoldbachCircleToolkit.RotatedSquareContainment

/-- The closed unit square `|u| ≤ 1 / 2`, `|v| ≤ 1 / 2` centred at the origin. -/
def inUnitSquare (u v : ℝ) : Prop := |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2

/-- Half-width of the shadow of a unit square rotated by the unit vector `(a, b)` on the direction
`(u, v)`, i.e. the maximal displacement along `(u, v)` of a point of the closed square. -/
noncomputable def projectionRadius (a b u v : ℝ) : ℝ := (|u * a + v * b| + |v * a - u * b|) / 2

/-- A coordinate of the closed unit square times a fixed coefficient lies between `±|c| / 2`. -/
private lemma abs_lin_half_bound (c w : ℝ) (hw : |w| ≤ 1 / 2) :
    -(|c| / 2) ≤ c * w ∧ c * w ≤ |c| / 2 := by
  have hmul : |c| * |w| ≤ |c| * (1 / 2) := mul_le_mul_of_nonneg_left hw (abs_nonneg c)
  have habs : |c * w| ≤ |c| / 2 := by
    rw [abs_mul]
    linarith
  exact abs_le.1 habs

/-- A two-term linear form on coordinates of the open unit square is strictly smaller than the
average of the absolute coefficients. -/
private lemma abs_dot_lt_half (p q t₁ t₂ : ℝ)
    (ht₁ : |t₁| < 1 / 2) (ht₂ : |t₂| < 1 / 2) (hpq : 0 < (|p| + |q|) / 2) :
    |p * t₁ + q * t₂| < (|p| + |q|) / 2 := by
  have htri : |p * t₁ + q * t₂| ≤ |p| * |t₁| + |q| * |t₂| := by
    calc |p * t₁ + q * t₂| ≤ |p * t₁| + |q * t₂| := abs_add_le _ _
      _ = |p| * |t₁| + |q| * |t₂| := by rw [abs_mul, abs_mul]
  have hstrict : |p| * |t₁| + |q| * |t₂| < (|p| + |q|) / 2 := by
    have hpq' : 0 < |p| + |q| := by linarith
    rcases eq_or_lt_of_le (abs_nonneg p) with hp | hp
    · have hp' : |p| = 0 := hp.symm
      have hqpos : 0 < |q| := by rw [hp'] at hpq'; linarith
      have h1 : |q| * |t₂| < |q| * (1 / 2) := mul_lt_mul_of_pos_left ht₂ hqpos
      rw [hp']
      nlinarith [h1]
    · have h1 : |p| * |t₁| < |p| * (1 / 2) := mul_lt_mul_of_pos_left ht₁ hp
      have h2 : |q| * |t₂| ≤ |q| * (1 / 2) := mul_le_mul_of_nonneg_left ht₂.le (abs_nonneg q)
      nlinarith [h1, h2]
  linarith

/-- Exact corner bound: `(A * u - B * v) / D` stays inside `[0, L]` on the whole square exactly when
the centre keeps the margin `(A + B) / (2 * D)` on both sides. -/
lemma scaled_box_extrema {A B D x L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D) :
    (∀ u v : ℝ, inUnitSquare u v →
        0 ≤ x + (A * u - B * v) / D ∧ x + (A * u - B * v) / D ≤ L) ↔
      (A + B) / (2 * D) ≤ x ∧ x ≤ L - (A + B) / (2 * D) := by
  have hD0 : (0 : ℝ) < D := hD
  have h2D : (0 : ℝ) < 2 * D := by linarith
  constructor
  · intro h
    have hneg : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num
    have hpos : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
    have e1 := h (-(1 / 2)) (1 / 2) ⟨hneg, hpos⟩
    have e2 := h (1 / 2) (-(1 / 2)) ⟨hpos, hneg⟩
    have h1 : (-x) * D ≤ A * (-(1 / 2)) - B * (1 / 2) :=
      (le_div_iff₀ hD0).1 (by linarith [e1.1])
    have h2 : A * (1 / 2) - B * (-(1 / 2)) ≤ (L - x) * D :=
      (div_le_iff₀ hD0).1 (by linarith [e2.2])
    constructor
    · rw [div_le_iff₀ h2D]
      nlinarith
    · have g : (A + B) / (2 * D) ≤ L - x := by
        rw [div_le_iff₀ h2D]
        nlinarith
      linarith
  · rintro ⟨hx1, hx2⟩ u v ⟨hu, hv⟩
    rw [abs_le] at hu hv
    have Au1 : A * (-(1 / 2)) ≤ A * u := mul_le_mul_of_nonneg_left hu.1 hA
    have Au2 : A * u ≤ A * (1 / 2) := mul_le_mul_of_nonneg_left hu.2 hA
    have Bv1 : B * (-(1 / 2)) ≤ B * v := mul_le_mul_of_nonneg_left hv.1 hB
    have Bv2 : B * v ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left hv.2 hB
    have hx1' : A + B ≤ x * (2 * D) := (div_le_iff₀ h2D).1 hx1
    have hx2' : A + B ≤ (L - x) * (2 * D) := (div_le_iff₀ h2D).1 (by linarith [hx2])
    constructor
    · have hlow := (le_div_iff₀ hD0).2 (show (-x) * D ≤ A * u - B * v by nlinarith)
      linarith
    · have hupp := (div_le_iff₀ hD0).2 (show A * u - B * v ≤ (L - x) * D by nlinarith)
      linarith

/-- The same corner bound on both axes at once: `(A * u - B * v) / D` and `(B * u + A * v) / D` stay
inside `[0, L]` exactly when the centre is `(A + B) / (2 * D)` away from the boundary in both. -/
lemma scaled_box_two_axes {A B D x y L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 < D) :
    (∀ u v : ℝ, inUnitSquare u v →
        0 ≤ x + (A * u - B * v) / D ∧ x + (A * u - B * v) / D ≤ L ∧
        0 ≤ y + (B * u + A * v) / D ∧ y + (B * u + A * v) / D ≤ L) ↔
      (A + B) / (2 * D) ≤ x ∧ x ≤ L - (A + B) / (2 * D) ∧
      (A + B) / (2 * D) ≤ y ∧ y ≤ L - (A + B) / (2 * D) := by
  have hD_ne : D ≠ 0 := hD.ne'
  constructor
  · intro h
    have hpos : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
    have hneg : |(-1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
    have h1 := (h (-1 / 2) (1 / 2) ⟨hneg, hpos⟩).1
    have h2 := (h (1 / 2) (-1 / 2) ⟨hpos, hneg⟩).2.1
    have h3 := (h (-1 / 2) (-1 / 2) ⟨hneg, hneg⟩).2.2.1
    have h4 := (h (1 / 2) (1 / 2) ⟨hpos, hpos⟩).2.2.2
    have eq1 : x + (A * (-1 / 2) - B * (1 / 2)) / D = x - (A + B) / (2 * D) := by
      field_simp; ring
    have eq2 : x + (A * (1 / 2) - B * (-1 / 2)) / D = x + (A + B) / (2 * D) := by
      field_simp; ring
    have eq3 : y + (B * (-1 / 2) + A * (-1 / 2)) / D = y - (A + B) / (2 * D) := by
      field_simp; ring
    have eq4 : y + (B * (1 / 2) + A * (1 / 2)) / D = y + (A + B) / (2 * D) := by
      field_simp; ring
    rw [eq1] at h1
    rw [eq2] at h2
    rw [eq3] at h3
    rw [eq4] at h4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩ u v ⟨hu, hv⟩
    rcases abs_le.mp hu with ⟨hu1, hu2⟩
    rcases abs_le.mp hv with ⟨hv1, hv2⟩
    have hau1 : A * (-(1 / 2)) ≤ A * u := mul_le_mul_of_nonneg_left hu1 hA
    have hau2 : A * u ≤ A * (1 / 2) := mul_le_mul_of_nonneg_left hu2 hA
    have hbv1 : B * (-(1 / 2)) ≤ B * v := mul_le_mul_of_nonneg_left hv1 hB
    have hbv2 : B * v ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left hv2 hB
    have hbu1 : B * (-(1 / 2)) ≤ B * u := mul_le_mul_of_nonneg_left hu1 hB
    have hbu2 : B * u ≤ B * (1 / 2) := mul_le_mul_of_nonneg_left hu2 hB
    have hav1 : A * (-(1 / 2)) ≤ A * v := mul_le_mul_of_nonneg_left hv1 hA
    have hav2 : A * v ≤ A * (1 / 2) := mul_le_mul_of_nonneg_left hv2 hA
    have hR_pos : ((A + B) / 2) / D = (A + B) / (2 * D) := by
      field_simp
    have hR_neg : (-(A + B) / 2) / D = -((A + B) / (2 * D)) := by
      field_simp
    have hd1_lo : -((A + B) / (2 * D)) ≤ (A * u - B * v) / D := by
      rw [← hR_neg]
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    have hd1_hi : (A * u - B * v) / D ≤ (A + B) / (2 * D) := by
      rw [← hR_pos]
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    have hd2_lo : -((A + B) / (2 * D)) ≤ (B * u + A * v) / D := by
      rw [← hR_neg]
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    have hd2_hi : (B * u + A * v) / D ≤ (A + B) / (2 * D) := by
      rw [← hR_pos]
      exact div_le_div_of_nonneg_right (by linarith) hD.le
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Sharp containment criterion: the square rotated by the unit vector `(a, b)` fits in the
translate of `[0, s]²` with corner `(x, y)` exactly when `|a| + |b|` respects all four margins. -/
lemma rotated_square_containment {a b x y s : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    (∀ u v : ℝ, inUnitSquare u v →
        0 ≤ x + a * u - b * v ∧ x + a * u - b * v ≤ s ∧
        0 ≤ y + b * u + a * v ∧ y + b * u + a * v ≤ s) ↔
      |a| + |b| ≤ 2 * x ∧ |a| + |b| ≤ 2 * (s - x) ∧
      |a| + |b| ≤ 2 * y ∧ |a| + |b| ≤ 2 * (s - y) := by
  -- `h` fixes the geometric reading (unit-length orientation); neither direction needs it.
  have _unit := h
  constructor
  · intro H
    have hneg : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num
    have hpos : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
    rcases H (-(1 / 2)) (-(1 / 2)) ⟨hneg, hneg⟩ with ⟨ha1, ha2, ha3, ha4⟩
    rcases H (-(1 / 2)) (1 / 2) ⟨hneg, hpos⟩ with ⟨hb1, hb2, hb3, hb4⟩
    rcases H (1 / 2) (-(1 / 2)) ⟨hpos, hneg⟩ with ⟨hc1, hc2, hc3, hc4⟩
    rcases H (1 / 2) (1 / 2) ⟨hpos, hpos⟩ with ⟨hd1, hd2, hd3, hd4⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [abs_of_nonneg ha, abs_of_nonpos hb]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro H u v ⟨hu, hv⟩
    have h1 : -(|a| / 2) ≤ a * u ∧ a * u ≤ |a| / 2 := abs_lin_half_bound a u hu
    have h2 : -(|b| / 2) ≤ b * v ∧ b * v ≤ |b| / 2 := abs_lin_half_bound b v hv
    have h3 : -(|b| / 2) ≤ b * u ∧ b * u ≤ |b| / 2 := abs_lin_half_bound b u hu
    have h4 : -(|a| / 2) ≤ a * v ∧ a * v ≤ |a| / 2 := abs_lin_half_bound a v hv
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
        H.1, H.2.1, H.2.2.1, H.2.2.2]

/-- A point whose rotated coordinates are both strictly inside the open unit square is displaced by
strictly less than `projectionRadius` in every non-zero direction `(u, v)`. -/
lemma projection_interior_bound {x y a b u v X Y : ℝ} (h : a ^ 2 + b ^ 2 = 1)
    (huv : u ≠ 0 ∨ v ≠ 0)
    (hX : |a * (X - x) + b * (Y - y)| < 1 / 2)
    (hY : |-b * (X - x) + a * (Y - y)| < 1 / 2) :
    |u * (X - x) + v * (Y - y)| < projectionRadius a b u v := by
  have hsq : (u * a + v * b) ^ 2 + (v * a - u * b) ^ 2 = u ^ 2 + v ^ 2 := by
    linear_combination (u ^ 2 + v ^ 2) * h
  have hne : u * a + v * b ≠ 0 ∨ v * a - u * b ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨hp0, hq0⟩ := hc
    rcases huv with hu | hv
    · apply hu
      linear_combination a * hp0 - b * hq0 - u * h
    · apply hv
      linear_combination b * hp0 + a * hq0 - v * h
  have hpos : 0 < (|u * a + v * b| + |v * a - u * b|) / 2 := by
    have hsum : 0 < |u * a + v * b| + |v * a - u * b| := by
      rcases hne with h₁ | h₁
      · nlinarith [abs_pos.mpr h₁, abs_nonneg (v * a - u * b)]
      · nlinarith [abs_pos.mpr h₁, abs_nonneg (u * a + v * b)]
    linarith
  have hkey : u * (X - x) + v * (Y - y) =
      (u * a + v * b) * (a * (X - x) + b * (Y - y)) +
        (v * a - u * b) * (-b * (X - x) + a * (Y - y)) := by
    linear_combination (-(u * (X - x) + v * (Y - y))) * h
  have hmain : |(u * a + v * b) * (a * (X - x) + b * (Y - y)) +
      (v * a - u * b) * (-b * (X - x) + a * (Y - y))| <
      (|u * a + v * b| + |v * a - u * b|) / 2 :=
    abs_dot_lt_half (u * a + v * b) (v * a - u * b)
      (a * (X - x) + b * (Y - y)) (-b * (X - x) + a * (Y - y)) hX hY hpos
  rw [projectionRadius, hkey]
  exact hmain

/-- Single-axis separation certificate: if the two shadow half-widths add up to at most the gap
between the centres along the non-zero direction `(u, v)`, the two open squares do not intersect. -/
lemma separation_certificate {x y a b z w c d u v : ℝ}
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) (huv : u ≠ 0 ∨ v ≠ 0)
    (hsep : projectionRadius a b u v + projectionRadius c d u v
              ≤ |u * (z - x) + v * (w - y)|) :
    ∀ X Y : ℝ, |a * (X - x) + b * (Y - y)| < 1 / 2 → |-b * (X - x) + a * (Y - y)| < 1 / 2 →
      ¬ (|c * (X - z) + d * (Y - w)| < 1 / 2 ∧ |-d * (X - z) + c * (Y - w)| < 1 / 2) := by
  intro X Y hX hY hother
  have h1 : |u * (X - x) + v * (Y - y)| < projectionRadius a b u v :=
    projection_interior_bound ha huv hX hY
  have h2 : |u * (X - z) + v * (Y - w)| < projectionRadius c d u v :=
    projection_interior_bound hc huv hother.1 hother.2
  have hsplit : u * (z - x) + v * (w - y) =
      (u * (X - x) + v * (Y - y)) + -(u * (X - z) + v * (Y - w)) := by
    ring
  have htri : |u * (z - x) + v * (w - y)| ≤
      |u * (X - x) + v * (Y - y)| + |u * (X - z) + v * (Y - w)| := by
    rw [hsplit]
    calc |(u * (X - x) + v * (Y - y)) + -(u * (X - z) + v * (Y - w))|
        ≤ |u * (X - x) + v * (Y - y)| + |-(u * (X - z) + v * (Y - w))| := abs_add_le _ _
      _ = |u * (X - x) + v * (Y - y)| + |u * (X - z) + v * (Y - w)| := by rw [abs_neg]
  linarith

/-- Coordinate expansion of the separation certificate: two interior points of two differently
rotated unit squares, isolated by the axis `(a, b)`, cannot coincide. -/
lemma axis_dot_certificate {a b c s k l x y u v i j m n : ℝ}
    (hi : |i| < 1 / 2) (hj : |j| < 1 / 2) (hm : |m| < 1 / 2) (hn : |n| < 1 / 2)
    (hr1 : 0 < projectionRadius c s a b) (hr2 : 0 < projectionRadius k l a b)
    (hsep : projectionRadius c s a b + projectionRadius k l a b ≤ a * (u - x) + b * (v - y)) :
    (x + c * i - s * j, y + s * i + c * j) ≠ (u + k * m - l * n, v + l * m + k * n) := by
  intro heq
  have hx : x + c * i - s * j = u + k * m - l * n := congrArg Prod.fst heq
  have hy : y + s * i + c * j = v + l * m + k * n := congrArg Prod.snd heq
  have hlt1 : (a * c + b * s) * i + (b * c - a * s) * j <
      (|a * c + b * s| + |b * c - a * s|) / 2 :=
    (abs_lt.1 (abs_dot_lt_half (a * c + b * s) (b * c - a * s) i j hi hj hr1)).2
  have hlt2 : (a * k + b * l) * (-m) + (b * k - a * l) * (-n) <
      (|a * k + b * l| + |b * k - a * l|) / 2 :=
    (abs_lt.1 (abs_dot_lt_half (a * k + b * l) (b * k - a * l) (-m) (-n)
      (by rwa [abs_neg]) (by rwa [abs_neg]) hr2)).2
  have hproj : a * (u - x) + b * (v - y) =
      ((a * c + b * s) * i + (b * c - a * s) * j) +
        ((a * k + b * l) * (-m) + (b * k - a * l) * (-n)) := by
    linear_combination -a * hx - b * hy
  simp only [projectionRadius] at hsep
  linarith

end GoldbachCircleToolkit.RotatedSquareContainment
