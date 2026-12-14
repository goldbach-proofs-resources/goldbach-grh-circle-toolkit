import Mathlib
import GoldbachCircleToolkit.GridSecantKit

/-!
# Worked numerical instances for `GridSecantKit`

Every public lemma of `GoldbachCircleToolkit.GridSecant` is exercised below on concrete
integer or `ZMod p` data.
-/

namespace Examples.GridSecantKitDemo

open GoldbachCircleToolkit.GridSecant
open GoldbachCircleToolkit.IncidenceCollinearity

/-- `det_shear` at `x = 2, y = 3, u = 4, v = 5, t = 1`: both sides equal `-2`. -/
theorem det_shear_demo : (2 : ℤ) * (5 + 1 * 4) - (3 + 1 * 2) * 4 = 2 * 5 - 3 * 4 :=
  det_shear 2 3 4 5 1

/-- `det_swap_sign` at `x = 2, y = 3, u = 4, v = 5`: both sides equal `2`. -/
theorem det_swap_sign_demo : (3 : ℤ) * 4 - 2 * 5 = -(2 * 5 - 3 * 4) :=
  det_swap_sign 2 3 4 5

/-- `signedArea_cyclic` on `a = (0, 0)`, `b = (1, 1)`, `c = (2, 0)`: both sides equal `-2`. -/
theorem signedArea_cyclic_demo :
    ((1 : ℤ) - 0) * ((0 : ℤ) - 0) - ((1 : ℤ) - 0) * ((2 : ℤ) - 0) =
      ((2 : ℤ) - 1) * ((0 : ℤ) - 1) - ((0 : ℤ) - 1) * ((0 : ℤ) - 1) :=
  signedArea_cyclic (0, 0) (1, 1) (2, 0)

/-- `int_parabola_not_collinear` for the parabola points `(0, 0)`, `(1, 1)`, `(2, 4)`: the
signed area is `2`, not `0`. -/
theorem int_parabola_not_collinear_demo :
    ((1 : ℤ) - 0) * ((2 : ℤ) ^ 2 - 0 ^ 2) ≠ ((1 : ℤ) ^ 2 - 0 ^ 2) * ((2 : ℤ) - 0) :=
  int_parabola_not_collinear 0 1 2 (by norm_num) (by norm_num) (by norm_num)

/-- `zmod_parabola_not_collinear` for the same three parameters read in `ZMod 5`. -/
theorem zmod_parabola_not_collinear_demo :
    ((1 : ZMod 5) - 0) * ((2 : ZMod 5) ^ 2 - 0 ^ 2) ≠
      ((1 : ZMod 5) ^ 2 - 0 ^ 2) * ((2 : ZMod 5) - 0) := by
  have h01 : (0 : ZMod 5) ≠ 1 := by
    show ((0 : ℕ) : ZMod 5) ≠ ((1 : ℕ) : ZMod 5)
    rw [Ne, ZMod.natCast_eq_natCast_iff]
    norm_num
  have h02 : (0 : ZMod 5) ≠ 2 := by
    show ((0 : ℕ) : ZMod 5) ≠ ((2 : ℕ) : ZMod 5)
    rw [Ne, ZMod.natCast_eq_natCast_iff]
    norm_num
  have h12 : (1 : ZMod 5) ≠ 2 := by
    show ((1 : ℕ) : ZMod 5) ≠ ((2 : ℕ) : ZMod 5)
    rw [Ne, ZMod.natCast_eq_natCast_iff]
    norm_num
  exact @zmod_parabola_not_collinear 5 ⟨by norm_num⟩ 0 1 2 h01 h02 h12

/-- `secant_det_factor` at `a = 0, b = 2, t = 3`: both sides equal `6`. -/
theorem secant_det_factor_demo :
    ((2 : ℤ) - 0) * ((3 : ℤ) ^ 2 - 0 ^ 2) - ((2 : ℤ) ^ 2 - 0 ^ 2) * ((3 : ℤ) - 0) =
      ((2 : ℤ) - 0) * ((3 : ℤ) - 0) * ((3 : ℤ) - 2) :=
  secant_det_factor 0 2 3

/-- `safe_union_iff_mixed` on `A = {(0, 0), (1, 1)}` and `U = {(2, 4)}`: the sets are
disjoint, both are in general position, the unique cross pair is non-collinear, so
`A ∪ U` is in general position. -/
theorem safe_union_iff_mixed_demo :
    noThreeCollinear (({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) ∪ {(2, 4)}) := by
  have hD : Disjoint ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) {(2, 4)} := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> simp at hq
  have hA : noThreeCollinear ({(0, 0), (1, 1)} : Finset (ℤ × ℤ)) := by
    intro p hp q hq r hr hpq hpr hqr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      first
        | exact absurd rfl hpq
        | exact absurd rfl hpr
        | exact absurd rfl hqr
  have hU : noThreeCollinear ({(2, 4)} : Finset (ℤ × ℤ)) := by
    intro p hp q hq r hr hpq hpr hqr
    simp only [Finset.mem_singleton] at hp hq hr
    exact absurd (hp.trans hq.symm) hpq
  refine (safe_union_iff_mixed hD hA hU).mpr ⟨?_, ?_⟩
  · intro a ha b hb hab c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl
    · exact absurd rfl hab
    · intro h
      simp only [collinear2D] at h
      norm_num at h
    · intro h
      simp only [collinear2D] at h
      norm_num at h
    · exact absurd rfl hab
  · intro a ha b hb hab c hc
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab

end Examples.GridSecantKitDemo
