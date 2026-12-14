import Mathlib
import GoldbachCircleToolkit.IncidenceCollinearityKit

/-!
# Grid Secant Algebra: Signed-Area Determinants, Parabola Collinearity, Safe Unions

A reusable pure-Mathlib layer over `GoldbachCircleToolkit.IncidenceCollinearity`
(`collinear2D`, `noThreeCollinear`) that records the scalar determinant algebra behind the
no-three-points-in-a-line condition on the lattice `ℤ × ℤ` and on `ZMod p`:

1. **Signed-area determinant algebra** (`det_shear`, `det_swap_sign`, `signedArea_cyclic`):
   the signed area `(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)` is unchanged by
   the shear `(x, y) ↦ (x, y + t * x)` of its first row, changes sign when two rows are
   exchanged, and is unchanged by a cyclic relabelling of the three points.
2. **Pointwise parabola non-collinearity** (`int_parabola_not_collinear`,
   `zmod_parabola_not_collinear`): three distinct parameters `a, b, c` give three
   non-collinear points `(x, x ^ 2)`, over `ℤ` and over `ZMod p` for a prime `p`.
3. **Secant determinant factorization** (`secant_det_factor`): the determinant of the secant
   through `(a, a ^ 2)` and `(b, b ^ 2)` evaluated at `(t, t ^ 2)` factors as
   `(b - a) * (t - a) * (t - b)`.
4. **Safe-union decomposition** (`safe_union_iff_mixed`): for disjoint `A, U ⊆ ℤ × ℤ` that
   are each in general position, `A ∪ U` is in general position iff no point of `A` is
   collinear with two points of `U` and no point of `U` is collinear with two points of `A`.

The collinearity predicate is **not** redefined or re-exported here: `collinear2D` and
`noThreeCollinear` are the ones imported from
`GoldbachCircleToolkit.IncidenceCollinearityKit`.

## Attribution

**Adapted.** The statements are adapted from the closed upstream Apache-2.0 Lean corpus
`lean/Conjectures/NoThreeInLine/` (`DetShear.lean`, `DetSwap.lean`, `MixedSecants.lean`,
`IntegerParabola.lean`, `PrimeFieldParabola.lean`, `SecantParabola.lean`). The proofs are
upstream's, restated over the imported `collinear2D` / `noThreeCollinear` predicates; the
cyclic invariance `signedArea_cyclic` was upstream's auxiliary `det_cyclic` and is exposed
here as a public theorem. No statement is claimed as original.
-/

namespace GoldbachCircleToolkit.GridSecant

open GoldbachCircleToolkit.IncidenceCollinearity

/-! ## Section 1: Signed-Area Determinant Algebra -/

/-- A shear `(x, y) ↦ (x, y + t * x)` of the first row leaves the determinant
`x * v - y * u` unchanged. -/
theorem det_shear (x y u v t : ℤ) :
    x * (v + t * u) - (y + t * x) * u = x * v - y * u := by
  ring

/-- Exchanging the two rows flips the sign of the determinant `x * v - y * u`. -/
theorem det_swap_sign (x y u v : ℤ) :
    y * u - x * v = -(x * v - y * u) := by
  ring

/-- The signed area of three lattice points is invariant under a cyclic relabelling
`(a, b, c) ↦ (b, c, a)`. -/
theorem signedArea_cyclic (a b c : ℤ × ℤ) :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) =
      (c.1 - b.1) * (a.2 - b.2) - (c.2 - b.2) * (a.1 - b.1) := by
  ring

/-! ## Section 2: Pointwise Parabola Non-Collinearity -/

/-- Three distinct integer parameters give three non-collinear points `(x, x ^ 2)` on the
integer parabola: the signed area of `(a, a ^ 2)`, `(b, b ^ 2)`, `(c, c ^ 2)` is
`(b - a) * (c - a) * (c - b)`, which is nonzero. -/
theorem int_parabola_not_collinear (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b - a) * (c ^ 2 - a ^ 2) ≠ (b ^ 2 - a ^ 2) * (c - a) := by
  intro h
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hprod : (b - a) * (c - a) * (c - b) = 0 := by
    linear_combination h
  exact (mul_ne_zero (mul_ne_zero hba hca) hcb) hprod

/-- The same non-collinearity holds on the prime field `ZMod p`: the factorization
`(b - a) * (c - a) * (c - b)` of the signed area has no zero factor for distinct parameters,
so `ZMod p` being a domain rules out a vanishing area. -/
theorem zmod_parabola_not_collinear {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b - a) * (c ^ 2 - a ^ 2) ≠ (b ^ 2 - a ^ 2) * (c - a) := by
  intro h
  have hzero : (b - a) * (c - a) * (c - b) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hzero with h' | h'
  · rcases mul_eq_zero.mp h' with h'' | h''
    · exact (sub_ne_zero.mpr hab.symm) h''
    · exact (sub_ne_zero.mpr hac.symm) h''
  · exact hbc (sub_eq_zero.mp h').symm

/-! ## Section 3: Secant Determinant Factorization -/

/-- The determinant of the secant through `(a, a ^ 2)` and `(b, b ^ 2)` evaluated at the
point `(t, t ^ 2)` factors as `(b - a) * (t - a) * (t - b)`. -/
theorem secant_det_factor (a b t : ℤ) :
    (b - a) * (t ^ 2 - a ^ 2) - (b ^ 2 - a ^ 2) * (t - a) = (b - a) * (t - a) * (t - b) := by
  ring

/-! ## Section 4: Safe-Union Decomposition -/

/-- For disjoint `A, U ⊆ ℤ × ℤ` that are each already in general position, their union is in
general position exactly when every cross triple is non-collinear in both directions. -/
theorem safe_union_iff_mixed {A U : Finset (ℤ × ℤ)} (hD : Disjoint A U)
    (hA : noThreeCollinear A) (hU : noThreeCollinear U) :
    noThreeCollinear (A ∪ U) ↔
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ U, ¬ collinear2D a b c) ∧
      (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ c ∈ A, ¬ collinear2D a b c) := by
  have hne : ∀ x ∈ A, ∀ y ∈ U, x ≠ y := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mp hD hx (hxy ▸ hy)
  constructor
  · intro hS
    constructor
    · intro a ha b hb hab c hc
      exact hS a (Finset.mem_union_left U ha) b (Finset.mem_union_left U hb)
        c (Finset.mem_union_right A hc) hab (hne a ha c hc) (hne b hb c hc)
    · intro a ha b hb hab c hc
      exact hS a (Finset.mem_union_right A ha) b (Finset.mem_union_right A hb)
        c (Finset.mem_union_left U hc) hab (hne c hc a ha).symm (hne c hc b hb).symm
  · rintro ⟨hAU, hUA⟩ p hp q hq r hr hpq hpr hqr
    rcases Finset.mem_union.mp hp with hp | hp <;>
      rcases Finset.mem_union.mp hq with hq | hq <;>
      rcases Finset.mem_union.mp hr with hr | hr
    · exact hA p hp q hq r hr hpq hpr hqr
    · exact hAU p hp q hq hpq r hr
    · intro hc
      exact hAU r hr p hp hpr.symm q hq
        ((collinear2D_symm_12 r p q).mpr ((collinear2D_symm_23 p q r).mp hc))
    · intro hc
      exact hUA q hq r hr hqr p hp
        ((collinear2D_symm_23 q p r).mp ((collinear2D_symm_12 p q r).mp hc))
    · intro hc
      exact hAU q hq r hr hqr p hp
        ((collinear2D_symm_23 q p r).mp ((collinear2D_symm_12 p q r).mp hc))
    · intro hc
      exact hUA r hr p hp hpr.symm q hq
        ((collinear2D_symm_12 r p q).mpr ((collinear2D_symm_23 p q r).mp hc))
    · exact hUA p hp q hq hpq r hr
    · exact hU p hp q hq r hr hpq hpr hqr

end GoldbachCircleToolkit.GridSecant
