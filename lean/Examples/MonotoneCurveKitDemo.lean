import GoldbachCircleToolkit.MonotoneCurveKit

/-!
# Simultaneous monotonicity of the second coordinate and the gap
-/

namespace GoldbachCircleToolkit.MonotoneCurveDemo

open Finset MonotoneCurve

open scoped Classical

/-- Each covered piece above the diagonal in the first coordinate
has second-coordinate increments between zero and the increment in the first. -/
theorem boundedIncrements {P : Plane} (nz : P ≠ 0) :
    ∃ A : Finset Net,
      (∀ R ∈ A, ∀ i j k m, R i j → R k m → i < k → j ≤ m ∧ m - j ≤ k - i) ∧
      ∀ i j, j ≤ i → zeros P i j → ∃ R ∈ A, R i j := by
  obtain ⟨A, ha, ca⟩ := zeros_split nz
  obtain ⟨B, hb, cb⟩ := gap_split nz
  let pair (s : Net × Net) : Net := fun i j => j ≤ i ∧ s.1 i j ∧ s.2 i (i - j)
  refine ⟨(A ×ˢ B).image pair, ?_, ?_⟩
  · intro R hr
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hr
    obtain ⟨hu, hv⟩ := mem_product.mp hs
    rintro i j k m ⟨ji, u, v⟩ ⟨mk, u', v'⟩ lt
    have le := ha _ hu u u' lt
    have gap := hb _ hv v v' lt
    exact ⟨le, by omega⟩
  intro i j ji zero
  obtain ⟨u, hu, e⟩ := ca i j zero
  obtain ⟨v, hv, f⟩ := cb i (i - j) ⟨j, ji, rfl, zero⟩
  exact ⟨pair (u,v), mem_image_of_mem _ (mem_product.mpr ⟨hu,hv⟩), ji, e, f⟩

end GoldbachCircleToolkit.MonotoneCurveDemo
