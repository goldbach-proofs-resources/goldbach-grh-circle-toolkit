import Mathlib

/-!
# Sorting finite pair sums without symmetrizing their selectors

Split a finite square into `x ≤ y` and `y < x`, and swap both the selector
and the kernel on the second part. No symmetry is required. Separate row
estimates may then be aggregated, with the diagonal counted once.

The accompanying orientation lemmas retain coordinatewise increasing
restrictions and put a known lower bound for the larger coordinate on the
inner variable. These are elementary finite reindexing results, with no
claim of a new analytic cancellation estimate.

Independently formalized for this toolkit; see
`docs/attribution.d/SortedPairSumKit.md` for provenance.
-/

namespace GoldbachCircleToolkit.SortedPairSum

open Finset

/-- Keep the original selector in one triangle and its transpose in the other. -/
def oriented {α : Type*} [LinearOrder α] (swap : Bool) (K : α → α → Prop)
    (x y : α) : Prop :=
  if swap then K y x ∧ x < y else K x y ∧ x ≤ y

/-- The selector is increasing in each coordinate separately. -/
def CoordinateIncreasing {α : Type*} [Preorder α] (K : α → α → Prop) : Prop :=
  (∀ x y z, y ≤ z → K x y → K x z) ∧
    (∀ x y z, x ≤ z → K x y → K z y)

/-- Sorting preserves monotonicity in the new inner coordinate, even when
the original selector is asymmetric. -/
theorem oriented_mono_right {α : Type*} [LinearOrder α] (swap : Bool)
    (K : α → α → Prop) (hK : CoordinateIncreasing K) :
    ∀ x y z, y ≤ z → oriented swap K x y → oriented swap K x z := by
  cases swap
  · intro x y z hyz h
    exact ⟨hK.1 x y z hyz h.1,h.2.trans hyz⟩
  · intro x y z hyz h
    exact ⟨hK.2 y x z hyz h.1,h.2.trans_le hyz⟩

/-- A lower bound for the larger original coordinate becomes a lower
bound for the inner coordinate in either orientation. -/
theorem oriented_large_inner {α : Type*} [LinearOrder α] (swap : Bool)
    (K : α → α → Prop) (φ : α → ℝ) (hφ : Monotone φ) (T : ℝ)
    (hlarge : ∀ x y, K x y → T < max (φ x) (φ y))
    {x y : α} (h : oriented swap K x y) : T < φ y := by
  cases swap
  · simpa only [max_eq_right (hφ h.2)] using hlarge x y h.1
  · simpa only [max_eq_left (hφ h.2.le)] using hlarge y x h.1

/-- Exact triangular reindexing. Both the selector and the kernel are
transposed in the strict triangle; no symmetry assumption is used. -/
theorem sum_split {α A : Type*} [LinearOrder α] [AddCommMonoid A]
    (s : Finset α) (K : α → α → Prop) [DecidableRel K] (F : α → α → A) :
    (∑ x ∈ s, ∑ y ∈ s.filter (K x), F x y) =
      (∑ x ∈ s, ∑ y ∈ s.filter (fun y => K x y ∧ x ≤ y), F x y)+
        (∑ x ∈ s, ∑ y ∈ s.filter (fun y => K y x ∧ x < y), F y x) := by
  have hsplit : (∑ x ∈ s, ∑ y ∈ s.filter (K x), F x y) =
      (∑ x ∈ s, ∑ y ∈ s.filter (fun y => K x y ∧ x ≤ y), F x y)+
        (∑ x ∈ s, ∑ y ∈ s.filter (fun y => K x y ∧ y < x), F x y) := by
    simp only [sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases hk : K x y <;> by_cases hxy : x ≤ y <;>
      simp only [hk,hxy,lt_iff_not_ge,not_true_eq_false,not_false_eq_true,
        and_true,and_false,ite_true,ite_false,zero_add,add_zero]
  rw [hsplit]
  congr 1
  simp only [sum_filter]
  exact sum_comm

/-- When the kernel is symmetric, only the selector changes orientation. -/
theorem sum_split_of_symmetric {α A : Type*} [LinearOrder α] [AddCommMonoid A]
    (s : Finset α) (K : α → α → Prop) [DecidableRel K] (F : α → α → A)
    (hF : ∀ x y, F x y = F y x) :
    (∑ x ∈ s, ∑ y ∈ s.filter (K x), F x y) =
      (∑ x ∈ s, ∑ y ∈ s.filter (fun y => K x y ∧ x ≤ y), F x y)+
        (∑ x ∈ s, ∑ y ∈ s.filter (fun y => K y x ∧ x < y), F x y) := by
  rw [sum_split s K F]
  congr 1
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  exact hF y x

/-- Aggregate actual bounds for the two sorted inner sums. The hypotheses
are row estimates, and the conclusion introduces no further cancellation. -/
theorem norm_sum_le_of_oriented_rows {α G : Type*} [LinearOrder α]
    [NormedAddCommGroup G] (s : Finset α) (K : α → α → Prop) [DecidableRel K] (F : α → α → G)
    (B C : α → ℝ)
    (hB : ∀ x ∈ s, ‖∑ y ∈ s.filter (fun y => K x y ∧ x ≤ y), F x y‖ ≤ B x)
    (hC : ∀ x ∈ s, ‖∑ y ∈ s.filter (fun y => K y x ∧ x < y), F y x‖ ≤ C x) :
    ‖∑ x ∈ s, ∑ y ∈ s.filter (K x), F x y‖ ≤
      (∑ x ∈ s, B x)+(∑ x ∈ s, C x) := by
  rw [sum_split s K F]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_sum_le _ _).trans (sum_le_sum hB)
  · exact (norm_sum_le _ _).trans (sum_le_sum hC)

end GoldbachCircleToolkit.SortedPairSum
