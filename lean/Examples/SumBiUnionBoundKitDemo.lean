import GoldbachCircleToolkit.SumBiUnionBoundKit

/-!
# Examples for `SumBiUnionBoundKit`

Small instances of `sum_biUnion_le_of_nonneg`: a singleton index set, a constant family, and two
concrete overlaps showing that the right-hand side counts an element once per containing block. The
last two examples run the same bound over `ℤ` and over `ℝ≥0`, where the codomain is not `ℝ`.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

open Finset
open scoped BigOperators
open scoped NNReal
open GoldbachCircleToolkit.SumBiUnionBound

namespace GoldbachCircleToolkitExamples.SumBiUnionBound

/-- With a single index the bound is an equality. -/
theorem sum_biUnion_singleton_eq {α β : Type*} [DecidableEq β]
    (a : α) (t : α → Finset β) (f : β → ℝ) :
    ∑ b ∈ ({a} : Finset α).biUnion t, f b = ∑ b ∈ t a, f b := by
  rw [Finset.singleton_biUnion]

/-- A constant family: the right-hand side is `s.card` copies of the sum over `v`. -/
theorem sum_biUnion_const_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (v : Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion (fun _ => v), f b ≤ (s.card : ℝ) * ∑ b ∈ v, f b := by
  have h := sum_biUnion_le_of_nonneg s (fun _ => v) f hf
  simpa [Finset.sum_const, nsmul_eq_mul] using h

/-- Two identical blocks: the union is `{0}`, while the right-hand side counts it twice. -/
theorem duplicate_block_strict :
    ∑ b ∈ ({1, 2} : Finset ℕ).biUnion (fun _ => ({0} : Finset ℕ)), (fun _ => (1 : ℝ)) b
      < ∑ _a ∈ ({1, 2} : Finset ℕ), ∑ b ∈ ({0} : Finset ℕ), (fun _ => (1 : ℝ)) b := by
  norm_num [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.sum_insert, Finset.sum_singleton]

/-- Two blocks overlapping in `2`: the union is `{1, 2, 3}` (sum `3`), while the right-hand side
counts `2` twice and gives `2 + 2 = 4`. -/
theorem overlap_strict :
    ∑ b ∈ ({1, 2} : Finset ℕ).biUnion
        (fun a => if a = 1 then ({1, 2} : Finset ℕ) else {2, 3}), (fun _ => (1 : ℝ)) b
      < ∑ a ∈ ({1, 2} : Finset ℕ),
          ∑ b ∈ (if a = 1 then ({1, 2} : Finset ℕ) else {2, 3}), (fun _ => (1 : ℝ)) b := by
  norm_num [Finset.biUnion_insert, Finset.singleton_biUnion, Finset.sum_insert, Finset.sum_singleton,
    ite_eq_left, ite_eq_right]

/-- The same bound with integer values: the hypothesis `0 ≤ f` is the only extra input. -/
theorem sum_biUnion_le_int {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℤ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b :=
  sum_biUnion_le_of_nonneg s t f hf

/-- The same bound with values in `ℝ≥0`, where it needs no hypothesis at all. -/
theorem sum_biUnion_le_nnreal {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ≥0) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b :=
  sum_biUnion_le_of_nonneg s t f (fun _ => zero_le)

end GoldbachCircleToolkitExamples.SumBiUnionBound
