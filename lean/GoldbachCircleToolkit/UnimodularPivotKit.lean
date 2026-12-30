/-
ZanyDReam with OpenAI Codex. Apache-2.0.

Recover a proportionality factor and compress generators modulo an ideal.
The pivot may be a linear combination rather than a single invertible entry.
-/

import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace GoldbachCircleToolkit.UnimodularPivot

variable {R ι : Type*} [CommRing R] {J : Ideal R} {s : Finset ι} {r b w : ι → R}

/-- Cross minors against a generating subfamily suffice to recover the
scalar modulo the ideal. Only the weighted pivot needs to be one modulo J. -/
theorem minors_iff (h : (∑ j ∈ s, w j * b j) - 1 ∈ J) (r : ι → R) :
    (∀ i, ∀ j ∈ s, r i * b j - r j * b i ∈ J) ↔
      ∀ i, r i - (∑ j ∈ s, w j * r j) * b i ∈ J := by
  constructor
  · intro hm i
    have hsum : (∑ j ∈ s, w j * (r i * b j - r j * b i)) ∈ J :=
      J.sum_mem fun j hj => J.mul_mem_left _ (hm i j hj)
    have he : (∑ j ∈ s, w j * (r i * b j - r j * b i)) =
        r i * (∑ j ∈ s, w j * b j) - (∑ j ∈ s, w j * r j) * b i := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he] at hsum
    convert J.sub_mem hsum (J.mul_mem_left (r i) h) using 1
    ring
  · intro hp i j _
    convert J.sub_mem (J.mul_mem_right (b j) (hp i)) (J.mul_mem_right (b i) (hp j)) using 1
    ring

/-- Every other proportionality scalar represents the same class modulo J. -/
theorem scalar_unique (h : (∑ j ∈ s, w j * b j) - 1 ∈ J) {x : R}
    (hx : ∀ j ∈ s, r j - x * b j ∈ J) :
    (∑ j ∈ s, w j * r j) - x ∈ J := by
  have hsum : (∑ j ∈ s, w j * (r j - x * b j)) ∈ J :=
    J.sum_mem fun j hj => J.mul_mem_left _ (hx j hj)
  have he : (∑ j ∈ s, w j * (r j - x * b j)) =
      (∑ j ∈ s, w j * r j) - x * (∑ j ∈ s, w j * b j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he] at hsum
  convert J.add_mem hsum (J.mul_mem_left x h) using 1
  ring

/-- Replace the entire row by its weighted pivot in the sum with J. -/
theorem span_sup_eq (h : (∑ j ∈ s, w j * b j) - 1 ∈ J)
    (hm : ∀ i, ∀ j ∈ s, r i * b j - r j * b i ∈ J) :
    Ideal.span (Set.range r) ⊔ J = Ideal.span ({∑ j ∈ s, w j * r j} : Set R) ⊔ J := by
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
    rintro _ ⟨i, rfl⟩
    have hv := (minors_iff h r).mp hm i
    let P := Ideal.span ({∑ j ∈ s, w j * r j} : Set R)
    have hp : (∑ j ∈ s, w j * r j) * b i ∈ P :=
      P.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup.mpr ⟨_, hp, _, hv, add_sub_cancel _ _⟩
  · refine sup_le (le_trans ?_ le_sup_left) le_sup_right
    rw [Ideal.span_le]
    rintro _ (rfl : _ = _)
    exact (Ideal.span (Set.range r)).sum_mem fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

end GoldbachCircleToolkit.UnimodularPivot
