import GoldbachCircleToolkit.HarmonicDeletionKit

/-!
# A nonempty selection with bounded reciprocal sums

Each point starts with one unit of weight. Each incident set contributes the
reciprocal of its current size. The harmonic budget controls the total weight
lost until every remaining point pays strictly less than one unit.
-/

namespace GoldbachCircleToolkit.HarmonicDeletionDemo

open Finset HarmonicDeletion

/-- An overlapping family may leave a nonempty subset even if some points
initially have reciprocal sum greater than one. -/
theorem harmonicDeletionDemo {ι α : Type*} [DecidableEq α] (U : Finset α)
    (I : Finset ι) (S : ι → Finset α)
    (budget : (∑ i ∈ I, (harmonic (U ∩ S i).card : ℝ)) < U.card) :
    ∃ F ⊆ U, F.Nonempty ∧
      ∀ x ∈ F, (∑ i ∈ I with x ∈ S i, ((F ∩ S i).card : ℝ)⁻¹) < 1 := by
  classical
  have many (A : Finset α) : (A.biUnion fun a => {a}) = A := by ext; simp
  obtain ⟨F, sub, fee, good⟩ := exists_incidence_subset U (fun _ => 1)
    (fun a => {a}) I S (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [many, sum_const, nsmul_eq_mul, mul_one, one_mul] at fee
  simp only [many, one_div, mem_singleton] at good
  refine ⟨F, sub, nonempty_iff_ne_empty.mpr ?_, ?_⟩
  · intro h
    subst F
    simp only [card_empty, Nat.cast_zero, sub_zero] at fee
    exact budget.not_ge fee
  intro x hx
  have eq : F.filter (fun a => x = a) = {x} := by
    ext a
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => ⟨h.symm ▸ hx, h.symm⟩⟩
  simpa only [eq, sum_singleton] using good x hx

end GoldbachCircleToolkit.HarmonicDeletionDemo
