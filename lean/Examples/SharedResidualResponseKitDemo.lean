/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SharedResidualResponseKit

/-! From per-graph energy bounds to a common family of surviving labels. -/
namespace GoldbachCircleToolkit.SharedResidualResponse.Examples
open Finset
open scoped Classical

/-- Membership of a label in the surviving row. -/
def hit {I J : Type*} (G : I → Finset J) (i : I) (j : J) : Prop := j ∈ G i

/-- Many labels survive in many rows, even when the exclusions vary by row. -/
theorem commonLabelsDemo {I J : Type*} (s : Finset I) (t : Finset J)
    (bad : I → Finset J) (y r p : I → J → ℝ) {C D B τ δ : ℝ}
    (hs : s.Nonempty) (hC : 0 < C) (ht : 0 ≤ τ) (hd : 0 ≤ δ)
    (hb : ∀ i ∈ s, bad i ⊆ t)
    (hB : ∀ i ∈ s, B ≤ ∑ j ∈ t, y i j)
    (hcap : ∀ i ∈ s, ∀ j ∈ t, y i j ≤ C)
    (hD : ∀ i ∈ s, ∑ j ∈ t, p i j ≤ D)
    (hp : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ p i j)
    (he : ∀ i ∈ s, ∀ j ∈ t, y i j = r i j + p i j)
    (hgap : ∀ i ∈ s, D + ((bad i).card : ℝ) * C + (t.card : ℝ) * τ +
        2 * δ * (t.card : ℝ) * C ≤ B) :
    let G := fun i => TwistEscape.good t (bad i) (r i) τ
    δ * (t.card : ℝ) ≤ ((t.filter (fun j =>
      δ * (s.card : ℝ) ≤ ((s.filter (fun i => hit G i j)).card : ℝ))).card : ℝ) := by
  let G := fun i => TwistEscape.good t (bad i) (r i) τ
  refine ManyLabels.many (s := s) (t := t) (Good := hit G) hs hd ?_
  intro i hi
  have hsub : G i ⊆ t := (filter_subset _ _).trans sdiff_subset
  have hfilter : t.filter (hit G i) = G i := by
    ext j
    simp only [mem_filter, hit]
    exact and_iff_right_of_imp (fun hj => hsub hj)
  rw [hfilter]
  have h := TwistEscape.bound t (bad i) (y i) (r i) (p i)
     (hb i hi) (hB i hi) (hcap i hi) (hD i hi) (hp i hi) (he i hi) ht
  apply le_of_mul_le_mul_right _ hC
  exact le_of_add_le_add_left ((hgap i hi).trans h)

end GoldbachCircleToolkit.SharedResidualResponse.Examples
