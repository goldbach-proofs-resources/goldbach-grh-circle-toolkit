/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.LabelReflectionKit

namespace GoldbachCircleToolkit.LabelReflection

open Finset

/-- Distinct ordered pairs in the same class, counting only the lower triangle.
The full diagonal cost is explicit, with no sign restriction on coordinates. -/
theorem triangleDemo {ι κ δ : Type*} [LinearOrder ι] [DecidableEq κ]
    (S : Finset ι) (L : Finset κ) (tag : ι → κ) (D : Finset δ) (v : ι → δ → ℝ)
    (hL : ∀ i ∈ S, tag i ∈ L) (hne : L.Nonempty) :
    (∑ d ∈ D, (∑ i ∈ S, v i d) ^ 2) / (2 * (L.card : ℝ)) -
      (∑ i ∈ S, ∑ d ∈ D, v i d ^ 2) / 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, (∑ d ∈ D, v i d * v j d) *
        (if j < i ∧ tag i = tag j then 1 else 0) := by
  refine oriented_lower S L tag D v _ (fun i j => if i = j then 1 else 0)
    hL (by exact_mod_cast card_pos.mpr hne) ?_ ?_
  · intro i _ j _
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt, eq_comm (a := tag j)]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  · exact le_of_eq (sum_congr rfl fun i hi => by simp [mul_ite, hi, sq])

end GoldbachCircleToolkit.LabelReflection
