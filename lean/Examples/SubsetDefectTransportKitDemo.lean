/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SubsetDefectTransportKit

namespace GoldbachCircleToolkit.SubsetDefectTransport
open Finset

open SubsetDefect ConflictDefect

/-- Without conflicts every nonempty defect vanishes, so transport gives
the full Euler product without any nonvanishing assumptions. -/
theorem conflictFreeDemo {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (w f : ι → ℂ) (R : ι → ι → Prop)
    (h : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ¬ R i j) :
    (∑ S ∈ P.powerset, (∏ i ∈ S, w i) * masked f R S) =
      ∏ i ∈ P, (1 + w i * f i) := by
  rw [TransportCost.transport P w f, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset P))]
  · simp [defect, shift, masked, admissible]
  · intro T hT hn
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hn
    have hs := mem_powerset.mp hT
    have hz : defect f (masked f R) T = 0 := by
      refine isolated_zero f R hi ?_
      intro j hj
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      exact ⟨h i (hs hi) j (hs hj') hne.symm, h j (hs hj') i (hs hi) hne⟩
    rw [hz, zero_mul, zero_mul]

end GoldbachCircleToolkit.SubsetDefectTransport
