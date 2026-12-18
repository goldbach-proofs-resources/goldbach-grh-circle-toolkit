import GoldbachCircleToolkit.PairSupportMomentKit

/-!
Examples of explicit third-order bounds for directed pair counts.
-/

namespace GoldbachCircleToolkit.PairSupportMomentDemo

open Finset PairSupportMoment

variable {α β : Type*} [DecidableEq β] {S : Finset α}
  {C : Finset β} {G : Finset β → Finset α} {L : α → Finset β}
  {R : β × β → Finset α} {E : Finset (β × β)}

theorem from_triples (hit : Compatible S L E R) (cover : Covers C S L G) :
    (∑ e ∈ E, ((R e).card : ℝ)) ≤ panels C G 1 + 3 * panels C G 3 := by
  have h := by_singles hit cover (Nat.le_refl 1)
  norm_num [base, slope, mass] at h
  exact h

theorem from_triples_and_support (hit : Compatible S L E R)
    (cover : Covers C S L G) :
    (∑ e ∈ E, ((R e).card : ℝ)) ≤ 2 * (G ∅).card + 4 * panels C G 3 := by
  have h := by_union hit cover (Nat.le_refl 1)
  rw [flat_eq (Nat.le_refl 1), high_eq (Nat.le_refl 1), panels_zero] at h
  norm_num [mass] at h
  exact h

theorem masked_pairs [DecidableEq α] (mon : Antitone G) (S : Finset α) (C : Finset β)
    (Q : α → Finset (β × β)) (inside : ∀ z, Q z ⊆ C.offDiag) :
    (∑ z ∈ S, (capacity C Q G z : ℝ)) ≤ 2 * panels C G 2 := by
  exact (capacity_price mon S C inside (Nat.le_refl 1)).trans
    ((min_le_left ..).trans (min_le_right ..))

end GoldbachCircleToolkit.PairSupportMomentDemo
