import GoldbachCircleToolkit.WeightedTripleCountKit

open Finset GoldbachCircleToolkit.WeightedTripleCount
open scoped Classical

/-- A weighted lower bound exceeding the loss for at most b exceptions
gives more than k ordered representations in the desired residue set. -/
theorem weightedTripleCountDemo {n : ℕ} (B A : Finset (ZMod n)) (z : ZMod n)
    (w : ZMod n → ℝ) (b k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hn : ∀ x ∈ B, 0 ≤ w x) (hu : ∀ x ∈ B, w x ≤ L)
    (hb : (B.filter fun x => w x ≠ 0 ∧ x ∉ A).card ≤ b)
    (h : ((k : ℝ) + 3 * b * B.card) * L^3 <
      ∑ t ∈ triples B z, w t.1.1 * w t.1.2 * w t.2) :
    k < (goodTriples B z (· ∈ A)).card := by
  by_contra! hsmall
  refine (not_le.mpr h) ((weighted_triples_le B z (· ∈ A) w hL hn hu).trans ?_)
  rw [add_mul]
  gcongr
  refine (card_le_card ?_).trans hb
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact hx
