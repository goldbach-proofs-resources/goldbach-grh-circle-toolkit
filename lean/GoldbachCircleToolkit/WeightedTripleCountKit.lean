import Mathlib

/-! # Counting ordered triples with bounded weights

For a fixed sum in an additive commutative group, `weighted_triples_le`
bounds the weighted sum by the contribution of triples satisfying a predicate
and an error for nonzero weights outside the predicate. Each exceptional
entry leaves at most one free coordinate.

Original Mathlib proof contributed by lmhy006 with OpenAI Codex.
-/

namespace GoldbachCircleToolkit.WeightedTripleCount

open Finset
open scoped Classical

variable {R : Type*} [AddCommGroup R]

/-- Ordered triples from `B` with prescribed sum. -/
noncomputable def triples (B : Finset R) (z : R) : Finset ((R × R) × R) :=
  ((B ×ˢ B) ×ˢ B).filter fun x => x.1.1 + x.1.2 + x.2 = z

/-- Triples in which each entry satisfies the predicate. -/
noncomputable def goodTriples (B : Finset R) (z : R) (p : R → Prop) :=
  (triples B z).filter fun x => p x.1.1 ∧ p x.1.2 ∧ p x.2

/-- Fixing one exceptional entry and a second entry determines the third.
The predicate need not capture the entire support of the weight. -/
theorem support_count (B : Finset R) (z : R) (p : R → Prop) (w : R → ℝ) :
    ((triples B z).filter fun x => 0 < w x.1.1 * w x.1.2 * w x.2).card ≤
      (goodTriples B z p).card + 3 * (B.filter fun x => w x ≠ 0 ∧ ¬ p x).card * B.card := by
  let bad := B.filter fun x => w x ≠ 0 ∧ ¬ p x
  let pairs := bad ×ˢ B
  let f : R × R → (R × R) × R := fun t => ((t.1, t.2), z - (t.1 + t.2))
  let g : R × R → (R × R) × R := fun t => ((t.2, t.1), z - (t.2 + t.1))
  let h : R × R → (R × R) × R := fun t => ((t.2, z - (t.2 + t.1)), t.1)
  have hs : ((triples B z).filter fun x => 0 < w x.1.1 * w x.1.2 * w x.2) ⊆
      goodTriples B z p ∪ (pairs.image f ∪ (pairs.image g ∪ pairs.image h)) := by
    rintro ⟨⟨a, b⟩, c⟩ ht
    obtain ⟨ht, hw⟩ := mem_filter.mp ht
    change 0 < w a * w b * w c at hw
    have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hw.ne')
    have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hw.ne')
    have h₃ := right_ne_zero_of_mul hw.ne'
    have hB : ((a, b), c) ∈ (B ×ˢ B) ×ˢ B := (mem_filter.mp ht).1
    have he : a + b + c = z := (mem_filter.mp ht).2
    simp only [mem_product] at hB
    obtain ⟨⟨ha, hb⟩, hc⟩ := hB
    rw [mem_union, mem_union, mem_union]
    by_cases hpa : p a
    · by_cases hpb : p b
      · by_cases hpc : p c
        · exact Or.inl (mem_filter.mpr ⟨ht, hpa, hpb, hpc⟩)
        · right; right; right
          exact mem_image.mpr ⟨(c, a), mem_product.mpr
            ⟨mem_filter.mpr ⟨hc, h₃, hpc⟩, ha⟩, by simp only [h, he.symm]; congr 2; abel⟩
      · right; right; left
        exact mem_image.mpr ⟨(b, a), mem_product.mpr
          ⟨mem_filter.mpr ⟨hb, h₂, hpb⟩, ha⟩, by simp [g, he.symm]⟩
    · right; left
      exact mem_image.mpr ⟨(a, b), mem_product.mpr
        ⟨mem_filter.mpr ⟨ha, h₁, hpa⟩, hb⟩, by simp [f, he.symm]⟩
  refine (card_le_card hs).trans ?_
  have hfg := (card_union_le (pairs.image g) (pairs.image h)).trans
    (Nat.add_le_add card_image_le card_image_le)
  have hall := (card_union_le (pairs.image f) (pairs.image g ∪ pairs.image h)).trans
    (Nat.add_le_add card_image_le hfg)
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine hall.trans ?_
  unfold pairs bad
  rw [card_product]
  exact le_of_eq (by ring)

/-- A uniform bound on a nonnegative weight converts a weighted lower bound
into a count, with an explicit loss for exceptional support. -/
theorem weighted_triples_le (B : Finset R) (z : R) (p : R → Prop) (w : R → ℝ)
    {L : ℝ} (hL : 0 ≤ L) (hn : ∀ x ∈ B, 0 ≤ w x) (hu : ∀ x ∈ B, w x ≤ L) :
    (∑ x ∈ triples B z, w x.1.1 * w x.1.2 * w x.2) ≤
      ((goodTriples B z p).card : ℝ) * L^3 +
      3 * ((B.filter fun x => w x ≠ 0 ∧ ¬ p x).card : ℝ) * B.card * L^3 := by
  let W := fun x : (R × R) × R => w x.1.1 * w x.1.2 * w x.2
  have hb (x) (hx : x ∈ triples B z) : W x ≤ L^3 := by
    obtain ⟨⟨ha, hb⟩, hc⟩ := show (x.1.1 ∈ B ∧ x.1.2 ∈ B) ∧ x.2 ∈ B from by
      simpa only [mem_product] using (mem_filter.mp hx).1
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (hu _ ha) (hu _ hb) (hn _ hb) hL)
      (hu _ hc) (hn _ hc) (by positivity)
  let S := (triples B z).filter fun x => 0 < W x
  calc
    _ ≤ ∑ x ∈ triples B z, (if 0 < W x then L^3 else 0) := by
      refine sum_le_sum fun x hx => ?_
      split
      · exact hb x hx
      · exact le_of_not_gt (by assumption)
    _ = (S.card:ℝ) * L^3 := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h := Nat.cast_le (α := ℝ) |>.mpr (support_count B z p w)
      push_cast at h
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h (by positivity)

end GoldbachCircleToolkit.WeightedTripleCount
