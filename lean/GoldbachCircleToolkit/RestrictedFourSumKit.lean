import Mathlib
import GoldbachCircleToolkit.PolynomialMomentBarrierKit

/-!
# Restricting a four-term sum to a finite set of target values

Let A be a finite family of elements of an additive commutative group,
with repetitions allowed. Write E for the number of ordered pairs of
triples in A with equal sums. If M quadruples have their first two entries
sum to their last two entries plus an element of H, then

    M ^ 3 ≤ E ^ 2 * H.card ^ 2.

A mixed bound permits four separate input sets. The constant is one.
The proof uses finite counting and Cauchy-Schwarz, including in groups
with torsion. It uses no structure on the level set H.

Original formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset
namespace GoldbachCircleToolkit.RestrictedFourSum

variable {α β G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Triple sums use ordered indices. A labeling need not be injective. -/
def tripleEnergy (f : α → G) (A : Finset α) : ℕ :=
  collisionCount ((A ×ˢ A) ×ˢ A) fun r => f r.1.1 + f r.1.2 + f r.2

/-- Ordered quadruples whose signed sum is one of the requested values. -/
def solutions (f : α → G) (A B C D : Finset α) (H : Finset G) :=
  ((A ×ˢ B) ×ˢ C ×ˢ D).filter fun r =>
    f r.1.1 + f r.1.2 - f r.2.1 - f r.2.2 ∈ H

private def mixed (f : α → G) (A B C : Finset α) :=
  collisionCount ((A ×ˢ B) ×ˢ C) fun r => f r.1.1 + f r.1.2 - f r.2

private def equalValues (A : Finset α) (f : α → G) (B : Finset β) (g : β → G) :=
  (A ×ˢ B).filter fun p => f p.1 = g p.2

omit [AddCommGroup G] in
private theorem group_values (A : Finset α) (f : α → G) (B : Finset β) (g : β → G)
    (I : Finset G) (cover : A.image f ⊆ I) :
    (equalValues A f B g).card =
      ∑ u ∈ I, (A.filter fun a => f a = u).card * (B.filter fun b => g b = u).card := by
  have maps : ∀ p ∈ equalValues A f B g, f p.1 ∈ I :=
    fun _ hp => cover (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1)
  rw [card_eq_sum_card_fiberwise (s := equalValues A f B g) (t := I)
    (f := fun p : α × β => f p.1) maps]
  apply sum_congr rfl
  intro u _
  rw [← card_product]
  apply congrArg Finset.card
  ext p
  simp only [equalValues, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨a, b⟩, e⟩, h⟩
    exact ⟨⟨a, h⟩, b, e.symm.trans h⟩
  rintro ⟨⟨a, h⟩, b, e⟩
  exact ⟨⟨⟨a, b⟩, h.trans e.symm⟩, h⟩

omit [AddCommGroup G] in
private theorem cauchy (A : Finset α) (f : α → G) (B : Finset β) (g : β → G) :
    (equalValues A f B g).card ^ 2 ≤ collisionCount A f * collisionCount B g := by
  let I := A.image f ∪ B.image g
  change _ ≤ (equalValues A f A f).card * (equalValues B g B g).card
  rw [group_values A f B g I subset_union_left, group_values A f A f I subset_union_left,
    group_values B g B g I subset_union_right]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq I
    (fun u => (A.filter fun x => f x = u).card) (fun u => (B.filter fun x => g x = u).card)

variable (f : α → G)

private theorem swap_last (A : Finset α) : mixed f A A A ≤ tripleEnergy f A := by
  let flip := fun r : ((α × α) × α) × ((α × α) × α) =>
    ((r.1.1, r.2.2), (r.2.1, r.1.2))
  apply card_le_card_of_injOn flip
  · intro r hr
    obtain ⟨m, e⟩ := mem_filter.mp hr
    obtain ⟨l, q⟩ := mem_product.mp m
    obtain ⟨a, c⟩ := mem_product.mp l
    obtain ⟨b, d⟩ := mem_product.mp q
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨a, d⟩, mem_product.mpr ⟨b, c⟩⟩, ?_⟩
    exact sub_eq_sub_iff_add_eq_add.mp e
  exact fun _ _ _ _ e => congrArg flip e

private theorem regroup (A B C : Finset α) :
    mixed f A B C ^ 2 ≤ mixed f A C A * mixed f B C B := by
  let regrouping := fun p : ((α × α) × α) × ((α × α) × α) =>
    (((p.1.1.1, p.2.2), p.2.1.1), ((p.2.1.2, p.1.2), p.1.1.2))
  apply le_trans _ (cauchy ((A ×ˢ C) ×ˢ A) (fun r => f r.1.1 + f r.1.2 - f r.2)
    ((B ×ˢ C) ×ˢ B) (fun r => f r.1.1 + f r.1.2 - f r.2))
  apply Nat.pow_le_pow_left
  apply card_le_card_of_injOn regrouping
  · intro p hp
    obtain ⟨m, e⟩ := mem_filter.mp hp
    simp only [mem_product] at m
    obtain ⟨⟨⟨a, b⟩, c⟩, ⟨x, y⟩, z⟩ := m
    apply mem_filter.mpr
    simp only [regrouping, mem_product]
    refine ⟨⟨⟨⟨a, z⟩, x⟩, ⟨y, c⟩, b⟩, ?_⟩
    dsimp only at e
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr e)
    abel
  intro p _ r _ eq
  exact congrArg (fun u : ((α × α) × α) × ((α × α) × α) =>
    (((u.1.1.1, u.2.2), u.2.1.2), ((u.1.2, u.2.1.1), u.1.1.2))) eq

private theorem two_sets (A B : Finset α) :
    mixed f A B A ^ 3 ≤ tripleEnergy f A ^ 2 * tripleEnergy f B := by
  rcases Nat.eq_zero_or_pos (mixed f A B A) with h | h
  · simp [h]
  apply Nat.le_of_mul_le_mul_right _ h
  calc
    _ = (mixed f A B A ^ 2) ^ 2 := by ring
    _ ≤ (mixed f A A A * mixed f B A B) ^ 2 := Nat.pow_le_pow_left (regroup ..) 2
    _ ≤ tripleEnergy f A ^ 2 * (tripleEnergy f B * mixed f A B A) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (swap_last ..) 2)
        ((regroup ..).trans (Nat.mul_le_mul_right _ (swap_last ..)))
    _ = _ := by ring

private theorem three_sets (A B C : Finset α) :
    mixed f A B C ^ 3 ≤ tripleEnergy f A * tripleEnergy f B * tripleEnergy f C := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  calc
    _ = (mixed f A B C ^ 2) ^ 3 := by ring
    _ ≤ (mixed f A C A * mixed f B C B) ^ 3 := Nat.pow_le_pow_left (regroup ..) 3
    _ ≤ (tripleEnergy f A ^ 2 * tripleEnergy f C) *
        (tripleEnergy f B ^ 2 * tripleEnergy f C) := by
      rw [mul_pow]
      exact Nat.mul_le_mul (two_sets ..) (two_sets ..)
    _ = _ := by ring

private def translated (D : Finset α) (H : Finset G) :=
  collisionCount (D ×ˢ H) fun r => f r.1 + r.2

private def shiftedMatches (A B C D : Finset α) (H : Finset G) (t : G) :=
  equalValues ((A ×ˢ B) ×ˢ C) (fun u => f u.1.1 + f u.1.2 - f u.2)
    (D ×ˢ H) (fun v => f v.1 + v.2 - t)

private theorem shifted_bound (A B C D : Finset α) (H : Finset G) (t : G) :
    (shiftedMatches f A B C D H t).card ^ 2 ≤ mixed f A B C * translated f D H := by
  have eq : translated f D H = collisionCount (D ×ˢ H) (fun v => f v.1 + v.2 - t) := by
    simp only [translated, collisionCount, sub_left_inj]
  rw [eq]
  exact cauchy ..

private theorem split_four (A B C D : Finset α) (H : Finset G) :
    (solutions f A B C D H).card ^ 2 ≤ mixed f A B C * translated f D H := by
  apply le_trans _ (shifted_bound f A B C D H 0)
  apply Nat.pow_le_pow_left
  apply card_le_card_of_injOn (fun r : (α × α) × α × α =>
    ((r.1, r.2.1), (r.2.2, f r.1.1 + f r.1.2 - f r.2.1 - f r.2.2)))
  · intro r hr
    obtain ⟨on, val⟩ := mem_filter.mp hr
    obtain ⟨pair, last⟩ := mem_product.mp on
    obtain ⟨a, b⟩ := mem_product.mp last
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨pair, a⟩,
      mem_product.mpr ⟨b, val⟩⟩, ?_⟩
    dsimp only
    abel
  intro r _ v _ eq
  exact congrArg (fun p : ((α × α) × α) × α × G => (p.1.1, p.1.2, p.2.1)) eq

private def differenceWithTarget (D : Finset α) (H : Finset G) :=
  collisionCount ((D ×ˢ D) ×ˢ H) fun r => f r.1.1 - f r.1.2 + r.2

private theorem regroup_target (D : Finset α) (H : Finset G) :
    translated f D H ^ 2 ≤ differenceWithTarget f D H * H.card := by
  have diag : collisionCount H id = H.card := by
    have e : ((H ×ˢ H).filter fun p => p.1 = p.2) = H.diag := by
      ext p
      simp only [mem_filter, mem_product, mem_diag]
      grind
    simp [collisionCount, e]
  rw [← diag]
  apply le_trans _ (cauchy ((D ×ˢ D) ×ˢ H) (fun r => f r.1.1 - f r.1.2 + r.2) H id)
  apply Nat.pow_le_pow_left
  apply card_le_card_of_injOn (fun p : (α × G) × α × G =>
    (((p.1.1, p.2.1), p.1.2), p.2.2))
  · intro p hp
    obtain ⟨m, e⟩ := mem_filter.mp hp
    simp only [mem_product] at m
    obtain ⟨⟨a, t⟩, b, u⟩ := m
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨a, b⟩, t⟩, u⟩, ?_⟩
    dsimp only [id] at e ⊢
    rw [show f p.1.1 - f p.2.1 + p.1.2 = f p.1.1 + p.1.2 - f p.2.1 by abel, e]
    abel
  intro p _ q _ eq
  exact congrArg (fun r : ((α × α) × G) × G =>
    ((r.1.1.1, r.1.2), (r.1.1.2, r.2))) eq

private theorem difference_bound (D : Finset α) (H : Finset G) :
    differenceWithTarget f D H ^ 2 ≤ H.card ^ 2 * (mixed f D D D * translated f D H) := by
  let U := (D ×ˢ D) ×ˢ H
  let g := fun p : (α × α) × G => f p.1.1 - f p.1.2 + p.2
  let S := equalValues U g U g
  let first := fun p : ((α × α) × G) × (α × α) × G => p.1.2
  have hit : ∀ p ∈ S, first p ∈ H :=
    fun _ hp => (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).1).2
  have per (t : G) :
      (S.filter fun p => first p = t).card ≤ (shiftedMatches f D D D D H t).card := by
    apply card_le_card_of_injOn (fun p : ((α × α) × G) × (α × α) × G =>
      (((p.1.1.1, p.2.1.2), p.2.1.1), (p.1.1.2, p.2.2)))
    · intro p hp
      obtain ⟨on, ht⟩ := mem_filter.mp hp
      obtain ⟨m, e⟩ := mem_filter.mp on
      simp only [U, mem_product] at m
      obtain ⟨⟨⟨a, b⟩, _⟩, ⟨c, d⟩, u⟩ := m
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨a, d⟩, c⟩,
        mem_product.mpr ⟨b, u⟩⟩, ?_⟩
      dsimp only [first] at ht
      simp only [g, ht] at e
      dsimp only
      apply sub_eq_zero.mp
      refine Eq.trans ?_ (sub_eq_zero.mpr e)
      abel
    intro p hp q hq e
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext (Prod.ext e.1.1.1 e.2.1) (hp'.trans hq'.symm))
      (Prod.ext (Prod.ext e.1.2 e.1.1.2) e.2.2)
  change S.card ^ 2 ≤ _
  rw [card_eq_sum_card_fiberwise (s := S) (t := H) (f := first) hit]
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [sq H.card, mul_assoc]
  apply Nat.mul_le_mul_left
  apply (sum_le_sum (s := H) fun t _ =>
    (Nat.pow_le_pow_left (per t) 2).trans (shifted_bound ..)).trans_eq
  rw [sum_const, smul_eq_mul]

private theorem translated_bound (D : Finset α) (H : Finset G) :
    translated f D H ^ 3 ≤ tripleEnergy f D * H.card ^ 4 := by
  rcases Nat.eq_zero_or_pos (translated f D H) with e | p
  · simp [e]
  apply Nat.le_of_mul_le_mul_right _ p
  calc
    _ = (translated f D H ^ 2) ^ 2 := by ring
    _ ≤ (differenceWithTarget f D H * H.card) ^ 2 := Nat.pow_le_pow_left (regroup_target ..) _
    _ ≤ H.card ^ 2 * (mixed f D D D * translated f D H) * H.card ^ 2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (difference_bound ..)
    _ = mixed f D D D * H.card ^ 4 * translated f D H := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (swap_last ..))

/-- Each of the four input sets contributes its own triple energy. -/
theorem mixed_bound (A B C D : Finset α) (H : Finset G) :
    (solutions f A B C D H).card ^ 6 ≤
      tripleEnergy f A * tripleEnergy f B * tripleEnergy f C * tripleEnergy f D *
        H.card ^ 4 := by
  rw [show 6 = 2 * 3 from rfl, pow_mul]
  apply (Nat.pow_le_pow_left (split_four ..) 3).trans
  rw [mul_pow, mul_assoc (_ * _ * _) (tripleEnergy f D)]
  exact Nat.mul_le_mul (three_sets ..) (translated_bound ..)

/-- A sharp bound for the total number of representations on a set of targets. -/
theorem restricted_bound (A : Finset α) (H : Finset G) :
    (solutions f A A A A H).card ^ 3 ≤ tripleEnergy f A ^ 2 * H.card ^ 2 := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  calc
    _ = (solutions f A A A A H).card ^ 6 := by ring
    _ ≤ _ := (mixed_bound f A A A A H).trans_eq (by ring)

/-- If every target in H has at least k ordered representations,
the number of such targets is bounded by the square of the triple
energy divided by k cubed. The displayed form also holds at k = 0. -/
theorem popular_bound (A : Finset α) (H : Finset G) (k : ℕ)
    (many : ∀ t ∈ H, k ≤ (solutions f A A A A {t}).card) :
    k ^ 3 * H.card ≤ tripleEnergy f A ^ 2 := by
  rcases Nat.eq_zero_or_pos H.card with e | p
  · simp [e]
  let value := fun r : (α × α) × α × α => f r.1.1 + f r.1.2 - f r.2.1 - f r.2.2
  have lower : k * H.card ≤ (solutions f A A A A H).card := by
    unfold solutions
    rw [← sum_card_fiberwise_eq_card_filter _ H value]
    have per (t) (ht : t ∈ H) := many t ht
    simp only [solutions, mem_singleton] at per
    apply le_trans _ (sum_le_sum per)
    rw [sum_const, smul_eq_mul, mul_comm]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 2)
  exact le_trans (le_of_eq (by ring : k^3 * H.card * H.card^2 = (k * H.card)^3))
    ((Nat.pow_le_pow_left lower 3).trans (restricted_bound ..))

end GoldbachCircleToolkit.RestrictedFourSum
