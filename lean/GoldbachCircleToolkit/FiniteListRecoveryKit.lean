import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Finite list recovery from coordinate agreements

Each word indexed by S has a symbol at every position in I. At each
position there is a finite list of accepted symbols. The alphabet and
the number of accepted symbols can both vary with the position.

* `incidence_bound` counts all sets of d accepted positions, retaining
  both the actual scores and the individual list sizes.
* `uniform_bound` applies a common lower bound on scores and a common
  upper bound on list sizes.
* `pair_bound` uses the sum of list sizes and an upper bound on the
  pairwise agreements, via Cauchy–Schwarz.

All bounds use natural numbers, including at empty sets and zero scores.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

namespace GoldbachCircleToolkit.FiniteListRecovery

variable {α ι : Type*} {σ : ι → Type*} [DecidableEq ι] [∀ i, DecidableEq (σ i)]

/-- Positions at which a word has an accepted symbol. -/
def hits (I : Finset ι) (L : ∀ i, Finset (σ i)) (w : ∀ i, σ i) : Finset ι :=
  I.filter fun i => w i ∈ L i

/-- Similarity on I counts agreements, whether or not the symbol is accepted. -/
def agreement (I : Finset ι) (w v : ∀ i, σ i) : ℕ :=
  (I.filter fun i => w i = v i).card

variable {I : Finset ι} {S : Finset α} {f : α → ∀ i, σ i}
    {L : ∀ i, Finset (σ i)} {d k l a : ℕ}

private theorem at_positions
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → agreement I (f x) (f y) < d)
    (L : ∀ i, Finset (σ i)) {D : Finset ι} (hD : D ∈ I.powersetCard d) :
    (S.filter fun x => D ⊆ hits I L (f x)).card ≤ ∏ i ∈ D, (L i).card := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hD
  let tab : α → ((i : ↥D) → σ i.val) := fun x i => f x i.val
  let W := Fintype.piFinset fun i : ↥D => L i.val
  have h : (S.filter fun x => D ⊆ hits I L (f x)).card ≤ W.card := by
    apply card_le_card_of_injOn tab
    · intro x hx
      apply Fintype.mem_piFinset.mpr
      exact fun i => (mem_filter.mp ((mem_filter.mp hx).2 i.property)).2
    · intro x hx y hy e
      by_contra ne
      apply (sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne).not_ge
      rw [← size]
      exact card_le_card fun i hi => mem_filter.mpr ⟨sub hi, congrFun e ⟨i,hi⟩⟩
  apply h.trans_eq
  unfold W
  rw [Fintype.card_piFinset]
  exact Finset.prod_attach D (fun i => (L i).card)

/-- Count word / set-of-positions incidences. The right side is the
d-th elementary symmetric sum of the individual list sizes. -/
theorem incidence_bound
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → agreement I (f x) (f y) < d)
    (L : ∀ i, Finset (σ i)) :
    ∑ x ∈ S, (hits I L (f x)).card.choose d ≤
      ∑ D ∈ I.powersetCard d, ∏ i ∈ D, (L i).card := by
  let T := I.powersetCard d
  let r (x : α) (D : Finset ι) := D ⊆ hits I L (f x)
  have row (x : α) : T.filter (r x) = (hits I L (f x)).powersetCard d := by
    ext D
    simp only [T, r, mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans (filter_subset ..),h.2⟩,h.1⟩⟩
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) r
  simp only [bipartiteAbove, bipartiteBelow, row, card_powersetCard] at count
  exact count.trans_le (sum_le_sum fun _ hD => at_positions sep L hD)

/-- If every word has at least k hits and all lists have size at most l,
each word accounts for at least k choose d different restrictions. -/
theorem uniform_bound
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → agreement I (f x) (f y) < d)
    (score : ∀ x ∈ S, k ≤ (hits I L (f x)).card)
    (cap : ∀ i ∈ I, (L i).card ≤ l) :
    S.card * k.choose d ≤ I.card.choose d * l ^ d := by
  calc
    _ = ∑ _x ∈ S, k.choose d := by simp
    _ ≤ _ := (sum_le_sum fun x hx => Nat.choose_le_choose d (score x hx)).trans
      (incidence_bound sep L)
    _ ≤ ∑ _D ∈ I.powersetCard d, l ^ d := by
      apply sum_le_sum
      intro D hD
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hD
      apply (prod_le_prod fun i hi => cap i (sub hi)).trans_eq
      simp [size]
    _ = _ := by simp [card_powersetCard]

section Sets

variable {β : Type*} [DecidableEq β] {U : Finset β} {A : α → Finset β}

private theorem sum_frequency (sub : ∀ x ∈ S, A x ⊆ U) (g : β → ℕ) :
    ∑ p ∈ U, (S.filter fun x => p ∈ A x).card * g p =
      ∑ x ∈ S, ∑ p ∈ A x, g p := by
  calc
    _ = ∑ p ∈ U, ∑ x ∈ S, if p ∈ A x then g p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      have eq : U.filter (fun p => p ∈ A x) = A x := by
        ext p
        exact mem_filter.trans ⟨And.right, fun h => ⟨sub x hx h,h⟩⟩
      rw [eq]

private theorem second_moment [DecidableEq α] (sub : ∀ x ∈ S, A x ⊆ U)
    (size : ∀ x ∈ S, (A x).card = k)
    (meet : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (A x ∩ A y).card ≤ a) :
    ∑ p ∈ U, (S.filter fun x => p ∈ A x).card ^ 2 ≤
      S.card * (k + (S.card - 1) * a) := by
  let freq (p : β) := (S.filter fun x => p ∈ A x).card
  have row (x : α) (hx : x ∈ S) :
      ∑ p ∈ A x, freq p ≤ k + (S.card - 1) * a := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := A x) (t := S) (fun p y => p ∈ A y)
    have h : ∑ p ∈ A x, freq p = ∑ y ∈ S, (A x ∩ A y).card := by
      simpa only [freq, bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] using e
    rw [h, ← sum_erase_add S (fun y => (A x ∩ A y).card) hx, inter_self, size _ hx,
      add_comm k]
    apply Nat.add_le_add_right
    apply (sum_le_sum (s := S.erase x) (fun y hy =>
      meet x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm)).trans_eq
    simp [card_erase_of_mem hx]
  have h : ∑ p ∈ U, freq p ^ 2 = ∑ x ∈ S, ∑ p ∈ A x, freq p := by
    simpa only [sq, freq] using sum_frequency sub freq
  exact h.trans_le ((sum_le_sum row).trans_eq (by simp))

/-- A family of sets with pairwise intersections at most a. A member
can be larger than k. Choose k points in each member before applying
Cauchy–Schwarz to the multiplicities of the points. -/
theorem intersection_bound (sub : ∀ x ∈ S, A x ⊆ U)
    (size : ∀ x ∈ S, k ≤ (A x).card)
    (meet : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (A x ∩ A y).card ≤ a) :
    S.card * k ^ 2 ≤ U.card * (k + (S.card - 1) * a) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | nonempty
  · simp
  choose! B hB using fun x hx => exists_subset_card_eq (size x hx)
  have inc : ∀ x ∈ S, B x ⊆ U := fun x hx => (hB x hx).1.trans (sub x hx)
  have both : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (B x ∩ B y).card ≤ a := by
    intro x hx y hy ne
    exact (card_le_card (inter_subset_inter (hB x hx).1 (hB y hy).1)).trans
      (meet _ hx _ hy ne)
  let freq (p : β) := (S.filter fun x => p ∈ B x).card
  have total : ∑ p ∈ U, freq p = S.card * k := by
    calc
      _ = ∑ x ∈ S, (B x).card := by simpa [freq] using sum_frequency inc (fun _ => 1)
      _ = ∑ _x ∈ S, k := sum_congr rfl (fun x hx => (hB x hx).2)
      _ = _ := by simp
  have cs : (S.card * k) ^ 2 ≤ U.card * ∑ p ∈ U, freq p ^ 2 := by
    simpa [total] using sum_mul_sq_le_sq_mul_sq U (fun _ => 1) freq
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr nonempty)
  calc
    _ = (S.card * k) ^ 2 := by ring
    _ ≤ _ := cs.trans (Nat.mul_le_mul_left _ (second_moment inc (fun x hx => (hB x hx).2) both))
    _ = _ := by ring

end Sets

/-- A bound with no product of list sizes. Tag a symbol by its
position and count pairwise intersections of the resulting sets. -/
theorem pair_bound
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → agreement I (f x) (f y) ≤ a)
    (score : ∀ x ∈ S, k ≤ (hits I L (f x)).card) :
    S.card * k ^ 2 ≤ (∑ i ∈ I, (L i).card) * (k + (S.card - 1) * a) := by
  classical
  let tag (x : α) (i : ι) : Sigma σ := ⟨i, f x i⟩
  let A (x : α) := (hits I L (f x)).image (tag x)
  have sub (x : α) (_ : x ∈ S) : A x ⊆ I.sigma L := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr (mem_filter.mp hi)
  have size (x : α) (hx : x ∈ S) : k ≤ (A x).card := by
    have inj : Function.Injective (tag x) := fun _ _ h => congrArg Sigma.fst h
    exact (score x hx).trans_eq (card_image_of_injective _ inj).symm
  have both (x : α) (hx : x ∈ S) (y : α) (hy : y ∈ S) (ne : x ≠ y) :
      (A x ∩ A y).card ≤ a := by
    apply le_trans _ (sep x hx y hy ne)
    apply card_le_card_of_injOn Sigma.fst
    · intro p hp
      obtain ⟨u,v⟩ := mem_inter.mp hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      obtain ⟨j,_,e⟩ := mem_image.mp v
      have ji : j = i := congrArg Sigma.fst e
      subst j
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, by simpa [tag] using e.symm⟩
    · intro p hp q hq e
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hp).1
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_inter.mp hq).1
      exact congrArg (tag x) e
  simpa only [card_sigma] using intersection_bound sub size both

end GoldbachCircleToolkit.FiniteListRecovery
