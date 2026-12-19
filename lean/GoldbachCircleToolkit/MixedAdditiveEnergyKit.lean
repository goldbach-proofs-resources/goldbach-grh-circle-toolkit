import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Mixed additive energy over an abelian group

For n finite sets with arbitrary labels, the n-th power of their
mixed additive energy is bounded by the product of the n pure energies
of order n. Labels can repeat and the group may have torsion.
The argument uses finite counting throughout. A two-coordinate
Cauchy inequality and an integer-valued maximum replace integration.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset Function

noncomputable section
namespace GoldbachCircleToolkit.MixedEnergy

variable {ι α G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [DecidableEq G]

/-- Number of ordered pairs with matching images. -/
def coincidences {β : Type*} (S : Finset α) (T : Finset β) (f : α → G) (g : β → G) : ℕ :=
  ((S ×ˢ T).filter fun z => f z.1 = g z.2).card

omit [AddCommGroup G] in
theorem by_value {β : Type*} (S : Finset α) (T : Finset β) (f : α → G) (g : β → G)
    (V : Finset G) (h : S.image f ⊆ V) :
    coincidences S T f g =
      ∑ v ∈ V, (S.filter fun a => f a = v).card * (T.filter fun b => g b = v).card := by
  unfold coincidences
  rw [card_eq_sum_card_fiberwise (f := fun z : α × β => f z.1) (t := V)
    (fun _ hz => h (mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1))]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_product, ← filter_product, filter_filter]
  congr 1
  ext z
  simp only [mem_filter]
  grind

omit [AddCommGroup G] in
theorem coincidence_bound {β : Type*} (S : Finset α) (T : Finset β) (f : α → G) (g : β → G) :
    coincidences S T f g ^ 2 ≤ coincidences S S f f * coincidences T T g g := by
  let V := S.image f ∪ T.image g
  have hf : S.image f ⊆ V := subset_union_left
  have hg : T.image g ⊆ V := subset_union_right
  rw [by_value S T f g V hf, by_value S S f f V hf, by_value T T g g V hg]
  simp only [← sq]
  exact sum_mul_sq_le_sq_mul_sq V _ _

/-- Mixed additive energy, with an independent set and label at each position. -/
def energy (A : ι → Finset α) (f : ι → α → G) : ℕ :=
  coincidences (Fintype.piFinset A) (Fintype.piFinset A)
    (fun x => ∑ k, f k (x k)) (fun y => ∑ k, f k (y k))

/-- Pure additive energy of order the size of the index type. -/
def pureEnergy (ι : Type*) [Fintype ι] [DecidableEq ι] (S : Finset α) (g : α → G) : ℕ :=
  energy (fun _ : ι => S) (fun _ => g)

/- Exchange entry j of the first tuple with entry i of the second. -/
private def exchange (j i : ι) (z : (ι → α) × (ι → α)) : (ι → α) × (ι → α) :=
  (update z.1 j (z.2 i), update z.2 i (z.1 j))

omit [Fintype ι] in
private theorem exchange_injective (j i : ι) : Injective (exchange (α := α) j i) := by
  have invol : Involutive (exchange (α := α) j i) := by
    rintro ⟨x,y⟩
    simp [exchange]
  exact invol.injective

private theorem exchange_mem {A : ι → Finset α} {x : ι → α} (hx : x ∈ Fintype.piFinset A)
    (j : ι) {b : α} {S : Finset α} (hb : b ∈ S) :
    update x j b ∈ Fintype.piFinset (update A j S) := by
  refine Fintype.mem_piFinset.mpr fun k => ?_
  by_cases hk : k = j
  · subst k
    simpa
  · simpa [update_of_ne hk] using Fintype.mem_piFinset.mp hx k

private def restSum (f : ι → α → G) (j : ι) (x : ι → α) : G :=
  ∑ k ∈ univ.erase j, f k (x k)

private def signedAt (f : ι → α → G) (j : ι) (g : α → G) (x : ι → α) : G :=
  restSum f j x - g (x j)

omit [DecidableEq G] in
private theorem exchange_sub (f : ι → α → G) (j : ι) (g : α → G) (x : ι → α) (a : α) :
    signedAt f j g (update x j a) = restSum f j x - g a := by
  unfold signedAt restSum
  rw [update_self]
  exact congrArg (· - g a) (sum_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1])

omit [DecidableEq G] in
private theorem exchange_add (f : ι → α → G) (j : ι) (g : α → G) (x : ι → α) (a : α) :
    (∑ k, update f j g k (update x j a k)) = g a + restSum f j x := by
  rw [← add_sum_erase _ _ (mem_univ j), update_self, update_self]
  congr 1
  exact sum_congr rfl fun k hk => by
    rw [update_of_ne (mem_erase.mp hk).1, update_of_ne (mem_erase.mp hk).1]

private theorem split_energy (A : ι → Finset α) (f : ι → α → G) (j i : ι) :
    energy A f ≤ coincidences (Fintype.piFinset (update A j (A i)))
      (Fintype.piFinset (update A i (A j))) (signedAt f j (f i)) (signedAt f i (f j)) := by
  refine card_le_card_of_injOn (exchange j i) ?_ (exchange_injective j i).injOn
  rintro ⟨x,y⟩ h
  obtain ⟨hp, he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  refine mem_filter.mpr ⟨mem_product.mpr
    ⟨exchange_mem hx j (Fintype.mem_piFinset.mp hy i),
      exchange_mem hy i (Fintype.mem_piFinset.mp hx j)⟩, ?_⟩
  change (∑ k, f k (x k)) = ∑ k, f k (y k) at he
  rw [← add_sum_erase _ (fun k => f k (x k)) (mem_univ j),
    ← add_sum_erase _ (fun k => f k (y k)) (mem_univ i)] at he
  simp only [exchange, exchange_sub, restSum]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm, he, add_comm]

private theorem unsign (A : ι → Finset α) (f : ι → α → G) (j : ι) (S : Finset α) (g : α → G) :
    coincidences (Fintype.piFinset (update A j S)) (Fintype.piFinset (update A j S))
      (signedAt f j g) (signedAt f j g) ≤ energy (update A j S) (update f j g) := by
  refine card_le_card_of_injOn (exchange j j) ?_ (exchange_injective j j).injOn
  rintro ⟨x,y⟩ h
  obtain ⟨hp, he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩, ?_⟩
  · simpa [exchange] using exchange_mem hx j (Fintype.mem_piFinset.mp hy j)
  · simpa [exchange] using exchange_mem hy j (Fintype.mem_piFinset.mp hx j)
  · simp only [exchange, exchange_add]
    rw [add_comm, add_comm (g (x j))]
    exact sub_eq_sub_iff_add_eq_add.mp he

/-- Duplicating either slot gives a two-sided Cauchy bound. -/
theorem two_slot_bound (A : ι → Finset α) (f : ι → α → G) (j i : ι) :
    energy A f ^ 2 ≤ energy (update A j (A i)) (update f j (f i)) *
      energy (update A i (A j)) (update f i (f j)) := by
  exact (Nat.pow_le_pow_left (split_energy A f j i) 2).trans
    ((coincidence_bound ..).trans (Nat.mul_le_mul (unsign ..) (unsign ..)))

/-- Pairwise duplication cannot lower the maximum on all words. -/
theorem constant_maximum [Nonempty ι] (T : (ι → ι) → ℕ)
    (h : ∀ w i j, T w ^ 2 ≤ T (update w j (w i)) * T (update w i (w j))) :
    ∃ a : ι, ∀ w, T w ≤ T (fun _ => a) := by
  obtain ⟨w, _, hw⟩ := exists_max_image univ T ⟨id, mem_univ _⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have build (s : Finset ι) :
      ∃ v : ι → ι, v i = w i ∧ (∀ j ∈ s, v j = w i) ∧ T v = T w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨w, rfl, by simp, rfl⟩
    | @insert j s hj ih =>
      obtain ⟨v, hi, hs, ht⟩ := ih
      refine ⟨update v j (v i), ?_, ?_, ?_⟩
      · by_cases hij : i = j
        · subst j
          simpa
        · simpa [update_of_ne hij]
      · intro k hk
        rcases mem_insert.mp hk with rfl | hks
        · simpa
        · rw [update_of_ne (show k ≠ j from by grind)]
          exact hs k hks
      · refine le_antisymm (hw _ (mem_univ _)) ?_
        by_contra! drop
        have smaller := Nat.mul_lt_mul_of_pos_right drop (Nat.zero_le _ |>.trans_lt drop)
        have bound := h v i j
        rw [ht, sq] at bound
        exact (not_lt_of_ge bound)
          (lt_of_le_of_lt (Nat.mul_le_mul_left _ (hw _ (mem_univ _))) smaller)
  obtain ⟨v, _, hs, ht⟩ := build univ
  refine ⟨w i, fun z => ?_⟩
  have eq : v = fun _ => w i := funext fun k => hs k (mem_univ _)
  rw [← eq, ht]
  exact hw z (mem_univ z)

private theorem factors_exchange (c : ι → ℕ) (w : ι → ι) (i j : ι) :
    (∏ k, c (w k)) ^ 2 =
      (∏ k, c (update w j (w i) k)) * ∏ k, c (update w i (w j) k) := by
  have one (b a : ι) :
      (∏ k, c (update w b (w a) k)) = c (w a) * ∏ k ∈ univ.erase b, c (w k) := by
    rw [← mul_prod_erase _ _ (mem_univ b), update_self]
    congr 1
    exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
  rw [sq, one j i, one i j]
  calc
    _ = (c (w j) * ∏ k ∈ univ.erase j, c (w k)) *
        (c (w i) * ∏ k ∈ univ.erase i, c (w k)) := by
      rw [mul_prod_erase _ (fun k => c (w k)) (mem_univ j),
        mul_prod_erase _ (fun k => c (w k)) (mem_univ i)]
    _ = _ := by ac_rfl

theorem word_product [Nonempty ι] (T : (ι → ι) → ℕ)
    (h : ∀ w i j, T w ^ 2 ≤ T (update w j (w i)) * T (update w i (w j)))
    (pos : ∀ i, 0 < T (fun _ => i)) :
    T id ^ Fintype.card ι ≤ ∏ i, T (fun _ => i) := by
  let e (i : ι) := T (fun _ => i)
  let c (i : ι) := ∏ k ∈ univ.erase i, e k
  let n := Fintype.card ι
  let W (w : ι → ι) := T w ^ n * ∏ k, c (w k)
  have bound (w : ι → ι) (i j : ι) :
      W w ^ 2 ≤ W (update w j (w i)) * W (update w i (w j)) := by
    unfold W
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, factors_exchange c w i j, mul_mul_mul_comm
      (T (update w j (w i)) ^ n)]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (h w i j) n).trans_eq (mul_pow _ _ _))
  obtain ⟨a,ha⟩ := constant_maximum W bound
  have diag (i : ι) : e i * c i = ∏ k, e k :=
    mul_prod_erase _ _ (mem_univ i)
  have hp : 0 < ∏ k, c k := prod_pos fun _ _ => prod_pos fun k _ => pos k
  refine Nat.le_of_mul_le_mul_right ((ha id).trans_eq ?_) hp
  change e a ^ n * (∏ _k : ι, c a) = (∏ i, e i) * ∏ i, c i
  rw [prod_const, card_univ, ← mul_pow, diag, ← prod_mul_distrib]
  simp_rw [diag]
  rw [prod_const, card_univ]

omit [Fintype ι] in
private theorem word_update {β : Type*} (g : ι → β) (w : ι → ι) (i j : ι) :
    g ∘ update w j (w i) = update (g ∘ w) j (g (w i)) := by
  funext k
  by_cases hk : k = j
  · simp [hk]
  · simp [update_of_ne hk]

/-- Hölder for mixed additive energies by finite counting, including empty sets. -/
theorem energy_product (A : ι → Finset α) (f : ι → α → G) :
    energy A f ^ Fintype.card ι ≤ ∏ i, pureEnergy ι (A i) (f i) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    by_cases ht : energy A f = 0
    · rw [ht, zero_pow Fintype.card_pos.ne']
      exact Nat.zero_le _
    let T (w : ι → ι) := energy (A ∘ w) (f ∘ w)
    refine word_product T ?_ ?_
    · intro w i j
      unfold T
      rw [word_update, word_update, word_update, word_update]
      exact two_slot_bound _ _ j i
    intro i
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    have hx := (mem_product.mp (mem_filter.mp hz).1).1
    have hm : (fun _ : ι => z.1 i) ∈ Fintype.piFinset (A ∘ fun _ : ι => i) :=
      Fintype.mem_piFinset.mpr fun _ => Fintype.mem_piFinset.mp hx i
    exact card_pos.mpr ⟨(_, _), mem_filter.mpr ⟨mem_product.mpr ⟨hm,hm⟩,rfl⟩⟩

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

/-- An injective additive map preserves the pure moment exactly. -/
theorem pure_map (ι : Type*) [Fintype ι] [DecidableEq ι] (S : Finset α) (g : α → G)
    (p : G →+ H) (hp : Function.Injective p) :
    pureEnergy ι S (p ∘ g) = pureEnergy ι S g := by
  simp only [pureEnergy, energy, coincidences, Function.comp_apply, ← map_sum, hp.eq_iff]

/-- Independent injective additive changes of the labels cost no more than the pure moment. -/
theorem energy_maps (S : Finset α) (g : α → G) (p : ι → G →+ H)
    (hp : ∀ i, Function.Injective (p i)) :
    energy (fun _ : ι => S) (fun i => p i ∘ g) ≤ pureEnergy ι S g := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [pureEnergy, energy, coincidences]
  | inr h =>
    have le := energy_product (fun _ : ι => S) (fun i => p i ∘ g)
    simp_rw [fun i => pure_map ι S g (p i) (hp i), prod_const, card_univ] at le
    exact (Nat.pow_le_pow_iff_left Fintype.card_pos.ne').mp le

omit [AddCommGroup G] in
theorem squares_le (S : Finset α) (g : α → G) (V : Finset G) :
    (∑ v ∈ V, (S.filter fun a => g a = v).card ^ 2) ≤ coincidences S S g g := by
  rw [by_value S S g g (S.image g ∪ V) subset_union_left]
  simp only [← sq]
  exact sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => Nat.zero_le _)

/-- A restricted sum of squared fibre sizes, with no condition on the target set. -/
theorem map_fibres (S : Finset α) (g : α → G) (p : ι → G →+ H)
    (hp : ∀ i, Function.Injective (p i)) (V : Finset H) :
    (∑ v ∈ V, ((Fintype.piFinset fun _ : ι => S).filter
      fun x => (∑ i, p i (g (x i))) = v).card ^ 2) ≤ pureEnergy ι S g :=
  (squares_le _ _ _).trans (energy_maps S g p hp)

/-- The signed and dilated case for any nonzero integer coefficients. -/
theorem weighted_fibres (S : Finset α) (g : α → ℤ) (c : ι → ℤ) (hc : ∀ i, c i ≠ 0)
    (V : Finset ℤ) :
    (∑ v ∈ V, ((Fintype.piFinset fun _ : ι => S).filter
      fun x => (∑ i, c i * g (x i)) = v).card ^ 2) ≤ pureEnergy ι S g := by
  let p (i : ι) : ℤ →+ ℤ :=
    { toFun := fun z => c i * z
      map_zero' := mul_zero _
      map_add' := fun _ _ => mul_add _ _ _ }
  exact map_fibres S g p (fun i _ _ e => mul_left_cancel₀ (hc i) e) V

end GoldbachCircleToolkit.MixedEnergy
