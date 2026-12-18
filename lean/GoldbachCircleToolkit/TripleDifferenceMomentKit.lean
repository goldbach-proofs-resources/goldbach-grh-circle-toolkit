import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A localized fourth moment for restricted triple differences

Let A and B be finite sets of integers and E a set of triples (z, p, q)
with z ∈ B and p, q ∈ A distinct. Write w(t) for the number of these
triples with p+q-z = t. At each fixed t, assume that specifying any one
coordinate leaves at most D triples. Assume also that the nonzero
differences in each of A and B have multiplicity at most K.

For d ≠ 0 let r(d) count ordered *pairwise distinct* p, q, u, v ∈ A with
p+q-u-v = d. For a finite set T of target values it suffices to test d in
the union of the nonzero difference sets of B and T. If the sum of r(d)⁴
on that union is at most U⁴ and U ≥ max(|A|, |B|), then
`Bounds.fourth` proves

    ∑ t ∈ T, w(t)⁴ ≤ harmonic(|T|) · (7 K D² |B| U)².

`matching` gives D = 1 for arbitrary coordinatewise matchings within
each target value. Small subsets of T are estimated by colliding on z.
Large subsets are estimated by colliding on the target value itself.

Original contribution by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.TripleDifferenceMoment

open Finset
open scoped Classical

private def collisions {α β : Type*} [DecidableEq β] (G : Finset α) (f : α → β) :=
  (G ×ˢ G).filter fun u => f u.1 = f u.2

private theorem collision_bound {α β : Type*} [DecidableEq β] (G : Finset α) (I : Finset β)
    (f : α → β) (inside : ∀ x ∈ G, f x ∈ I) :
    G.card^2 ≤ I.card*(collisions G f).card := by
  let A (i : β) := G.filter fun x => f x = i
  have sub (i : β) : A i ×ˢ A i ⊆ (collisions G f).filter fun u => f u.1 = i := by
    intro u hu
    obtain ⟨ha, hb⟩ := mem_product.mp hu
    obtain ⟨a, e⟩ := mem_filter.mp ha
    obtain ⟨b, h⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a, b⟩, e.trans h.symm⟩, e⟩
  have count : ∑ i ∈ I, (A i).card = G.card := by
    unfold A
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr inside]
  have cap := sum_le_sum (s:=I) fun i _ => card_le_card (sub i)
  simp only [card_product, ←sq] at cap
  rw [sum_card_fiberwise_eq_card_filter] at cap
  rw [←count]
  exact sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ (cap.trans (card_filter_le ..)))

private theorem card_via_sections {α β : Type*} [DecidableEq β] (S : Finset α)
    (T : Finset β) (f : α → β) (M : ℝ) (inside : ∀ x ∈ S, f x ∈ T)
    (cap : ∀ y ∈ T, ((S.filter fun x => f x = y).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ T.card*M := by
  have h := card_eq_sum_card_fiberwise (s:=S) (t:=T) (f:=f) inside
  rw [h, Nat.cast_sum]
  exact (sum_le_sum cap).trans_eq (by rw [sum_const, nsmul_eq_mul])

private theorem harmonic_sum {α : Type*} {T : Finset α} {f : α → ℝ} {Z : ℝ}
    (ok : ∀ x ∈ T, 0 ≤ f x)
    (cost : ∀ A ⊆ T, ∀ w : ℝ, 0 ≤ w → (∀ x ∈ A, w ≤ f x) → A.Nonempty →
      A.card*w^2 ≤ Z) :
    (∑ x ∈ T, (f x)^2) ≤ (harmonic T.card : ℝ)*Z := by
  induction T using Finset.strongInductionOn
  · rename_i T ih
    rcases T.eq_empty_or_nonempty with rfl|ne
    · simp [harmonic]
    obtain ⟨x, hx, low⟩ := T.exists_min_image f ne
    have rest := ih (T.erase x) (erase_ssubset hx)
      (fun _ hy => ok _ (mem_of_mem_erase hy)) (fun A h => cost A (h.trans (erase_subset ..)))
    have add : (f x)^2 ≤ ((harmonic T.card : ℝ)-harmonic (T.erase x).card)*Z := by
      have eq : (T.erase x).card + 1 = T.card := card_erase_add_one hx
      have diff : (harmonic T.card : ℝ)-harmonic (T.erase x).card = 1/(T.card : ℝ) := by
        conv => lhs; lhs; rw [←eq, harmonic_succ]
        rw [eq, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_sub_cancel_left, one_div]
      have pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
      rw [diff, div_mul_eq_mul_div, one_mul]
      apply (le_div_iff₀ pos).mpr
      rw [mul_comm]
      exact cost _ Subset.rfl _ (ok _ hx) low ne
    rw [←add_sum_erase T _ hx]
    linarith only [rest, add]

variable {A B T V : Finset ℤ} {K D U h b M Z R : ℝ} {s t d a : ℤ}

abbrev Edge := ℤ × ℤ
/-- A triple x = (z, p, q), stored as the first value and an ordered pair. -/
abbrev Hit := ℤ × Edge
private abbrev Tile := Hit × Hit

def value (p : Edge) := p.1+p.2
/-- Target value p + q - z of a triple. -/
def tag (x : Hit) := value x.2-x.1
def endAt (i : Bool) (p : Edge) := if i then p.2 else p.1

def apart (p q : Edge) := ∀ i j : Bool, endAt i p ≠ endAt j q
def direction (p : Edge) := p.1-p.2
def diff (p : Edge × Edge) := value p.1-value p.2
def blocks (A : Finset ℤ) (d : ℤ) :=
  (A.offDiag ×ˢ A.offDiag).filter fun p => apart p.1 p.2 ∧ diff p = d
def pairs (A : Finset ℤ) (d : ℤ) :=
  (A ×ˢ A).filter fun p => direction p = d

/-- Ordered quadruples with four distinct entries and the prescribed difference. -/
def overlap (A : Finset ℤ) (d : ℤ) : ℝ := (blocks A d).card
/-- Multiplicity of a target among the permitted triples. -/
def widths (E : Finset Hit) (t : ℤ) : ℝ := (E.filter fun x => tag x = t).card

/-- The degree bounds are local to each tag. In particular they
apply with D = 1 to a matching chosen independently at each tag. -/
structure Bounds (A B : Finset ℤ) (E : Finset Hit) (K D : ℝ) : Prop where
  diff_one : 1 ≤ K
  deg_one : 1 ≤ D
  legal : ∀ x ∈ E, x.1 ∈ B ∧ x.2 ∈ A.offDiag
  shift : ∀ d : ℤ, d ≠ 0 → ((pairs A d).card : ℝ) ≤ K
  root_shift : ∀ d : ℤ, d ≠ 0 → ((pairs B d).card : ℝ) ≤ K
  base : ∀ t a : ℤ, ((E.filter fun x => tag x = t ∧ x.1 = a).card : ℝ) ≤ D
  leg : ∀ i : Bool, ∀ t a : ℤ, ((E.filter fun x => tag x = t ∧ endAt i x.2 = a).card : ℝ) ≤ D

variable {E F : Finset Hit} {p q : Edge} {i j : Bool}

theorem pairs_mem : p ∈ pairs A d ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1-p.2 = d := by
  exact ⟨fun h => ⟨(mem_product.mp (mem_filter.mp h).1).1,
    (mem_product.mp (mem_filter.mp h).1).2, (mem_filter.mp h).2⟩,
    fun h => mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem end_mem (hp : p ∈ A.offDiag) (i : Bool) : endAt i p ∈ A := by
  obtain ⟨x, y, _⟩ := mem_offDiag.mp hp
  cases i
  · exact x
  exact y

theorem rebuild (p : Edge) (i : Bool) : value p = endAt i p+endAt (!i) p := by
  cases i <;> simp [endAt, value, add_comm]

theorem hit_eq {i : Bool} {x y : Hit} (b : x.1 = y.1) (v : tag x = tag y)
    (f : endAt i x.2 = endAt i y.2) : x = y := by
  rcases x with ⟨u, p, q⟩
  rcases y with ⟨w, r, s⟩
  cases i <;> simp [tag, value, endAt] at * <;> grind

theorem Bounds.restrict (p : Bounds A B E K D) (sub : F ⊆ E) : Bounds A B F K D where
  diff_one := p.diff_one
  deg_one := p.deg_one
  legal x hx := p.legal x (sub hx)
  shift := p.shift
  root_shift := p.root_shift
  base t a := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (p.base t a)
  leg i t a := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (p.leg i t a)

variable {a₀ a₁ : Hit} {k : Tile}

private def tagPair (k : Tile) := (tag k.1, tag k.2)
private def feet (k : Tile) := (k.1.2, k.2.2)
def support (E : Finset Hit) (T : Finset ℤ) := E.filter fun x => tag x ∈ T

def rangeDiff (T : Finset ℤ) := ((T ×ˢ T).image direction).erase 0

theorem range_mem (ha : a ∈ A) (hs : s ∈ A) (ne : a ≠ s) : a-s ∈ rangeDiff A :=
  mem_erase.mpr ⟨sub_ne_zero.mpr ne, mem_image.mpr ⟨(a, s), mem_product.mpr ⟨ha, hs⟩, rfl⟩⟩

theorem range_size (T : Finset ℤ) : (rangeDiff T).card ≤ T.card^2 :=
  (card_le_card (erase_subset ..)).trans (card_image_le.trans_eq (by rw [card_product, sq]))

theorem total (T : Finset ℤ) : ∑ d ∈ rangeDiff T, (pairs T d).card ≤ T.card^2 := by
  unfold pairs
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (by rw [card_product, sq])

theorem at_shift (T : Finset ℤ) (d : ℤ) : (pairs T d).card ≤ T.card := by
  apply card_le_card_of_injOn Prod.fst (fun _ h => (pairs_mem.mp h).1)
  intro u hu v hv same
  have m := (pairs_mem.mp hu).2.2
  have n := (pairs_mem.mp hv).2.2
  exact Prod.ext same (by omega)

theorem support_sum (E : Finset Hit) (T : Finset ℤ) :
    ((support E T).card : ℝ) = ∑ t ∈ T, widths E t := by
  unfold support widths
  rw [←Nat.cast_sum, sum_card_fiberwise_eq_card_filter]

private theorem Bounds.tag_bound (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T) :
    (E.card : ℝ) ≤ D * B.card*T.card := by
  have h := card_via_sections E (T ×ˢ B) (fun x => (tag x, x.1)) D
    (fun x hx => mem_product.mpr ⟨inside x hx, (P.legal x hx).1⟩)
    (by rintro ⟨t, a⟩ _; simp only [Prod.mk.injEq]; exact P.base t a)
  rw [card_product, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

private theorem Bounds.absolute (P : Bounds A B E K D) : (E.card : ℝ) ≤ B.card*(A.card : ℝ)^2 := by
  have inc : E ⊆ B ×ˢ A ×ˢ A := fun x hx =>
    mem_product.mpr ⟨(P.legal x hx).1, mem_product.mpr ⟨end_mem (P.legal x hx).2 false,
      end_mem (P.legal x hx).2 true⟩⟩
  apply (Nat.cast_le.mpr (card_le_card inc)).trans_eq
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  ring

/-! ## Pairs of triples with equal target -/

private theorem four_choices {J : Finset Tile} {C : ℝ}
    (all : ∀ k ∈ J, ¬apart k.1.2 k.2.2)
    (cost : ∀ i j : Bool, ((J.filter fun k => endAt i k.1.2 = endAt j k.2.2).card : ℝ) ≤ C) :
    (J.card : ℝ) ≤ 4 * C := by
  let V : Finset (Bool × Bool) := univ
  let F (p : Bool × Bool) := J.filter fun k => endAt p.1 k.1.2 = endAt p.2 k.2.2
  have inc : J ⊆ V.biUnion F := by
    intro k hk
    have t := all k hk
    simp only [apart, not_forall, not_not] at t
    obtain ⟨i, j, eq⟩ := t
    exact mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨hk, eq⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card inc).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply (sum_le_sum (s:=V) (fun p _ => cost p.1 p.2)).trans_eq
  rw [sum_const, nsmul_eq_mul, show V.card = 4 by simp [V]]
  norm_num

private def horizontal (E : Finset Hit) :=
  (collisions E tag).filter fun k => k.1.1 ≠ k.2.1 ∧ apart k.1.2 k.2.2

private theorem Bounds.shared (P : Bounds A B E K D) :
    (((collisions E tag).filter fun k => ¬apart k.1.2 k.2.2).card : ℝ) ≤ 4 * (E.card*D) := by
  apply four_choices (fun _ h => (mem_filter.mp h).2)
  intro i j
  apply card_via_sections _ E Prod.fst _ (fun _ h =>
    (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1)
  intro x _
  apply le_trans _ (P.leg j (tag x) (endAt i x.2))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro k hk
    obtain ⟨h, rfl⟩ := mem_filter.mp hk
    obtain ⟨h, eq⟩ := mem_filter.mp h
    obtain ⟨e, same⟩ := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨(mem_product.mp e).2, same.symm, eq.symm⟩
  intro k hk l hl same
  exact Prod.ext ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) same

private theorem Bounds.same_root (P : Bounds A B E K D) :
    (((collisions E tag).filter fun k => k.1.1 = k.2.1).card : ℝ) ≤ E.card*D := by
  apply card_via_sections _ E Prod.fst _ (fun _ h =>
    (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  intro x _
  apply le_trans _ (P.base (tag x) x.1)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro k hk
    obtain ⟨h, rfl⟩ := mem_filter.mp hk
    obtain ⟨e, same⟩ := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨(mem_product.mp e).2, same.symm, (mem_filter.mp h).2.symm⟩
  intro k hk l hl same
  exact Prod.ext ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) same

private theorem horizontal_mem : k ∈ horizontal E ↔
    ((k.1 ∈ E ∧ k.2 ∈ E) ∧ tag k.1 = tag k.2) ∧
      k.1.1 ≠ k.2.1 ∧ apart k.1.2 k.2.2 := by
  unfold horizontal collisions
  rw [mem_filter, mem_filter, mem_product]

private theorem horizontal_diff (h : k ∈ horizontal E) :
    diff (feet k) = k.1.1-k.2.1 := by
  have eq := (horizontal_mem.mp h).1.2
  unfold tag at eq
  change value k.1.2-value k.2.2 = _
  omega

private theorem Bounds.horizontal_bound (P : Bounds A B E K D) :
    ((horizontal E).card : ℝ) ≤ (∑ d ∈ rangeDiff B, overlap A d)*K := by
  let V := (rangeDiff B).biUnion (blocks A)
  have inc (k) (hk : k ∈ horizontal E) : feet k ∈ V := by
    obtain ⟨⟨⟨u, v⟩, _⟩, ne, separate⟩ := horizontal_mem.mp hk
    have a := P.legal _ u
    have b := P.legal _ v
    exact mem_biUnion.mpr ⟨_, range_mem a.1 b.1 ne, mem_filter.mpr
      ⟨mem_product.mpr ⟨a.2, b.2⟩, separate, horizontal_diff hk⟩⟩
  have bound (z) (_ : z ∈ V) : (((horizontal E).filter fun k => feet k = z).card : ℝ) ≤ K := by
    let W := (horizontal E).filter fun k => feet k = z
    rcases W.eq_empty_or_nonempty with zero|⟨p, hp⟩
    · change (W.card : ℝ) ≤ K
      rw [zero, card_empty, Nat.cast_zero]; exact zero_le_one.trans P.diff_one
    obtain ⟨hit, eq⟩ := mem_filter.mp hp
    apply le_trans _ (P.root_shift (p.1.1-p.2.1) (sub_ne_zero.mpr (horizontal_mem.mp hit).2.1))
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun k : Tile => (k.1.1, k.2.1))
    · intro k hk
      obtain ⟨on, same⟩ := mem_filter.mp hk
      obtain ⟨⟨u, v⟩, _⟩ := (horizontal_mem.mp on).1
      have diff' := horizontal_diff on
      rw [same, ←eq, horizontal_diff hit] at diff'
      exact pairs_mem.mpr ⟨(P.legal _ u).1, (P.legal _ v).1, by dsimp; omega⟩
    intro i hi j hj roots
    have both := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    obtain ⟨l, r⟩ := Prod.mk.inj roots
    obtain ⟨a, b⟩ := Prod.mk.inj both
    exact Prod.ext (Prod.ext l a) (Prod.ext r b)
  apply (card_via_sections _ V feet K inc bound).trans
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans P.diff_one)
  unfold overlap
  rw [←Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

private theorem split_cost {α : Type*} [DecidableEq α] {W X Y Z : Finset α}
    (inc : W ⊆ X ∪ Y ∪ Z) {a b c : ℝ} (p : (X.card : ℝ) ≤ a)
    (q : (Y.card : ℝ) ≤ b) (r : (Z.card : ℝ) ≤ c) : (W.card : ℝ) ≤ a+b+c := by
  apply (Nat.cast_le.mpr ((card_le_card inc).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _)))).trans
  rw [Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add p q) r

private theorem Bounds.horizontal_cost (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T) :
    (E.card : ℝ)^2 ≤ T.card*(5 * D * E.card+(∑ d ∈ rangeDiff B, overlap A d)*K) := by
  have cap : (E.card : ℝ)^2 ≤ T.card*((collisions E tag).card : ℝ) := by
    exact_mod_cast collision_bound E T tag inside
  apply cap.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := split_cost (W:=collisions E tag) (by
    intro k hk
    by_cases eq : k.1.1 = k.2.1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk, eq⟩))
    by_cases ne : apart k.1.2 k.2.2
    · exact mem_union_right _ (mem_filter.mpr ⟨hk, eq, ne⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk, ne⟩)))
    P.same_root P.shared P.horizontal_bound
  exact h.trans_eq (by ring)

/-! ## Pairs of triples with equal first coordinate -/

private def vertical (E : Finset Hit) :=
  (collisions E Prod.fst).filter fun k => tag k.1 ≠ tag k.2

private def intact (E : Finset Hit) :=
  (vertical E).filter fun k => apart k.1.2 k.2.2

private def slice (E : Finset Hit) (d : ℤ) :=
  (intact E).filter fun k => direction (tagPair k) = d

private theorem vertical_mem : k ∈ vertical E ↔
    ((k.1 ∈ E ∧ k.2 ∈ E) ∧ k.1.1 = k.2.1) ∧ tag k.1 ≠ tag k.2 := by
  unfold vertical collisions
  rw [mem_filter, mem_filter, mem_product]

private theorem Bounds.same_tag (P : Bounds A B E K D) :
    (((collisions E Prod.fst).filter fun k => tag k.1 = tag k.2).card : ℝ) ≤ E.card*D := by
  apply card_via_sections _ E Prod.fst _ (fun _ h =>
    (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  intro x _
  apply le_trans _ (P.base (tag x) x.1)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro k hk
    obtain ⟨h, rfl⟩ := mem_filter.mp hk
    obtain ⟨e, same⟩ := mem_filter.mp (mem_filter.mp h).1
    exact mem_filter.mpr ⟨(mem_product.mp e).2, (mem_filter.mp h).2.symm, same.symm⟩
  intro k hk l hl same
  exact Prod.ext ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm) same

private def touch (E : Finset Hit) (i j : Bool) :=
  (vertical E).filter fun k => endAt i k.1.2 = endAt j k.2.2

private def outer (i j : Bool) (k : Tile) := (endAt (!i) k.1.2, endAt (!j) k.2.2)

private theorem touch_shift (h : k ∈ touch E i j) :
    direction (outer i j k) = direction (tagPair k) := by
  obtain ⟨v, eq⟩ := mem_filter.mp h
  have le := (vertical_mem.mp v).1.2
  change endAt (!i) k.1.2-endAt (!j) k.2.2 = tag k.1-tag k.2
  unfold tag
  rw [rebuild k.1.2 i, rebuild k.2.2 j, eq, le]
  ring

private theorem Bounds.touch_level (P : Bounds A B E K D) (i j : Bool) (p : Edge) :
    (((touch E i j).filter fun k => tagPair k = p).card : ℝ) ≤ K * D := by
  let J := (touch E i j).filter fun k => tagPair k = p
  rcases J.eq_empty_or_nonempty with e|⟨k, hk⟩
  · change (J.card : ℝ) ≤ K * D
    rw [e, card_empty, Nat.cast_zero]
    exact mul_nonneg (zero_le_one.trans P.diff_one) (zero_le_one.trans P.deg_one)
  have nz : direction p ≠ 0 := by
    obtain ⟨h, rfl⟩ := mem_filter.mp hk
    exact sub_ne_zero.mpr (vertical_mem.mp (mem_filter.mp h).1).2
  apply le_trans _ (mul_le_mul_of_nonneg_right (P.shift _ nz) (zero_le_one.trans P.deg_one))
  apply card_via_sections _ _ (outer i j)
  · intro u hu
    obtain ⟨on, rfl⟩ := mem_filter.mp hu
    obtain ⟨l, r⟩ := (vertical_mem.mp (mem_filter.mp on).1).1.1
    exact pairs_mem.mpr ⟨end_mem (P.legal _ l).2 _, end_mem (P.legal _ r).2 _, touch_shift on⟩
  intro z _
  apply le_trans _ (P.leg (!i) p.1 z.1)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro u hu
    obtain ⟨h, o⟩ := mem_filter.mp hu
    obtain ⟨on, t⟩ := mem_filter.mp h
    rw [←t, ←o]
    exact mem_filter.mpr ⟨(vertical_mem.mp (mem_filter.mp on).1).1.1.1, rfl, rfl⟩
  intro u hu v hv same
  obtain ⟨l, tu⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨r, tv⟩ := mem_filter.mp (mem_filter.mp hv).1
  obtain ⟨lu, x⟩ := mem_filter.mp l
  obtain ⟨rv, y⟩ := mem_filter.mp r
  apply Prod.ext same
  apply hit_eq (i:=j)
  · rw [←(vertical_mem.mp lu).1.2, ←(vertical_mem.mp rv).1.2, same]
  · exact congrArg Prod.snd (tu.trans tv.symm)
  rw [←x, ←y, same]

private theorem Bounds.touched (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T) :
    (((vertical E).filter fun k => ¬apart k.1.2 k.2.2).card : ℝ) ≤
      4 * ((T.card : ℝ)^2 * (K * D)) := by
  apply four_choices (fun _ h => (mem_filter.mp h).2)
  intro i j
  have sub : ((vertical E).filter fun k => ¬apart k.1.2 k.2.2).filter
      (fun k => endAt i k.1.2 = endAt j k.2.2) ⊆ touch E i j :=
    filter_subset_filter _ (filter_subset ..)
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  rw [sq, ←Nat.cast_mul, ←card_product]
  apply card_via_sections _ _ tagPair _ _ (fun p _ => P.touch_level i j p)
  intro k hk
  obtain ⟨a, b⟩ := (vertical_mem.mp (mem_filter.mp hk).1).1.1
  exact mem_product.mpr ⟨inside _ a, inside _ b⟩

private theorem slice_info (h : k ∈ slice E d) :
    k.1 ∈ E ∧ k.2 ∈ E ∧ k.1.1 = k.2.1 ∧ tag k.1 ≠ tag k.2 ∧
    apart k.1.2 k.2.2 ∧ tag k.1-tag k.2 = d := by
  obtain ⟨on, diff⟩ := mem_filter.mp h
  obtain ⟨v, f⟩ := mem_filter.mp on
  obtain ⟨⟨⟨a, b⟩, same⟩, ne⟩ := vertical_mem.mp v
  exact ⟨a, b, same, ne, f, diff⟩

private theorem Bounds.slice_feet (P : Bounds A B E K D) (h : k ∈ slice E d) :
    feet k ∈ blocks A d := by
  obtain ⟨l, r, eq, _, ok, diff'⟩ := slice_info h
  refine mem_filter.mpr ⟨mem_product.mpr ⟨(P.legal _ l).2, (P.legal _ r).2⟩, ok, ?_⟩
  change value k.1.2-value k.2.2 = _
  unfold tag at diff'
  omega

private abbrev Collision := Tile × Tile

private def doubleTags (c : Collision) := (tagPair c.1, tagPair c.2)
private def repeats (E : Finset Hit) (d : ℤ) :=
  (collisions (slice E d) feet).filter fun c => c.1 ≠ c.2

private theorem repeat_data {c : Collision} (h : c ∈ repeats E d) :
    c.1 ∈ slice E d ∧ c.2 ∈ slice E d ∧ feet c.1 = feet c.2 ∧ c.1 ≠ c.2 := by
  obtain ⟨live, ne⟩ := mem_filter.mp h
  obtain ⟨both, same⟩ := mem_filter.mp live
  exact ⟨(mem_product.mp both).1, (mem_product.mp both).2, same, ne⟩

private theorem repeat_shift {c : Collision} (h : c ∈ repeats E d) :
    c.1.1.1 ≠ c.2.1.1 ∧ tag c.1.1-tag c.2.1 = c.2.1.1-c.1.1.1 := by
  obtain ⟨l, r, same, ne⟩ := repeat_data h
  obtain ⟨ll, rr⟩ := Prod.mk.inj same
  constructor
  · intro bad
    have next := (slice_info l).2.2.1.symm.trans (bad.trans (slice_info r).2.2.1)
    exact ne (Prod.ext (Prod.ext bad ll) (Prod.ext next rr))
  unfold tag
  rw [ll]
  ring

private theorem repeat_range (inside : ∀ x ∈ E, tag x ∈ T)
    {c : Collision} (h : c ∈ repeats E d) : doubleTags c ∈ pairs T d ×ˢ pairs T d := by
  have view (k : Tile) (hk : k ∈ slice E d) : tagPair k ∈ pairs T d := by
    obtain ⟨l, r, _, _, _, eq⟩ := slice_info hk
    exact pairs_mem.mpr ⟨inside _ l, inside _ r, eq⟩
  exact mem_product.mpr ⟨view _ (repeat_data h).1, view _ (repeat_data h).2.1⟩

private def roots (c : Collision) := (c.1.1.1, c.2.1.1)

private theorem Bounds.fix_roots (P : Bounds A B E K D) (z : Edge × Edge) (u : Edge) :
    ((((repeats E d).filter fun c => doubleTags c = z).filter fun c => roots c = u).card : ℝ)
      ≤ D^2 := by
  rw [sq]
  have d₀ := zero_le_one.trans P.deg_one
  apply le_trans _ (mul_le_mul (P.base z.1.1 u.1) (P.base z.1.2 u.1) (Nat.cast_nonneg _) d₀)
  rw [← Nat.cast_mul, ←card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro c hc
    obtain ⟨on, rfl⟩ := mem_filter.mp hc
    obtain ⟨inR, rfl⟩ := mem_filter.mp on
    obtain ⟨l, r, e, _⟩ := slice_info (repeat_data inR).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨l, rfl, rfl⟩, mem_filter.mpr ⟨r, rfl, e.symm⟩⟩
  intro c hc w hw same
  obtain ⟨u₁, u₂⟩ := Prod.mk.inj ((mem_filter.mp hc).2.trans (mem_filter.mp hw).2.symm)
  obtain ⟨_, l, a, _⟩ := repeat_data (mem_filter.mp (mem_filter.mp hc).1).1
  obtain ⟨_, r, b, _⟩ := repeat_data (mem_filter.mp (mem_filter.mp hw).1).1
  rw [show c.1 = w.1 from same] at a
  obtain ⟨i, j⟩ := Prod.mk.inj (a.symm.trans b)
  have snd := (slice_info l).2.2.1.symm.trans (u₂.trans (slice_info r).2.2.1)
  exact Prod.ext same (Prod.ext (Prod.ext u₂ i) (Prod.ext snd j))

private theorem Bounds.repeat_level (P : Bounds A B E K D) (z : Edge × Edge) :
    (((repeats E d).filter fun c => doubleTags c = z).card : ℝ) ≤ K * D^2 := by
  let W := (repeats E d).filter fun c => doubleTags c = z
  rcases W.eq_empty_or_nonempty with zero|⟨p, hp⟩
  · change (W.card : ℝ) ≤ _
    rw [zero, card_empty, Nat.cast_zero]
    exact mul_nonneg (zero_le_one.trans P.diff_one) (sq_nonneg _)
  obtain ⟨hit, eq⟩ := mem_filter.mp hp
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (P.root_shift _ (sub_ne_zero.mpr (repeat_shift hit).1)) (sq_nonneg D))
  apply card_via_sections _ _ roots _ _ (fun u _ => P.fix_roots z u)
  intro c hc
  obtain ⟨on, same⟩ := mem_filter.mp hc
  obtain ⟨l, r, _⟩ := repeat_data on
  have e : tag c.1.1-tag c.2.1 = tag p.1.1-tag p.2.1 :=
    congrArg (fun w : Edge × Edge => w.1.1-w.2.1) (same.trans eq.symm)
  rw [(repeat_shift on).2, (repeat_shift hit).2] at e
  exact pairs_mem.mpr ⟨(P.legal _ (slice_info l).1).1, (P.legal _ (slice_info r).1).1,
    by unfold roots; dsimp; omega⟩

private theorem Bounds.repeat_bound (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T) (d : ℤ) :
    ((repeats E d).card : ℝ) ≤ ((pairs T d).card : ℝ)^2 * (K * D^2) := by
  rw [sq, ←Nat.cast_mul, ←card_product]
  exact card_via_sections _ _ doubleTags _ (fun _ h => repeat_range inside h)
    (fun z _ => P.repeat_level z)

private theorem slice_total (inside : ∀ x ∈ E, tag x ∈ T) :
    ∑ d ∈ rangeDiff T, ((slice E d).card : ℝ) = ((intact E).card : ℝ) := by
  unfold slice
  rw [←Nat.cast_sum, sum_card_fiberwise_eq_card_filter, filter_true_of_mem]
  intro k hk
  obtain ⟨⟨⟨x, y⟩, _⟩, ne⟩ := vertical_mem.mp (mem_filter.mp hk).1
  exact range_mem (inside _ x) (inside _ y) ne

private theorem Bounds.vertical_cost (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T) :
    (E.card : ℝ)^2 ≤ B.card*(E.card*D+4 * ((T.card : ℝ)^2 * (K * D))+
      ∑ d ∈ rangeDiff T, ((slice E d).card : ℝ)) := by
  rw [slice_total inside]
  have cap : (E.card : ℝ)^2 ≤ B.card*((collisions E Prod.fst).card : ℝ) := by
    exact_mod_cast collision_bound E B Prod.fst (fun x hx => (P.legal x hx).1)
  apply cap.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply split_cost _ P.same_tag (P.touched inside) (le_refl _)
  intro k hk
  by_cases eq : tag k.1 = tag k.2
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk, eq⟩))
  have on : k ∈ vertical E := mem_filter.mpr ⟨hk, eq⟩
  by_cases ne : apart k.1.2 k.2.2
  · exact mem_union_right _ (mem_filter.mpr ⟨on, ne⟩)
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨on, ne⟩))

private theorem Bounds.slice_sq (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T) (d : ℤ) :
    ((slice E d).card : ℝ)^2 ≤ overlap A d*
      (((slice E d).card : ℝ)+((pairs T d).card : ℝ)^2 * (K * D^2)) := by
  let W := collisions (slice E d) feet
  have cap : ((slice E d).card : ℝ)^2 ≤ overlap A d*(W.card : ℝ) := by
    unfold overlap W
    exact_mod_cast collision_bound (slice E d) (blocks A d) feet (fun _ h => P.slice_feet h)
  apply cap.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have inc : W ⊆ (slice E d).diag ∪ repeats E d := by
    intro k hk
    by_cases eq : k.1 = k.2
    · exact mem_union_left _ (mem_diag.mpr ⟨(mem_product.mp (mem_filter.mp hk).1).1, eq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hk, eq⟩)
  apply (Nat.cast_le.mpr ((card_le_card inc).trans (card_union_le ..))).trans
  rw [diag_card, Nat.cast_add]
  exact add_le_add le_rfl (P.repeat_bound inside d)

/-! ## Summation over differences -/

def load (A V : Finset ℤ) := ∑ d ∈ V, (overlap A d)^4

theorem load_mono (A : Finset ℤ) (hv : V ⊆ T) : load A V ≤ load A T :=
  sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => by positivity)

theorem overlap_nn (A : Finset ℤ) (d : ℤ) : 0 ≤ overlap A d := Nat.cast_nonneg _

private theorem second (h₀ : 0 ≤ h) (size : (V.card : ℝ) ≤ h^2) (bill : load A V ≤ U^4) :
    ∑ d ∈ V, (overlap A d)^2 ≤ h*U^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  apply sq_sum_le_card_mul_sum_sq.trans
  rw [mul_pow, ←pow_mul]
  apply mul_le_mul size _ (by positivity) (sq_nonneg _)
  simp_rw [← pow_mul]
  exact bill

private theorem first (h₀ : 0 ≤ h) (u₀ : 0 ≤ U) (size : (V.card : ℝ) ≤ h^2)
    (bill : load A V ≤ U^4) : ∑ d ∈ V, overlap A d ≤ h*Real.sqrt h*U := by
  apply le_of_sq_le_sq _ (by positivity)
  apply sq_sum_le_card_mul_sum_sq.trans
  apply (mul_le_mul size (second h₀ size bill) (by positivity) (sq_nonneg _)).trans_eq
  rw [mul_pow, mul_pow, Real.sq_sqrt h₀]
  ring

private theorem weight_total (T : Finset ℤ) :
    ∑ d ∈ rangeDiff T, ((pairs T d).card : ℝ) ≤ (T.card : ℝ)^2 := by exact_mod_cast total T

private theorem weight_sq (T : Finset ℤ) :
    ∑ d ∈ rangeDiff T, ((pairs T d).card : ℝ)^2 ≤ (T.card : ℝ)^3 := by
  calc
    _ ≤ ∑ d ∈ rangeDiff T, T.card*((pairs T d).card : ℝ) := by
      apply sum_le_sum
      intro d _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (at_shift ..)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum, pow_succ', sq]
      exact mul_le_mul_of_nonneg_left (by rw [←sq]; exact weight_total T) (Nat.cast_nonneg _)

private theorem weighted (u₀ : 0 ≤ U) (bill : load A (rangeDiff T) ≤ U^4) :
    ∑ d ∈ rangeDiff T, ((pairs T d).card : ℝ)*overlap A d ≤ (T.card : ℝ)^2 * U := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have size : ((rangeDiff T).card : ℝ) ≤ (T.card : ℝ)^2 := by exact_mod_cast range_size T
  apply (mul_le_mul (weight_sq T) (second (Nat.cast_nonneg _) size bill)
    (by positivity) (by positivity)).trans_eq
  ring

private theorem remove_diagonal (hR : 0 ≤ R) (z₀ : 0 ≤ Z) (k : 1 ≤ K) (d : 1 ≤ D)
    (high : M^2 ≤ R * (M+Z^2 * (K * D^2))) :
    M ≤ R+K * D * Z * Real.sqrt R := by
  have k₀ := zero_le_one.trans k
  have d₀ := zero_le_one.trans d
  rcases le_total M R with small|big
  · exact small.trans (le_add_of_nonneg_right (by positivity))
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hR]
  have aux : (M-R)^2 ≤ R * Z^2 * (K * D^2) := by
    nlinarith only [high, mul_nonneg hR (sub_nonneg.mpr big)]
  apply aux.trans
  calc
    _ ≤ R * Z^2 * (K^2 * D^2) := by
      gcongr
      exact le_self_pow₀ k (by decide)
    _ = _ := by ring

private theorem split_root (h₀ : 0 ≤ h) (r₀ : 0 ≤ R) :
    2 * Real.sqrt h*Real.sqrt R ≤ h+R := by
  nlinarith only [Real.sq_sqrt h₀, Real.sq_sqrt r₀, sq_nonneg (Real.sqrt h-Real.sqrt R)]

private theorem weighted_root (big : (T.card : ℝ) ≤ U) (bill : load A (rangeDiff T) ≤ U^4) :
    ∑ d ∈ rangeDiff T, ((pairs T d).card : ℝ)*Real.sqrt (overlap A d) ≤
      T.card*Real.sqrt T.card*U := by
  rcases T.eq_empty_or_nonempty with rfl|ne
  · simp [rangeDiff]
  have pos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have h₀ := pos.le
  have u₀ := h₀.trans big
  have b₀ := Real.sqrt_pos.mpr pos
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt T.card by positivity)
  calc
    _ ≤ ∑ d ∈ rangeDiff T, (((pairs T d).card : ℝ)*U+
          ((pairs T d).card : ℝ)*overlap A d) := by
      rw [mul_sum]
      apply sum_le_sum
      intro d _
      rw [←mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((split_root h₀ (overlap_nn A d)).trans (add_le_add big le_rfl)) (Nat.cast_nonneg _)
    _ ≤ (T.card : ℝ)^2 * U+(T.card : ℝ)^2 * U := by
      rw [sum_add_distrib, ←sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (weight_total T) u₀) (weighted u₀ bill)
    _ = _ := by
      linear_combination -2 * (T.card : ℝ)*U * Real.sq_sqrt h₀

private theorem Bounds.slice_cost (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T)
    (big : (T.card : ℝ) ≤ U) (bill : load A (rangeDiff T) ≤ U^4) :
    ∑ d ∈ rangeDiff T, ((slice E d).card : ℝ) ≤
      2 * (K * D)*(T.card*Real.sqrt T.card*U) := by
  have size : ((rangeDiff T).card : ℝ) ≤ (T.card : ℝ)^2 := by exact_mod_cast range_size T
  have u₀ := (Nat.cast_nonneg _).trans big
  have mono := one_le_mul_of_one_le_of_one_le P.diff_one P.deg_one
  calc
    _ ≤ ∑ d ∈ rangeDiff T, (overlap A d+
          K * D * (((pairs T d).card : ℝ)*Real.sqrt (overlap A d))) := by
      apply sum_le_sum
      intro d _
      rw [←mul_assoc]
      exact remove_diagonal (overlap_nn A d) (Nat.cast_nonneg _) P.diff_one P.deg_one
        (P.slice_sq inside d)
    _ ≤ T.card*Real.sqrt T.card*U + K * D * (T.card*Real.sqrt T.card*U) := by
      rw [sum_add_distrib, ←mul_sum]
      exact add_le_add (first (Nat.cast_nonneg _) u₀ size bill)
        (mul_le_mul_of_nonneg_left (weighted_root big bill) (zero_le_one.trans mono))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right mono
        (show 0 ≤ T.card*Real.sqrt T.card*U by positivity)]

private theorem wide (nn : 0 ≤ M) (d : 1 ≤ D) (u₀ : 0 ≤ U) (h₀ : 0 ≤ h)
    (b₀ : 0 ≤ b)
    (at_tag : M ≤ D * b*h) (abs : M ≤ b*U^2) :
    M ≤ D * b*Real.sqrt h*U := by
  have d₀ := zero_le_one.trans d
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  apply (mul_le_mul at_tag abs nn (by positivity)).trans
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h₀]
  calc
    _ = D * b^2 * h*U^2 := by ring
    _ ≤ _ := by
      gcongr
      exact le_self_pow₀ d (by decide)

private theorem broad (dk : 1 ≤ D) (kp : 1 ≤ K) (bp : 0 ≤ b) (bh : b ≤ h) (u₀ : 0 ≤ U)
    (triple : M ≤ D * b*Real.sqrt h*U) (row : R ≤ b*Real.sqrt b*U)
    (cost : M^2 ≤ h*(5 * D * M + R * K)) :
    M^2 ≤ 7 * K * D^2 * b*U * h*Real.sqrt h := by
  have d₀ := zero_le_one.trans dk
  have k₀ := zero_le_one.trans kp
  have h₀ := bp.trans bh
  have a : D * M ≤ K * D^2 * b*U * Real.sqrt h := by
    calc
      _ ≤ D * (D * b*Real.sqrt h*U) := by gcongr
      _ = 1 * (D^2 * b*U * Real.sqrt h) := by ring
      _ ≤ K * (D^2 * b*U * Real.sqrt h) := by gcongr
      _ = _ := by ring
  have c : R * K ≤ K * D^2 * b*U * Real.sqrt h := by
    have p := one_le_pow₀ (n:=2) dk
    calc
      _ ≤ b*Real.sqrt b*U * K := by gcongr
      _ = K * 1 * b*U * Real.sqrt b := by ring
      _ ≤ _ := by gcongr
  apply cost.trans
  have nn : 0 ≤ K * D^2 * b*U * Real.sqrt h := by positivity
  apply (mul_le_mul_of_nonneg_left (show 5 * D * M+R * K ≤ 7 * (K * D^2 * b*U * Real.sqrt h) by
    linarith only [a, c, nn]) h₀).trans_eq
  ring

private theorem Bounds.broad_cost (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T)
    (big : (A.card : ℝ) ≤ U) (bh : B.card ≤ T.card) (bill : load A (rangeDiff B) ≤ U^4) :
    (E.card : ℝ)^2 ≤ 7 * K * D^2 * B.card*U * T.card*Real.sqrt T.card := by
  have size : ((rangeDiff B).card : ℝ) ≤ (B.card : ℝ)^2 := by exact_mod_cast range_size B
  have u₀ := (Nat.cast_nonneg _).trans big
  exact broad P.deg_one P.diff_one (Nat.cast_nonneg _) (Nat.cast_le.mpr bh) u₀
    (wide (Nat.cast_nonneg _) P.deg_one u₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (P.tag_bound inside) (P.absolute.trans (by gcongr)))
    (first (Nat.cast_nonneg _) u₀ size bill) (P.horizontal_cost inside)

private theorem narrow (dk : 1 ≤ D) (kp : 1 ≤ K) (h₁ : 1 ≤ h) (hb : h ≤ b) (bU : b ≤ U)
    (at_tag : M ≤ D * b*h) (row : R ≤ 2 * (K * D)*(h*Real.sqrt h*U))
    (cost : M^2 ≤ b*(M * D+4 * (h^2 * (K * D))+R)) :
    M^2 ≤ 7 * K * D^2 * b*U * h*Real.sqrt h := by
  have d₀ := zero_le_one.trans dk
  have k₀ := zero_le_one.trans kp
  have h₀ := zero_le_one.trans h₁
  have bp := h₀.trans hb
  have u₀ := bp.trans bU
  have r : 1 ≤ Real.sqrt h := by simpa using (Real.sqrt_le_sqrt h₁)
  have dm : D ≤ D^2 := le_self_pow₀ dk (by decide)
  have a : M * D ≤ K * D^2 * U * h*Real.sqrt h := by
    calc
      _ ≤ D * b*h*D := by gcongr
      _ = 1 * D^2 * b*h*1 := by ring
      _ ≤ _ := by gcongr
  have c : h^2 * (K * D) ≤ K * D^2 * U * h*Real.sqrt h := by
    have hu := hb.trans bU
    calc
      _ = K * D * h*h*1 := by ring
      _ ≤ _ := by gcongr
  have e : R ≤ 2 * (K * D^2 * U * h*Real.sqrt h) := by
    apply row.trans
    calc
      _ = 2 * (K * D * U * h*Real.sqrt h) := by ring
      _ ≤ _ := by gcongr
  apply cost.trans
  apply (mul_le_mul_of_nonneg_left
    (show M * D+4 * (h^2 * (K * D))+R ≤ 7 * (K * D^2 * U * h*Real.sqrt h) by
      linarith only [a, c, e]) bp).trans_eq
  ring

private theorem Bounds.narrow_cost (P : Bounds A B E K D) (inside : ∀ x ∈ E, tag x ∈ T)
    (ne : T.Nonempty) (big : (B.card : ℝ) ≤ U) (hb : T.card ≤ B.card)
    (bill : load A (rangeDiff T) ≤ U^4) :
    (E.card : ℝ)^2 ≤ 7 * K * D^2 * B.card*U * T.card*Real.sqrt T.card := by
  have hp : (1 : ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr ne
  exact narrow P.deg_one P.diff_one hp (Nat.cast_le.mpr hb) big
    (P.tag_bound inside) (P.slice_cost inside ((Nat.cast_le.mpr hb).trans big) bill)
    (P.vertical_cost inside)

/-! ## Bounds on arbitrary target sets -/

def tests (B T : Finset ℤ) := rangeDiff B ∪ rangeDiff T

theorem tests_ne {d : ℤ} (h : d ∈ tests B T) : d ≠ 0 := by
  rcases mem_union.mp h with h|h
  · exact (mem_erase.mp h).1
  exact (mem_erase.mp h).1

/-- The estimate before passing to a fourth moment. -/
theorem Bounds.local_bound (P : Bounds A B E K D) (ne : V.Nonempty) (sub : V ⊆ T)
    (bigA : (A.card : ℝ) ≤ U) (big : (B.card : ℝ) ≤ U) (bill : load A (tests B T) ≤ U^4) :
    (∑ t ∈ V, widths E t)^2 ≤ 7 * K * D^2 * B.card*U * V.card*Real.sqrt V.card := by
  rw [←support_sum]
  have localP : Bounds A B (support E V) K D := P.restrict (filter_subset ..)
  have inside : ∀ x ∈ support E V, tag x ∈ V := fun _ h => (mem_filter.mp h).2
  rcases le_total B.card V.card with bh|hb
  · exact localP.broad_cost inside bigA bh ((load_mono A subset_union_left).trans bill)
  have inc : rangeDiff V ⊆ tests B T := by
    intro d hd
    obtain ⟨nz, on⟩ := mem_erase.mp hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp on
    obtain ⟨u, v⟩ := mem_product.mp hp
    exact mem_union_right _ (mem_erase.mpr ⟨nz, mem_image.mpr
      ⟨p, mem_product.mpr ⟨sub u, sub v⟩, rfl⟩⟩)
  exact localP.narrow_cost inside ne big hb ((load_mono A inc).trans bill)

private theorem weak_fourth (hp : 0 < h) (rp : 0 ≤ R) (high : h*Real.sqrt R ≤ M)
    (cost : M^2 ≤ Z * h*Real.sqrt h) : h*R^2 ≤ Z^2 := by
  have e : h^2 * R ≤ Z * h*Real.sqrt h := by
    apply le_trans _ cost
    rw [← Real.sq_sqrt rp]
    exact (mul_pow _ _ _).symm.le.trans (pow_le_pow_left₀ (by positivity) high 2)
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  calc
    _ = (h^2 * R)^2 := by ring
    _ ≤ (Z * h*Real.sqrt h)^2 := pow_le_pow_left₀ (by positivity) e 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hp.le]; ring

/-- A single threshold has no harmonic loss. The subset V of tested
targets may be selected after the bound on their ambient set is known. -/
theorem Bounds.tail (P : Bounds A B E K D) (bigA : (A.card : ℝ) ≤ U)
    (big : (B.card : ℝ) ≤ U) (bill : load A (tests B T) ≤ U^4)
    {r : ℝ} (rp : 0 ≤ r) (sub : V ⊆ T) (high : ∀ t ∈ V, r ≤ widths E t) :
    V.card*r^4 ≤ (7 * K * D^2 * B.card*U)^2 := by
  rcases V.eq_empty_or_nonempty with rfl|ne
  · simp only [card_empty, Nat.cast_zero, zero_mul]
    exact sq_nonneg _
  rw [show 4 = 2 * 2 by decide, pow_mul]
  apply weak_fourth (Nat.cast_pos.mpr (card_pos.mpr ne)) (sq_nonneg _) _
    (P.local_bound ne sub bigA big bill)
  rw [Real.sqrt_sq rp, ←nsmul_eq_mul, ←sum_const]
  exact sum_le_sum high

/-- The fourth moment of the number of triples with prescribed tag
is controlled by a fourth moment testing only nonzero differences of
two disjoint ordered pairs of distinct values. -/
theorem Bounds.fourth (P : Bounds A B E K D) (bigA : (A.card : ℝ) ≤ U) (big : (B.card : ℝ) ≤ U)
    (bill : load A (tests B T) ≤ U^4) :
    ∑ t ∈ T, (widths E t)^4 ≤ (harmonic T.card : ℝ)*(7 * K * D^2 * B.card*U)^2 := by
  have cost : ∑ t ∈ T, ((widths E t)^2)^2 ≤
      (harmonic T.card : ℝ)*(7 * K * D^2 * B.card*U)^2 := by
    apply harmonic_sum (fun _ _ => sq_nonneg _)
    intro V sub w wp high ne
    apply weak_fourth (Nat.cast_pos.mpr (card_pos.mpr ne)) wp _ (P.local_bound ne sub bigA big bill)
    rw [← nsmul_eq_mul, ←sum_const]
    apply sum_le_sum
    intro t ht
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, high _ ht⟩
  exact (sum_congr rfl fun t _ => (pow_mul (widths E t) 2 2)).le.trans cost

/-- In particular one may choose an arbitrary matching for each tag.
No joint choice involving several tags is needed. -/
theorem matching (legal : ∀ x ∈ E, x.1 ∈ B ∧ x.2 ∈ A.offDiag)
    (kp : 1 ≤ K) (shift : ∀ d : ℤ, d ≠ 0 → ((pairs A d).card : ℝ) ≤ K)
    (root_shift : ∀ d : ℤ, d ≠ 0 → ((pairs B d).card : ℝ) ≤ K)
    (root_unique : ∀ x ∈ E, ∀ y ∈ E, tag x = tag y → x.1 = y.1 → x = y)
    (edge_unique : ∀ i : Bool, ∀ x ∈ E, ∀ y ∈ E, tag x = tag y → endAt i x.2 = endAt i y.2 → x = y)
    (bigA : (A.card : ℝ) ≤ U) (big : (B.card : ℝ) ≤ U) (bill : load A (tests B T) ≤ U^4) :
    ∑ t ∈ T, (widths E t)^4 ≤ (harmonic T.card : ℝ)*(7 * K * B.card*U)^2 := by
  have bound (f : Hit → ℤ) (inj : ∀ x ∈ E, ∀ y ∈ E, tag x = tag y → f x = f y → x = y)
      (t a : ℤ) : ((E.filter fun x => tag x = t ∧ f x = a).card : ℝ) ≤ 1 := by
    rw [←Nat.cast_one (R:=ℝ), Nat.cast_le, card_le_one]
    intro x hx y hy
    obtain ⟨l, tx, fx⟩ := mem_filter.mp hx
    obtain ⟨r, ty, fy⟩ := mem_filter.mp hy
    exact inj x l y r (tx.trans ty.symm) (fx.trans fy.symm)
  have p : Bounds A B E K 1 := ⟨kp, le_rfl, legal, shift, root_shift, bound _ root_unique,
    fun i => bound (fun x => endAt i x.2) (edge_unique i)⟩
  simpa only [one_pow, mul_one] using p.fourth bigA big bill

end GoldbachCircleToolkit.TripleDifferenceMoment
