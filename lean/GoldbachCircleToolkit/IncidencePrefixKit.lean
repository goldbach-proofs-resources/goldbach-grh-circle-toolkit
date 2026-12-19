import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Disjoint allocations preserving all weight thresholds

Each vertex i has a finite set f i of available items and its own
real score u i x for an item x. Each item is available to at most d
vertices. For d positive, `distribute` chooses pairwise disjoint
subsets of the available sets. At each vertex, for every threshold,
at least the floor of one d-th of its qualifying items are kept.

The same allocation works for every order-preserving reweighting.
With weights bounded between zero and C the retained weight is at
least (original weight - (d - 1) C) / d. No common order or bound
across vertices is required. See `Shares.tails` and `Shares.weight`.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.IncidencePrefix

open Finset
open scoped Classical

variable {α β : Type*} {S A B T : Finset α} {I : Finset β} {d : ℕ}
  {v : α → ℝ} {u : β → α → ℝ} {C : ℝ} {f : β → Finset α}
  {b : Finset (Finset α)} {blocks : β → Finset (Finset α)}

def highest (S : Finset α) (v : α → ℝ) (d : ℕ) (A : Finset α) :=
  A ⊆ S ∧ A.card=d ∧ ∀ x ∈ A,∀ y ∈ S \ A,v y ≤ v x

theorem highest_exists (S : Finset α) (v : α → ℝ) (d : ℕ) (le : d ≤ S.card) :
    ∃ A,highest S v d A := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    rcases eq_or_lt_of_le le with eq|lt
    · exact ⟨S,Subset.rfl,eq.symm,by simp⟩
    obtain ⟨y,hy,low⟩ := exists_min_image S v (card_pos.mp (Nat.zero_le d |>.trans_lt lt))
    have small := erase_ssubset hy
    obtain ⟨A,sub,size,rank⟩ := ih _ small (by rw [card_erase_of_mem hy];omega)
    refine ⟨A,sub.trans small.1,size,?_⟩
    intro x hx z hz
    by_cases h : z=y
    · subst z
      exact low _ (small.1 (sub hx))
    obtain ⟨on,out⟩ := mem_sdiff.mp hz
    exact rank x hx z (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h,on⟩,out⟩)

/-- A single pair of finite sets controls all scores respecting the
ordering by v. Only the selected items require a lower bound. -/
def balanced (S T : Finset α) (v : α → ℝ) (d : ℕ) :=
  ∀ w : α → ℝ,∀ C : ℝ,0 ≤ C →
    (∀ x ∈ S,w x ≤ C) → (∀ x ∈ T,0 ≤ w x) →
    (∀ x ∈ S,∀ y ∈ S,v x ≤ v y → w x ≤ w y) →
      ∑ x ∈ S,w x ≤ (d:ℝ)*(∑ x ∈ T,w x)+((d:ℝ)-1)*C

theorem small_balance (lt : S.card < d) (T : Finset α) (v : α → ℝ) : balanced S T v d := by
  intro w C cp bound nn _
  have size : (S.card:ℝ)+1 ≤ d := by exact_mod_cast lt
  apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg nn))
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [size]) cp

def meets (b : Finset (Finset α)) (T : Finset α) :=
  ∀ A ∈ b,∃ x ∈ T,x ∈ A

theorem add_block {x : α} (first : highest S v d A)
    (hx : x ∈ A) (ht : x ∈ T) (rest : balanced (S \ A) (T.erase x) v d) :
    balanced S T v d := by
  intro w C cp cap nn mono
  have pos : 0 < d := first.2.1 ▸ card_pos.mpr ⟨x,hx⟩
  have size : ((A.erase x).card:ℝ)=(d:ℝ)-1 := by
    rw [card_erase_of_mem hx,first.2.1,Nat.cast_sub pos,Nat.cast_one]
  have other : ∑ a ∈ A.erase x,w a ≤ ((d:ℝ)-1)*C := by
    rw [←size,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun y hy => cap _ (first.1 (mem_erase.mp hy).2)
  have r := rest w (w x) (nn _ ht)
    (fun y hy => mono y (mem_sdiff.mp hy).1 x (first.1 hx) (first.2.2 x hx y hy))
    (fun _ hy => nn _ (mem_erase.mp hy).2)
    (fun y hy z hz => mono y (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1)
  rw [sum_sdiff_eq_sub first.1,sum_erase_eq_sub ht] at r
  rw [sum_erase_eq_sub hx] at other
  linarith only [other,r]

structure Blocks (S : Finset α) (v : α → ℝ) (d : ℕ) (b : Finset (Finset α)) : Prop where
  members : ∀ A ∈ b,A ⊆ S ∧ A.card=d
  separate : ∀ A ∈ b,∀ B ∈ b,A ≠ B → Disjoint A B
  share : ∀ T,meets b T → balanced S T v d

theorem Blocks.more (h : Blocks (S \ A) v d b) (first : highest S v d A) :
    Blocks S v d (insert A b) := by
  have free (B : Finset α) (hb : B ∈ b) : Disjoint B A :=
    disjoint_left.mpr fun _ hx => (mem_sdiff.mp ((h.members _ hb).1 hx)).2
  constructor
  · intro B hb
    rcases mem_insert.mp hb with rfl|mem
    · exact ⟨first.1,first.2.1⟩
    exact ⟨(h.members _ mem).1.trans sdiff_subset,(h.members _ mem).2⟩
  · intro B hb D hd ne
    rcases mem_insert.mp hb with rfl|b₀ <;> rcases mem_insert.mp hd with rfl|d₀
    · exact (ne rfl).elim
    · exact (free _ d₀).symm
    · exact free _ b₀
    exact h.separate _ b₀ _ d₀ ne
  intro T hit
  obtain ⟨x,ht,hx⟩ := hit A (mem_insert_self ..)
  apply add_block first hx ht (h.share _ ?_)
  intro B hb
  obtain ⟨y,hy,on⟩ := hit B (mem_insert_of_mem hb)
  have ne : y ≠ x := fun eq => disjoint_left.mp (free B hb) on (eq.symm ▸ hx)
  exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,on⟩

theorem partition (S : Finset α) (v : α → ℝ) (dp : 0 < d) :
    ∃ b,Blocks S v d b := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    rcases lt_or_ge S.card d with lt|le
    · exact ⟨∅,by simp,by simp,fun T _ => small_balance lt _ _⟩
    obtain ⟨A,first⟩ := highest_exists S v d le
    obtain ⟨x,hx⟩ := card_pos.mp (dp.trans_eq first.2.1.symm)
    have strict : S \ A ⊂ S := ⟨sdiff_subset,fun inc =>
      (mem_sdiff.mp (inc (first.1 hx))).2 hx⟩
    obtain ⟨b,hb⟩ := ih _ strict
    exact ⟨_,hb.more first⟩

theorem equal_size_hall {τ : Type*} {G : τ → Finset α} (dp : 0 < d)
    (size : ∀ i,(G i).card=d) (Y : Finset τ)
    (deg : ∀ a,(Y.filter fun i => a ∈ G i).card ≤ d) :
    Y.card ≤ (Y.biUnion G).card := by
  let D := Y.biUnion G
  have low (i : τ) (hi : i ∈ Y) : d=(D.filter fun a => a ∈ G i).card := by
    have eq : (D.filter fun a => a ∈ G i)=G i := by
      ext a
      exact mem_filter.trans (and_iff_right_of_imp (fun ha => mem_biUnion.mpr ⟨i,hi,ha⟩))
    rw [eq,size]
  have balance : Y.card*d=∑ a ∈ D,(Y.filter fun i => a ∈ G i).card := by
    rw [←Nat.nsmul_eq_mul,←sum_const]
    apply (sum_congr rfl low).trans
    simp only [Finset.card_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right _ dp
  rw [balance]
  exact (sum_le_sum (fun a _ => deg a)).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])

def tickets (I : Finset β) (blocks : β → Finset (Finset α)) :=
  I.biUnion fun i => ({i} : Finset β) ×ˢ blocks i

theorem ticket_iff {a : β × Finset α} : a ∈ tickets I blocks ↔ a.1 ∈ I ∧ a.2 ∈ blocks a.1 := by
  rcases a with ⟨i,A⟩
  simp [tickets]

def degree (I : Finset β) (f : β → Finset α) (d : ℕ) :=
  ∀ a,(I.filter fun i => a ∈ f i).card ≤ d

def Shares (I : Finset β) (f : β → Finset α) (u : β → α → ℝ) (d : ℕ)
    (sel : β → Finset α) :=
  (∀ i ∈ I,sel i ⊆ f i ∧ balanced (f i) (sel i) (u i) d) ∧
    ∀ i ∈ I,∀ j ∈ I,i ≠ j → Disjoint (sel i) (sel j)

theorem matching (dp : 0 < d) (lim : degree I f d)
    (all : ∀ i ∈ I,Blocks (f i) (u i) d (blocks i)) :
    ∃ g : ↥(tickets I blocks) → α,Function.Injective g ∧ ∀ i,g i ∈ i.val.2 := by
  let K := tickets I blocks
  let G (j : ↥K) := j.val.2
  let who (j : ↥K) := j.val.1
  have data (j : ↥K) : who j ∈ I ∧ G j ∈ blocks (who j) := ticket_iff.mp j.property
  have size (j : ↥K) : (G j).card=d :=
    ((all _ (data j).1).members _ (data j).2).2
  apply (all_card_le_biUnion_card_iff_existsInjective' G).mp
  intro Y
  apply equal_size_hall dp size
  intro a
  apply le_trans _ (lim a)
  apply card_le_card_of_injOn who
  · intro j hj
    exact mem_filter.mpr ⟨(data j).1,
      ((all _ (data j).1).members _ (data j).2).1 (mem_filter.mp hj).2⟩
  intro i hi j hj same
  apply Subtype.ext
  refine Prod.ext same ?_
  have mem : G j ∈ blocks (who i) := same.symm ▸ (data j).2
  exact Classical.byContradiction fun ne =>
    disjoint_left.mp ((all _ (data i).1).separate _ (data i).2 _ mem ne)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2

/-- Group each availability set into blocks of d in descending score
order and use Hall's theorem to choose distinct representatives. -/
theorem distribute (I : Finset β) (f : β → Finset α) (u : β → α → ℝ)
    (dp : 0 < d) (lim : degree I f d) :
    ∃ sel,Shares I f u d sel := by
  choose blocks all using (fun i => partition (f i) (u i) dp)
  obtain ⟨g,inj,hg⟩ := matching dp lim (u:=u) (blocks:=blocks) (fun i _ => all i)
  let T (i : β) := (univ : Finset ↥(tickets I blocks)).filter fun j => j.val.1=i
  refine ⟨fun i => (T i).image g,?_,?_⟩
  · intro i hi
    constructor
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      rw [←(mem_filter.mp hj).2]
      exact ((all _).members _ (ticket_iff.mp j.property).2).1 (hg j)
    apply (all i).share
    intro A hA
    let j : ↥(tickets I blocks) := ⟨(i,A),ticket_iff.mpr ⟨hi,hA⟩⟩
    exact ⟨g j,mem_image_of_mem _ (show j ∈ T i from mem_filter.mpr ⟨mem_univ _,rfl⟩),hg j⟩
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,eq⟩ := mem_image.mp hy
  obtain rfl := inj eq
  exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

variable {sel : β → Finset α} {i : β}

theorem balanced.tail (h : balanced S T v d) (dp : 0 < d) (y : ℝ) :
    (S.filter (fun a => y ≤ v a)).card / d ≤ (T.filter (fun a => y ≤ v a)).card := by
  let w (a : α) : ℝ := if y ≤ v a then 1 else 0
  have up (x : α) : w x ≤ 1 := by unfold w;split <;> simp
  have nn (x : α) : 0 ≤ w x := by unfold w;split <;> simp
  have mono (x z : α) (le : v x ≤ v z) : w x ≤ w z := by
    by_cases hit : y ≤ v x
    · simp only [w,ite_eq_left hit,ite_eq_left (hit.trans le),le_refl]
    rw [show w x=0 from ite_eq_right hit]
    exact nn _
  have bound := h w 1 zero_le_one (fun x _ => up x) (fun x _ => nn x)
    (fun x _ z _ => mono x z)
  unfold w at bound
  rw [sum_boole,sum_boole] at bound
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul dp]
  have r : (((S.filter (fun a => y ≤ v a)).card:ℝ) <
      ((T.filter (fun a => y ≤ v a)).card+1:ℝ)*d) := by linarith only [bound]
  exact_mod_cast r

theorem Shares.weight (h : Shares I f u d sel)
    (hi : i ∈ I) (cp : 0 ≤ C) (nn : ∀ a ∈ f i,0 ≤ u i a) (cap : ∀ a ∈ f i,u i a ≤ C) :
    ∑ a ∈ f i,u i a ≤ (d:ℝ)*(∑ a ∈ sel i,u i a)+((d:ℝ)-1)*C :=
  (h.1 i hi).2 (u i) C cp cap (fun a ha => nn a ((h.1 i hi).1 ha)) (fun _ _ _ _ le => le)

theorem Shares.tails (h : Shares I f u d sel) (hi : i ∈ I) (dp : 0 < d) (y : ℝ) :
    ((f i).filter (fun a => y ≤ u i a)).card / d ≤ ((sel i).filter (fun a => y ≤ u i a)).card :=
  (h.1 i hi).2.tail dp y

end GoldbachCircleToolkit.IncidencePrefix
