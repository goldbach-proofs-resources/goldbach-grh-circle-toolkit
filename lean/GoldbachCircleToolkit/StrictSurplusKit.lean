import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Maximizing rewards with shared activation costs

An element earns a real reward. A set charges its nonnegative activation cost
the first time any of its elements is selected. Among maximizers of the net
reward there is a unique smallest one. It is also the largest subset on which
each nonempty family of active sets sees strictly more reward than its costs
and all selected rewards are positive.

The proofs include an exact dual formula, a deletion rule that preserves
the smallest maximizer, and simultaneous discounted weights for use with
fractional covers. No finiteness assumption on the ambient types is needed.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.StrictSurplus

open Finset

open scoped Classical
variable {ι α : Type*} [DecidableEq α]
  {I J : Finset ι} {T A B X Y : Finset α} {C : ι → Finset α}
  {c r p : ι → ℝ} {w v : α → ℝ} {i : ι} {x : α}


section
variable [DecidableEq ι]

/-- The indices whose sets meet the selected elements. -/
def touching (I : Finset ι) (C : ι → Finset α) (A : Finset α) :=
  I.filter fun i => (A ∩ C i).Nonempty

/-- Each index is charged just once whenever any of its elements is selected. -/
def surplus (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ) (A : Finset α) :=
  (∑ x ∈ A,w x) - ∑ i ∈ touching I C A,c i

omit [DecidableEq ι] in
theorem touches : i ∈ touching I C A ↔ i ∈ I ∧ ∃ x ∈ A,x ∈ C i := by
  simp [touching,Finset.Nonempty]

omit [DecidableEq ι] in
theorem within (h : A ⊆ B) : touching I C A ⊆ touching I C B := by
  intro i hi
  obtain ⟨on,x,hx,z⟩ := touches.mp hi
  exact touches.mpr ⟨on,x,h hx,z⟩

theorem touch_union (I : Finset ι) (C : ι → Finset α) (A B : Finset α) :
    touching I C (A ∪ B) = touching I C A ∪ touching I C B := by
  ext i
  simp only [mem_union,touches]
  constructor
  · rintro ⟨on,x,hx,z⟩
    exact hx.imp (fun h => ⟨on,x,h,z⟩) (fun h => ⟨on,x,h,z⟩)
  rintro (⟨on,x,hx,z⟩|⟨on,x,hx,z⟩)
  · exact ⟨on,x,.inl hx,z⟩
  exact ⟨on,x,.inr hx,z⟩

theorem supermodular (nn : ∀ i ∈ I,0 ≤ c i) (C : ι → Finset α)
    (w : α → ℝ) (A B : Finset α) :
    surplus I C c w A + surplus I C c w B ≤
      surplus I C c w (A ∪ B) + surplus I C c w (A ∩ B) := by
  have inc : touching I C (A ∩ B) ⊆ touching I C A ∩ touching I C B :=
    subset_inter (within inter_subset_left) (within inter_subset_right)
  have le := sum_le_sum_of_subset_of_nonneg inc
    (fun i h _ => nn i (touches.mp (mem_inter.mp h).1).1)
  unfold surplus
  rw [touch_union]
  linarith only [le,sum_union_inter (s₁:=A) (s₂:=B) (f:=w),
    sum_union_inter (s₁:=touching I C A) (s₂:=touching I C B) (f:=c)]

end

/-- Deleting any nonempty subset strictly decreases the surplus. -/
def Stable (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ) (A : Finset α) :=
  ∀ B ⊂ A,surplus I C c w B < surplus I C c w A

/-- Prefer the smallest maximizer in ties. -/
structure Optimum (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ)
    (T A : Finset α) : Prop where
  sub : A ⊆ T
  stable : Stable I C c w A
  best : ∀ B ⊆ T,surplus I C c w B ≤ surplus I C c w A

theorem optimum (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ)
    (T : Finset α) : ∃ A,Optimum I C c w T A := by
  let f := surplus I C c w
  obtain ⟨B,hB,high⟩ := T.powerset.exists_max_image f ⟨T,mem_powerset.mpr (Subset.refl _)⟩
  let L := T.powerset.filter fun A => f A=f B
  obtain ⟨A,hA,small⟩ := L.exists_min_image Finset.card ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  obtain ⟨on,eq⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp on
  have top : ∀ X ⊆ T,f X ≤ f A :=
    fun _ h => (high _ (mem_powerset.mpr h)).trans_eq eq.symm
  refine ⟨A,sub,?_,top⟩
  intro X hx
  have inside := hx.1.trans sub
  refine lt_of_le_of_ne (top X inside) ?_
  exact fun e => (card_lt_card hx).not_ge
    (small X (mem_filter.mpr ⟨mem_powerset.mpr inside,e.trans eq⟩))

/-- Every stable set lies in every maximizer for the same ambient set. -/
theorem Stable.subset_maximizer (ok : Stable I C c w B) (nn : ∀ i ∈ I,0 ≤ c i)
    (on : B ⊆ T) (sub : A ⊆ T)
    (best : ∀ X ⊆ T,surplus I C c w X ≤ surplus I C c w A) :
    B ⊆ A := by
  by_contra ne
  have lt := ok _ (show A ∩ B ⊂ B from
    ⟨inter_subset_right,fun h => ne (h.trans inter_subset_left)⟩)
  have hi := best _ (union_subset sub on)
  linarith only [lt,hi,supermodular nn C w A B]

theorem Optimum.largest (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : B ⊆ T) (ok : Stable I C c w B) : B ⊆ A :=
  ok.subset_maximizer nn sub h.sub h.best

theorem Optimum.unique (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (g : Optimum I C c w T B) : A=B :=
  Subset.antisymm (g.largest nn h.sub h.stable) (h.largest nn g.sub g.stable)

theorem Optimum.mono (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (inc : T ⊆ X) (g : Optimum I C c w X B) : A ⊆ B :=
  g.largest nn (h.sub.trans inc) h.stable

section
variable [DecidableEq ι]

theorem change_iff (h : B ⊆ A) :
    surplus I C c w B < surplus I C c w A ↔
      (∑ i ∈ touching I C A \ touching I C B,c i) < ∑ x ∈ A \ B,w x := by
  unfold surplus
  have m := sum_sdiff (f:=w) h
  have n := sum_sdiff (f:=c) (within (C:=C) (I:=I) h)
  constructor <;> intro e <;> linarith only [m,n,e]

theorem Stable.deletion (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (inc : J ⊆ touching I C A) (hit : (A ∩ X).Nonempty)
    (closed : ∀ i ∈ J,A ∩ C i ⊆ X) :
    (∑ i ∈ J,c i) < ∑ x ∈ A ∩ X,w x := by
  have lt : A \ X ⊂ A := by
    obtain ⟨x,hx⟩ := hit
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h a)).2 b⟩
  have price := (change_iff lt.1).mp (ok _ lt)
  have e : A \ (A \ X) = A ∩ X := by ext; simp
  rw [e] at price
  apply lt_of_le_of_lt _ price
  have sub : J ⊆ touching I C A \ touching I C (A \ X) := by
    intro i hi
    refine mem_sdiff.mpr ⟨inc hi,?_⟩
    intro inside
    obtain ⟨_,x,hx,h⟩ := touches.mp inside
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact b (closed i hi (mem_inter.mpr ⟨a,h⟩))
  exact sum_le_sum_of_subset_of_nonneg sub
    fun i h _ => nn i (touches.mp (mem_sdiff.mp h).1).1

theorem Stable.positive (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i) (on : x ∈ A) :
    0 < w x := by
  have e := ok.deletion (J:=∅) (X:={x}) nn (empty_subset _)
    ⟨x,mem_inter.mpr ⟨on,mem_singleton_self _⟩⟩ (by simp)
  simpa [inter_singleton_of_mem on] using e

/-- Every nonempty collection of active indices must see more weight in
the selected elements than its total cost. -/
def Expansion (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ) (A : Finset α) :=
  ∀ J ⊆ touching I C A,J.Nonempty → (∑ i ∈ J,c i) < ∑ x ∈ A ∩ J.biUnion C,w x

theorem Stable.expansion (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i) :
    Expansion I C c w A := by
  intro J sub ne
  apply ok.deletion nn sub
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨_,x,hx,h⟩ := touches.mp (sub hi)
    exact ⟨x,mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨i,hi,h⟩⟩⟩
  exact fun i hi x hx => mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hx).2⟩

theorem Stable.single (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (on : i ∈ touching I C A) : c i < ∑ x ∈ A ∩ C i,w x := by
  simpa using ok.expansion nn {i} (singleton_subset_iff.mpr on) (singleton_nonempty _)

theorem stable_of_expansion (pos : ∀ x ∈ A,0 < w x)
    (expands : Expansion I C c w A) : Stable I C c w A := by
  intro B lt
  apply (change_iff lt.1).mpr
  let J := touching I C A \ touching I C B
  rcases J.eq_empty_or_nonempty with z|ne
  · change (∑ i ∈ J,c i) < _
    rw [z,sum_empty]
    exact sum_pos (fun x h => pos x (mem_sdiff.mp h).1)
      (sdiff_nonempty.mpr lt.2)
  have sub : A ∩ J.biUnion C ⊆ A \ B := by
    intro x hx
    obtain ⟨on,mem⟩ := mem_inter.mp hx
    obtain ⟨i,h,k⟩ := mem_biUnion.mp mem
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨on,fun inside => b (touches.mpr ⟨(touches.mp a).1,x,inside,k⟩)⟩
  exact (expands J sdiff_subset ne).trans_le (sum_le_sum_of_subset_of_nonneg sub
    fun _ h _ => (pos _ (mem_sdiff.mp h).1).le)

/-- Every subset of discarded elements can be paid from the indices that
meet it without meeting the retained set. -/
theorem Optimum.discarded (h : Optimum I C c w T A) (sub : B ⊆ T \ A) :
    (∑ x ∈ B,w x) ≤ ∑ i ∈ touching I C B \ touching I C A,c i := by
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_sdiff.mp (sub hb)).2 ha
  have high := h.best _ (union_subset h.sub (sub.trans sdiff_subset))
  unfold surplus at high
  rw [sum_union dis,touch_union] at high
  have e : touching I C A ∪ touching I C B =
      touching I C A ∪ (touching I C B \ touching I C A) := by
    ext x
    simp only [mem_union,mem_sdiff]
    tauto
  rw [e,sum_union (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)] at high
  linarith only [high]

theorem Optimum.covered (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i) :
    (∑ x ∈ T,w x) ≤ (∑ x ∈ A,w x)+∑ i ∈ touching I C T \ touching I C A,c i := by
  have inc : touching I C (T \ A) \ touching I C A ⊆ touching I C T \ touching I C A :=
    sdiff_subset_sdiff (within sdiff_subset) (Subset.refl _)
  have lt := (h.discarded (Subset.refl _)).trans (sum_le_sum_of_subset_of_nonneg inc
    (fun i h _ => nn i (touches.mp (mem_sdiff.mp h).1).1))
  linarith only [lt,sum_sdiff (f:=w) h.sub]

omit [DecidableEq ι] in
theorem Optimum.cost (h : Optimum I C c w T A) :
    (∑ x ∈ T,w x) ≤ surplus I C c w A + ∑ i ∈ touching I C T,c i :=
  sub_le_iff_le_add.mp (h.best T (Subset.refl _))

end

/-- A fractional cover by indices that actually see retained elements. -/
structure Cover (I : Finset ι) (C : ι → Finset α) (A : Finset α)
    (J : Finset ι) (r : ι → ℝ) : Prop where
  sub : J ⊆ touching I C A
  band : ∀ i ∈ J,0 ≤ r i ∧ r i ≤ 1
  full : ∀ x ∈ A,1 ≤ ∑ i ∈ J with x ∈ C i,r i

theorem Cover.weigh (h : Cover I C A J r) (nn : ∀ x ∈ A,0 ≤ w x) :
    (∑ x ∈ A,w x) ≤ ∑ i ∈ J,r i*(∑ x ∈ A ∩ C i,w x) := by
  calc
    _ ≤ ∑ x ∈ A,(∑ i ∈ J with x ∈ C i,r i)*w x := by
      apply sum_le_sum
      exact fun x hx => le_mul_of_one_le_left (nn x hx) (h.full x hx)
    _ = _ := by
      simp only [sum_filter,mul_sum,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [←sum_filter]
      exact sum_congr (by ext; simp) fun _ _ => rfl

theorem unit_cover (C : ι → Finset α) (all : ∀ x ∈ A,∃ i ∈ I,x ∈ C i) :
    Cover I C A (touching I C A) (fun _ => 1) := by
  refine ⟨Subset.refl _,fun _ _ => ⟨zero_le_one,le_rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,hi,on⟩ := all x hx
  exact le_trans le_rfl (single_le_sum (f:=fun _ => (1:ℝ))
    (fun _ _ => zero_le_one) (mem_filter.mpr ⟨touches.mpr ⟨hi,x,hx,on⟩,on⟩))

section
variable [DecidableEq ι]

def billed (I : Finset ι) (C : ι → Finset α) (T A : Finset α) (J : Finset ι) :=
  J ∪ (touching I C T \ touching I C A)

theorem Cover.billed_sub (h : Cover I C A J r) (inc : A ⊆ T) :
    billed I C T A J ⊆ touching I C T :=
  union_subset (h.sub.trans (within inc)) sdiff_subset

theorem Optimum.bill (ok : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (h : Cover I C A J r) :
    (∑ x ∈ T,w x) ≤
      (∑ i ∈ J,r i*((∑ x ∈ A ∩ C i,w x)-c i)) + ∑ i ∈ billed I C T A J,c i := by
  have dis : Disjoint J (touching I C T \ touching I C A) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (h.sub a)
  have full := h.weigh (w:=w) fun _ hx => (ok.stable.positive nn hx).le
  have le : (∑ i ∈ J,r i*c i) ≤ ∑ i ∈ J,c i := sum_le_sum fun i hi =>
    mul_le_of_le_one_left (nn i (touches.mp (h.sub hi)).1) (h.band i hi).2
  rw [billed,sum_union dis]
  simp only [mul_sub,sum_sub_distrib]
  linarith only [ok.covered nn,full,le]

theorem Optimum.estimate (ok : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (h : Cover I C A J r)
    (fee : ∀ i ∈ J,(∑ x ∈ A ∩ C i,w x) ≤ p i+c i) :
    (∑ x ∈ T,w x) ≤ (∑ i ∈ J,r i*p i)+∑ i ∈ billed I C T A J,c i := by
  apply (ok.bill nn h).trans
  exact add_le_add (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (fee i hi)) (h.band i hi).1) le_rfl

end

/-- Keep the largest proportional discount available at a point, defaulting to zero. -/
def rebate (J : Finset ι) (C : ι → Finset α) (r : ι → ℝ) (x : α) :=
  (insert 0 ((J.filter fun i => x ∈ C i).image r)).max' (by simp)

theorem rebate_nonneg (J : Finset ι) (C : ι → Finset α) (r : ι → ℝ) (x : α) :
    0 ≤ rebate J C r x :=
  le_max' _ _ (mem_insert_self ..)

theorem le_rebate (hi : i ∈ J) (hx : x ∈ C i) : r i ≤ rebate J C r x :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩)))

theorem rebate_lt (h : ∀ i ∈ J,r i < 1) (C : ι → Finset α) (x : α) :
    rebate J C r x < 1 := by
  have a := max'_mem (insert 0 ((J.filter fun i => x ∈ C i).image r)) (by simp)
  rcases mem_insert.mp a with e|e
  · exact e.trans_lt zero_lt_one
  obtain ⟨i,hi,eq⟩ := mem_image.mp e
  exact eq.symm.trans_lt (h i (mem_filter.mp hi).1)

theorem rebate_le (h : ∀ i ∈ J,0 ≤ r i) (C : ι → Finset α) (x : α) :
    rebate J C r x ≤ ∑ i ∈ J with x ∈ C i,r i := by
  have a := max'_mem (insert 0 ((J.filter fun i => x ∈ C i).image r)) (by simp)
  have nn : ∀ i ∈ J.filter (fun j => x ∈ C j),0 ≤ r i :=
    fun i hi => h i (mem_filter.mp hi).1
  rcases mem_insert.mp a with e|e
  · exact e.trans_le (sum_nonneg nn)
  obtain ⟨i,hi,eq⟩ := mem_image.mp e
  exact eq.symm.trans_le (single_le_sum nn hi)

def rate (A : Finset α) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ) (i : ι) :=
  c i / ∑ x ∈ A ∩ C i,w x

def retained (A : Finset α) (J : Finset ι) (C : ι → Finset α) (c : ι → ℝ)
    (w : α → ℝ) (x : α) :=
  w x - rebate J C (rate A C c w) x * w x

theorem Stable.rate_bounds (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (hi : i ∈ touching I C A) : 0 ≤ rate A C c w i ∧ rate A C c w i < 1 := by
  have h := ok.single nn hi
  have z := nn i (touches.mp hi).1
  exact ⟨div_nonneg z (z.trans h.le),(div_lt_one (z.trans_lt h)).mpr h⟩

theorem Stable.paid (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (hi : i ∈ touching I C A) :
    rate A C c w i * (∑ x ∈ A ∩ C i,w x) = c i := by
  exact div_mul_cancel₀ _ ((nn i (touches.mp hi).1).trans_lt (ok.single nn hi)).ne'

theorem Stable.retained_bounds (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : J ⊆ touching I C A) (hx : x ∈ A) :
    0 < retained A J C c w x ∧ retained A J C c w x ≤ w x := by
  have h := ok.positive nn hx
  have lt := rebate_lt (fun i hi => (ok.rate_bounds nn (sub hi)).2) C x
  exact ⟨sub_pos.mpr (mul_lt_of_lt_one_left h lt),
    sub_le_self _ (mul_nonneg (rebate_nonneg ..) h.le)⟩

theorem Stable.cap (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : J ⊆ touching I C A) (hi : i ∈ J) :
    (∑ x ∈ A ∩ C i,retained A J C c w x) ≤ (∑ x ∈ A ∩ C i,w x)-c i := by
  simp only [retained,sum_sub_distrib]
  apply sub_le_sub_left
  calc
    _ = ∑ x ∈ A ∩ C i,rate A C c w i*w x := by rw [←mul_sum,ok.paid nn (sub hi)]
    _ ≤ _ := sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (le_rebate hi (mem_inter.mp hx).2)
        (ok.positive nn (mem_inter.mp hx).1).le

theorem Stable.total_rebate (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : J ⊆ touching I C A) :
    (∑ x ∈ A,w x) ≤ (∑ x ∈ A,retained A J C c w x) + ∑ i ∈ J,c i := by
  have h : (∑ x ∈ A,rebate J C (rate A C c w) x*w x) ≤ ∑ i ∈ J,c i := by
    calc
      _ ≤ ∑ x ∈ A,(∑ i ∈ J with x ∈ C i,rate A C c w i)*w x :=
        sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_right
            (rebate_le (fun i hi => (ok.rate_bounds nn (sub hi)).1) C x)
            (ok.positive nn hx).le
      _ = _ := by
        simp only [sum_filter,sum_mul,ite_mul,zero_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [←sum_filter]
        refine Eq.trans ?_ (ok.paid nn (sub hi))
        rw [mul_sum]
        exact sum_congr (by ext; simp) fun _ _ => rfl
  simp only [retained,sum_sub_distrib]
  linarith only [h]

section
variable [DecidableEq ι]

/-- One choice of retained weights works simultaneously for all subsequent
covers based on the discounted indices. -/
theorem Optimum.retain (ok : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : J ⊆ touching I C A) :
    (∑ x ∈ T,w x) ≤ (∑ x ∈ A,retained A J C c w x) + ∑ i ∈ billed I C T A J,c i := by
  have dis : Disjoint J (touching I C T \ touching I C A) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (sub a)
  rw [billed,sum_union dis]
  linarith only [ok.covered nn,ok.stable.total_rebate nn sub]

omit [DecidableEq ι] in
theorem Stable.retained_cover {K : Finset ι} (ok : Stable I C c w A)
    (nn : ∀ i ∈ I,0 ≤ c i) (sub : J ⊆ touching I C A) (h : Cover I C A K r)
    (small : K ⊆ J) (fee : ∀ i ∈ K,(∑ x ∈ A ∩ C i,w x) ≤ p i+c i) :
    (∑ x ∈ A,retained A J C c w x) ≤ ∑ i ∈ K,r i*p i := by
  apply (h.weigh (w:=retained A J C c w)
    (fun _ hx => (ok.retained_bounds nn sub hx).1.le)).trans
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((ok.cap nn sub (small hi)).trans (sub_le_iff_le_add.mpr (fee i hi))) (h.band i hi).1

end

theorem shift_weight (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ)
    (w : α → ℝ) (A : Finset α) (u : ℝ) :
    surplus I C c (fun x => w x-u) A = surplus I C c w A - A.card*u := by
  simp only [surplus,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

/-- Strict stability persists after a uniform positive decrease of all rewards. -/
theorem Stable.lower (ok : Stable I C c w A) :
    ∃ u : ℝ,0 < u ∧ Stable I C c (fun x => w x-u) A := by
  let f := surplus I C c w
  let L := A.powerset.filter fun B => B ⊂ A
  let d := fun B : Finset α => (f A-f B)/((A.card:ℝ)-B.card)
  let V := insert 1 (L.image d)
  let m := V.min' (by simp [V])
  have pos : 0 < m := by
    have hm : m ∈ V := min'_mem V _
    rcases mem_insert.mp hm with h|h
    · exact zero_lt_one.trans_eq h.symm
    obtain ⟨B,hi,e⟩ := mem_image.mp h
    have s := (mem_filter.mp hi).2
    have lt : (B.card:ℝ) < A.card := by exact_mod_cast card_lt_card s
    exact (div_pos (sub_pos.mpr (ok B s)) (sub_pos.mpr lt)).trans_eq e
  refine ⟨m/2,half_pos pos,?_⟩
  intro B h
  have le : m ≤ d B := min'_le V _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩)))
  have lt : (B.card:ℝ) < A.card := by exact_mod_cast card_lt_card h
  have p := (lt_div_iff₀ (sub_pos.mpr lt)).mp ((half_lt_self pos).trans_le le)
  rw [shift_weight,shift_weight]
  unfold f at p
  linarith only [p]

theorem touch_sub : touching I C A ⊆ I := filter_subset ..

theorem touch_smaller (sub : J ⊆ I) : touching J C A ⊆ touching I C A :=
  fun _ h => touches.mpr ⟨sub (touches.mp h).1,(touches.mp h).2⟩

theorem all_touch (on : J ⊆ touching I C A) : touching J C A = J :=
  Subset.antisymm touch_sub fun _ h => touches.mpr ⟨h,(touches.mp (on h)).2⟩

theorem Stable.restrict (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : J ⊆ I) : Stable J C c w A :=
  stable_of_expansion (fun _ h => ok.positive nn h)
    (fun _ h ne => ok.expansion nn _ (h.trans (touch_smaller sub)) ne)

theorem Stable.cheaper (ok : Stable I C c w A) (nn : ∀ i ∈ I,0 ≤ c i)
    (le : ∀ i ∈ I,r i ≤ c i) : Stable I C r w A := by
  apply stable_of_expansion (fun _ h => ok.positive nn h)
  intro K sub ne
  exact lt_of_le_of_lt (sum_le_sum fun i hi => le i (touch_sub (sub hi)))
    (ok.expansion nn K sub ne)

section
variable [DecidableEq ι]

/-- A block whose deficit is at least the deficit of every subblock.
Taking the whole block merely because it is deficient need not be safe. -/
structure Block (I : Finset ι) (C : ι → Finset α) (c : ι → ℝ) (w : α → ℝ)
    (T : Finset α) (J : Finset ι) : Prop where
  sub : J ⊆ touching I C T
  ne : J.Nonempty
  worst : ∀ K ⊆ J,(∑ x ∈ T ∩ J.biUnion C,w x) - (∑ i ∈ J,c i) ≤
    (∑ x ∈ T ∩ K.biUnion C,w x) - ∑ i ∈ K,c i

omit [DecidableEq ι] in
theorem block_of_failure (bad : ¬ Expansion I C c w T) : ∃ J,Block I C c w T J := by
  unfold Expansion at bad
  push Not at bad
  obtain ⟨J,sub,ne,le⟩ := bad
  let f := fun K : Finset ι => (∑ x ∈ T ∩ K.biUnion C,w x) - ∑ i ∈ K,c i
  let L := J.powerset.filter fun K => K.Nonempty
  obtain ⟨K,hK,low⟩ := L.exists_min_image f
    ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne⟩⟩
  obtain ⟨p,n⟩ := mem_filter.mp hK
  have inc := mem_powerset.mp p
  refine ⟨K,inc.trans sub,n,?_⟩
  intro F h
  rcases F.eq_empty_or_nonempty with e|a
  · subst F
    have u : f K ≤ 0 := (low J (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.refl _),ne⟩)).trans (sub_nonpos.mpr le)
    simpa [f] using u
  exact low F (mem_filter.mpr ⟨mem_powerset.mpr (h.trans inc),a⟩)

theorem Block.avoids (bad : Block I C c w T J) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 ≤ w x) (ok : Stable I C c w A) (sub : A ⊆ T) :
    Disjoint A (J.biUnion C) := by
  refine disjoint_left.mpr ?_
  intro x hx mx
  let K := J \ touching I C A
  have inc : K ⊆ J := sdiff_subset
  have vis : J \ K ⊆ touching I C A := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact Classical.byContradiction fun n => b (mem_sdiff.mpr ⟨a,n⟩)
  have strict := ok.deletion nn vis (X:=J.biUnion C)
    ⟨x,mem_inter.mpr ⟨hx,mx⟩⟩ (fun i hi y h =>
      mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,(mem_inter.mp h).2⟩)
  have sep : Disjoint (A ∩ J.biUnion C) (T ∩ K.biUnion C) := by
    refine disjoint_left.mpr fun y hy my => ?_
    obtain ⟨i,hi,on⟩ := mem_biUnion.mp (mem_inter.mp my).2
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact b (touches.mpr ⟨touch_sub (bad.sub a),y,(mem_inter.mp hy).1,on⟩)
  have incl : (A ∩ J.biUnion C) ∪ (T ∩ K.biUnion C) ⊆ T ∩ J.biUnion C :=
    union_subset (inter_subset_inter sub (Subset.refl _))
      (inter_subset_inter (Subset.refl _) (biUnion_subset_biUnion_of_subset_left C inc))
  have small := sum_le_sum_of_subset_of_nonneg incl
    (fun y hy _ => pw y (mem_inter.mp hy).1)
  rw [sum_union sep] at small
  linarith only [strict,small,bad.worst K inc,sum_sdiff (f:=c) inc]

end

theorem Block.shrinks (bad : Block I C c w T J) : T \ J.biUnion C ⊂ T := by
  obtain ⟨i,hi⟩ := bad.ne
  obtain ⟨_,x,hx,m⟩ := touches.mp (bad.sub hi)
  exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hx)).2 (mem_biUnion.mpr ⟨i,hi,m⟩)⟩

theorem Optimum.peel (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 ≤ w x) (bad : Block I C c w T J) :
    Optimum I C c w (T \ J.biUnion C) A := by
  have sep := bad.avoids nn pw h.stable h.sub
  exact ⟨fun _ hx => mem_sdiff.mpr ⟨h.sub hx,disjoint_left.mp sep hx⟩,
    h.stable,fun _ sub => h.best _ (sub.trans sdiff_subset)⟩

theorem Optimum.done_iff (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 < w x) :
    T=A ↔ ¬ ∃ J,Block I C c w T J := by
  constructor
  · rintro rfl ⟨J,bad⟩
    exact bad.shrinks.2 (h.peel nn (fun x hx => (pw x hx).le) bad).sub
  intro no
  have e : Expansion I C c w T :=
    Classical.byContradiction fun b => no (block_of_failure b)
  exact Subset.antisymm (h.largest nn (Subset.refl _) (stable_of_expansion pw e)) h.sub

section
variable [DecidableEq ι]

theorem Optimum.dual (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (sub : J ⊆ touching I C T) :
    surplus I C c w T - surplus I C c w A ≤
      (∑ x ∈ T ∩ J.biUnion C,w x) - ∑ i ∈ J,c i := by
  have inc : touching I C (T \ J.biUnion C) ⊆ touching I C T \ J := by
    intro i hi
    obtain ⟨_,x,hx,on⟩ := touches.mp hi
    exact mem_sdiff.mpr ⟨within sdiff_subset hi,
      fun hj => (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hj,on⟩)⟩
  have le := sum_le_sum_of_subset_of_nonneg inc
    (fun i hi _ => nn i (touch_sub (mem_sdiff.mp hi).1))
  have eq := sum_sdiff (f:=w) (show T \ J.biUnion C ⊆ T from sdiff_subset)
  rw [show T \ (T \ J.biUnion C) = T ∩ J.biUnion C by ext; simp] at eq
  have b := h.best (T \ J.biUnion C) sdiff_subset
  unfold surplus at b ⊢
  linarith only [b,le,eq,sum_sdiff (f:=c) sub]

theorem Optimum.dual_eq (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 ≤ w x) (eq : J = touching I C T \ touching I C A) :
    surplus I C c w T - surplus I C c w A =
      (∑ x ∈ T ∩ J.biUnion C,w x) - ∑ i ∈ J,c i := by
  subst J
  apply le_antisymm (h.dual nn sdiff_subset)
  have sub : T ∩ (touching I C T \ touching I C A).biUnion C ⊆ T \ A := by
    intro x hx
    obtain ⟨i,hi,s⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,
      fun ha => b (touches.mpr ⟨touch_sub a,x,ha,s⟩)⟩
  have le := sum_le_sum_of_subset_of_nonneg sub
    (fun x hx _ => pw x (mem_sdiff.mp hx).1)
  unfold surplus
  linarith only [le,sum_sdiff (f:=w) h.sub,sum_sdiff (f:=c) (within (C:=C) (I:=I) h.sub)]

theorem Optimum.greatest_block (h : Optimum I C c w T A) (nn : ∀ i ∈ I,0 ≤ c i)
    (pw : ∀ x ∈ T,0 ≤ w x) (eq : J = touching I C T \ touching I C A) :
    (J.Nonempty → Block I C c w T J) ∧ ∀ K,Block I C c w T K → K ⊆ J := by
  have sub : J ⊆ touching I C T := eq.symm ▸ sdiff_subset
  constructor
  · intro ne
    refine ⟨sub,ne,fun K inc => ?_⟩
    exact (h.dual_eq nn pw eq).symm.trans_le (h.dual nn (inc.trans sub))
  intro K b i hi
  rw [eq]
  refine mem_sdiff.mpr ⟨b.sub hi,?_⟩
  intro on
  obtain ⟨_,x,hx,k⟩ := touches.mp on
  exact disjoint_left.mp (b.avoids nn pw h.stable h.sub) hx (mem_biUnion.mpr ⟨i,hi,k⟩)

theorem Optimum.recover (h : Optimum I C c w T A) (pw : ∀ x ∈ T,0 < w x)
    (eq : J = touching I C T \ touching I C A) :
    T \ J.biUnion C = A := by
  subst J
  ext x
  rw [mem_sdiff]
  constructor
  · rintro ⟨on,out⟩
    by_contra no
    have s : ({x} : Finset α) ⊆ T \ A := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨on,no⟩)
    have e : touching I C {x} \ touching I C A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      obtain ⟨_,y,hy,m⟩ := touches.mp a
      rw [mem_singleton.mp hy] at m
      exact out (mem_biUnion.mpr ⟨i,mem_sdiff.mpr
        ⟨within (s.trans sdiff_subset) a,b⟩,m⟩)
    have z := h.discarded s
    rw [e,sum_empty,sum_singleton] at z
    exact (pw x on).not_ge z
  intro hx
  refine ⟨h.sub hx,?_⟩
  intro on
  obtain ⟨i,hi,s⟩ := mem_biUnion.mp on
  obtain ⟨a,b⟩ := mem_sdiff.mp hi
  exact b (touches.mpr ⟨touch_sub a,x,hx,s⟩)

end

end GoldbachCircleToolkit.StrictSurplus
