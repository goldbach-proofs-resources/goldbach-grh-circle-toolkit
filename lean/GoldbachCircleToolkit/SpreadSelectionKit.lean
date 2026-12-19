import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Selecting distinct items under site deletions

Every item has a finite menu of plans. Each plan is a set of records
with nonnegative weights. A record meets at most r sites and disappears
when any of them is deleted. Each plan weighs at most h.

Suppose that after seeing any q or fewer deleted sites, some choice
of one plan per item has remaining weight greater than Y. The theorem
`freeze` chooses a subset of items and one fixed plan per item.
Against every set of k deleted sites the remaining weight is greater
than Y - k * (r * Y / (q + 1) + h).

The selected records can be trimmed to total weight in (Y, Y + h]
with weight at most r * Y / (q + 1) + h at every site. The theorem
`select` allows general site loads and a separate per-site increment
bound. Only the item values must be monotone.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.SpreadSelection

open scoped Classical

section

variable {ι α : Type*}
  {I K : Finset ι} {Ω V W : Finset α} {q : ℕ}
  {Y r h b a : ℝ} {i : ι} {x : α}
  {p : Finset α → ι → ℝ} {w : Finset α → ι → α → ℝ}
  {D : ι → Finset α}

def allowed (Ω : Finset α) (q : ℕ) (V : Finset α) := V ⊆ Ω ∧ V.card ≤ q

/-- At a deletion set V, each item i has a value p V i and a load
on every site. Only the value must decrease as more sites are deleted. -/
def feasible (I : Finset ι) (Ω : Finset α) (q : ℕ) (r h b : ℝ)
    (p : Finset α → ι → ℝ) (w : Finset α → ι → α → ℝ) :=
  ∀ V,allowed Ω q V → ∀ i ∈ I,
    p V i ≤ h ∧ (∑ x ∈ Ω,w V i x) ≤ r*p V i ∧
    (∀ x ∈ Ω,0 ≤ w V i x ∧ w V i x ≤ b ∧ (x ∈ V → w V i x = 0)) ∧
    ∀ W,allowed Ω q W → V ⊆ W → p W i ≤ p V i

def value (p : Finset α → ι → ℝ) (K : Finset ι) (D : ι → Finset α) :=
  ∑ i ∈ K,p (D i) i

def load (w : Finset α → ι → α → ℝ) (K : Finset ι) (D : ι → Finset α) (x : α) :=
  ∑ i ∈ K,w (D i) i x

def full (Ω : Finset α) (w : Finset α → ι → α → ℝ) (a : ℝ)
    (K : Finset ι) (D : ι → Finset α) :=
  Ω.filter fun x => a < load w K D x

def prepared (I : Finset ι) (Ω : Finset α) (q : ℕ)
    (w : Finset α → ι → α → ℝ) (a b : ℝ) (K : Finset ι) (D : ι → Finset α) :=
  K ⊆ I ∧ (∀ i ∈ K,allowed Ω q (D i) ∧ D i ⊆ full Ω w a K D) ∧
    (∀ i ∈ K,∀ j ∈ K,D i ⊆ D j ∨ D j ⊆ D i) ∧
    ∀ x ∈ Ω,load w K D x ≤ a+b

theorem full_allowed (ok : feasible I Ω q r h b p w)
    (rp : 0 ≤ r) (ap : 0 ≤ a) (room : r*Y ≤ (q+1:ℝ)*a)
    (ready : prepared I Ω q w a b K D) (small : value p K D ≤ Y) :
    allowed Ω q (full Ω w a K D) := by
  let V := full Ω w a K D
  have sub : V ⊆ Ω := filter_subset ..
  refine ⟨sub,?_⟩
  by_contra! too
  have big : (q+1:ℝ) ≤ V.card := by exact_mod_cast too
  have wide : V.Nonempty := card_pos.mp (Nat.zero_le q |>.trans_lt too)
  have above : V.card*a < ∑ x ∈ V,load w K D x := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_lt_sum_of_nonempty wide (fun _ hx => (mem_filter.mp hx).2)
  have data i hi := ok _ (ready.2.1 i hi).1 i (ready.1 hi)
  have upper : (∑ x ∈ V,load w K D x) ≤ r*value p K D := by
    rw [value,mul_sum]
    unfold load
    rw [sum_comm]
    exact sum_le_sum fun i hi => (sum_le_sum_of_subset_of_nonneg sub
      (fun x hx _ => ((data i hi).2.2.1 x hx).1)).trans (data i hi).2.1
  exact above.not_ge (upper.trans ((mul_le_mul_of_nonneg_left small rp).trans
    (room.trans (mul_le_mul_of_nonneg_right big ap))))

variable [DecidableEq ι]

theorem fresh_item (ok : feasible I Ω q r h b p w)
    (ready : prepared I Ω q w a b K D) (small : value p K D ≤ Y)
    (can : allowed Ω q (full Ω w a K D))
    (rich : ∀ V,allowed Ω q V → Y < ∑ i ∈ I,p V i) :
    ∃ i ∈ I,i ∉ K ∧ 0 < p (full Ω w a K D) i := by
  let V := full Ω w a K D
  by_contra! none
  have cap : (∑ i ∈ K,p V i) ≤ value p K D :=
    sum_le_sum fun i hi => (ok _ (ready.2.1 i hi).1 _ (ready.1 hi)).2.2.2 V can (ready.2.1 i hi).2
  apply (rich V can).not_ge
  rw [←sum_sdiff ready.1]
  apply add_le_of_nonpos_of_le _ (cap.trans small)
  exact sum_nonpos fun i hi => none _ (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2

theorem add_item (p : Finset α → ι → ℝ) (D : ι → Finset α)
    (V : Finset α) (off : i ∉ K) :
    value p (insert i K) (Function.update D i V) = p V i + value p K D := by
  rw [value,sum_insert off,Function.update_self]
  exact congrArg (p V i + ·) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun e => off (e ▸ hj))])

theorem load_step (w : Finset α → ι → α → ℝ) (D : ι → Finset α)
    (V : Finset α) (off : i ∉ K) (x : α) :
    load w (insert i K) (Function.update D i V) x = w V i x + load w K D x :=
  add_item (fun S j => w S j x) D V off

theorem insert_bounds (ok : feasible I Ω q r h b p w)
    (ready : prepared I Ω q w a b K D) (can : allowed Ω q (full Ω w a K D))
    (on : i ∈ I) (off : i ∉ K) :
    let V := full Ω w a K D
    let F := Function.update D i V
    V ⊆ full Ω w a (insert i K) F ∧
      ∀ x ∈ Ω,load w (insert i K) F x ≤ a+b := by
  intro V F
  have bound := (ok V can i on).2.2.1
  have same (x) (hx : x ∈ V) :
      load w (insert i K) F x = load w K D x := by
    rw [show F = Function.update D i V from rfl,load_step w D V off,(bound x (can.1 hx)).2.2 hx,zero_add]
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨can.1 hx,(mem_filter.mp hx).2.trans_eq (same _ hx).symm⟩
  intro x hx
  by_cases hv : x ∈ V
  · exact (same x hv).trans_le (ready.2.2.2 x hx)
  have low : load w K D x ≤ a := le_of_not_gt fun high => hv (mem_filter.mpr ⟨hx,high⟩)
  rw [show F = Function.update D i V from rfl,load_step w D V off,add_comm]
  exact add_le_add low (bound x hx).2.1

theorem insert_prepared (ok : feasible I Ω q r h b p w)
    (ready : prepared I Ω q w a b K D) (can : allowed Ω q (full Ω w a K D))
    (on : i ∈ I) (off : i ∉ K) :
    prepared I Ω q w a b (insert i K) (Function.update D i (full Ω w a K D)) := by
  let V := full Ω w a K D
  let F := Function.update D i V
  have eq j hj : F j = D j :=
    Function.update_of_ne (show j ≠ i from fun e => off (e ▸ (hj : j ∈ K))) _ _
  have head : F i = V := Function.update_self ..
  obtain ⟨sub,cap⟩ := insert_bounds ok ready can on off
  have inside : ∀ j ∈ insert i K,allowed Ω q (F j) ∧ F j ⊆ V := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hold
    · rw [head]
      exact ⟨can,Subset.refl _⟩
    rw [eq j hold]
    exact ready.2.1 _ hold
  refine ⟨insert_subset on ready.1,fun j hj =>
    ⟨(inside j hj).1,(inside j hj).2.trans sub⟩,?_,cap⟩
  change ∀ j ∈ insert i K,∀ k ∈ insert i K,F j ⊆ F k ∨ F k ⊆ F j
  intro j hj k hk
  rcases mem_insert.mp hj with rfl | old
  · exact Or.inr (head.symm ▸ (inside _ hk).2)
  rcases mem_insert.mp hk with rfl | keep
  · exact Or.inl (head.symm ▸ (inside _ hj).2)
  rw [eq _ old,eq _ keep]
  exact ready.2.2.1 _ old _ keep

theorem make_step (ok : feasible I Ω q r h b p w) (rp : 0 ≤ r) (ap : 0 ≤ a)
    (room : r*Y ≤ (q+1:ℝ)*a) (rich : ∀ V,allowed Ω q V → Y < ∑ i ∈ I,p V i)
    (ready : prepared I Ω q w a b K D)
    (small : value p K D ≤ Y) (pos : ∀ i ∈ K,0 < p (D i) i) :
    ∃ K' D',prepared I Ω q w a b K' D' ∧ K'.card = K.card+1 ∧
      value p K' D' ≤ Y+h ∧ ∀ i ∈ K',0 < p (D' i) i := by
  let V := full Ω w a K D
  have can := full_allowed ok rp ap room ready small
  obtain ⟨i,on,off,pp⟩ := fresh_item ok ready small can rich
  refine ⟨insert i K,Function.update D i V,insert_prepared ok ready can on off,
    card_insert_of_notMem off,?_,?_⟩
  · rw [add_item p D V off,add_comm]
    exact add_le_add small (ok V can i on).1
  intro j hj
  rcases mem_insert.mp hj with rfl | old
  · rwa [Function.update_self]
  rw [Function.update_of_ne (show j ≠ i from fun e => off (e ▸ old))]
  exact pos _ old

/-- If deletion of q sites always leaves value greater than Y, choose
distinct items at nested deletion sets. The resulting selection still
beats Y and no individual site carries more than a + b. -/
theorem spread (ok : feasible I Ω q r h b p w)
    (yp : 0 ≤ Y) (rp : 0 ≤ r) (hp : 0 ≤ h) (bp : 0 ≤ b) (ap : 0 ≤ a)
    (room : r*Y ≤ (q+1:ℝ)*a) (rich : ∀ V,allowed Ω q V → Y < ∑ i ∈ I,p V i) :
    ∃ K D,prepared I Ω q w a b K D ∧ Y < value p K D ∧
      value p K D ≤ Y+h ∧ ∀ i ∈ K,0 < p (D i) i := by
  by_contra no
  have build : ∀ n : ℕ,∃ K D,prepared I Ω q w a b K D ∧ K.card = n ∧
      value p K D ≤ Y+h ∧ ∀ i ∈ K,0 < p (D i) i := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅,fun _ => ∅,?_,rfl,?_,by simp⟩
      · simp [prepared,load,add_nonneg ap bp]
      simp [value,add_nonneg yp hp]
    | succ n ih =>
      obtain ⟨K,D,ready,eq,bound,pos⟩ := ih
      have small : value p K D ≤ Y := le_of_not_gt fun high =>
        no ⟨K,D,ready,high,bound,pos⟩
      rw [←eq]
      exact make_step ok rp ap room rich ready small pos
  obtain ⟨K,D,ready,eq,_⟩ := build (I.card+1)
  exact Nat.not_succ_le_self I.card (eq.symm.trans_le (card_le_card ready.1))

/-- With total load at most r times value, the site bound is
r * Y / (q + 1) plus the individual site bound b. -/
theorem select (ok : feasible I Ω q r h b p w)
    (yp : 0 ≤ Y) (rp : 0 ≤ r) (hp : 0 ≤ h) (bp : 0 ≤ b)
    (rich : ∀ V,allowed Ω q V → Y < ∑ i ∈ I,p V i) :
    ∃ K ⊆ I,∃ D : ι → Finset α,(∀ i ∈ K,allowed Ω q (D i) ∧ 0 < p (D i) i) ∧
      (∀ i ∈ K,∀ j ∈ K,D i ⊆ D j ∨ D j ⊆ D i) ∧
      Y < value p K D ∧ value p K D ≤ Y+h ∧
      ∀ x ∈ Ω,load w K D x ≤ r*Y/(q+1:ℝ)+b := by
  let a := r*Y/(q+1:ℝ)
  have room : r*Y ≤ (q+1:ℝ)*a := by
    unfold a
    rw [mul_div_cancel₀ _ (by positivity : (q+1:ℝ) ≠ 0)]
  obtain ⟨K,D,s,low,high,pos⟩ := spread ok yp rp hp bp (by unfold a; positivity) room rich
  exact ⟨K,s.1,D,fun i hi => ⟨(s.2.1 i hi).1,pos _ hi⟩,s.2.2.1,low,high,s.2.2.2⟩

end

section

variable {ι α β : Type*}
  {I K : Finset ι} {Ω V W : Finset α} {q : ℕ}
  {Y r h b a : ℝ} {i : ι} {x : α}
  {J A : Finset β} {g : β → Finset α} {u : β → ℝ} {e : β}
  {family : Finset α → ι → Finset β} {D : ι → Finset α}

def atSite (g : β → Finset α) (u : β → ℝ) (A : Finset β) (x : α) :=
  ∑ e ∈ A,if x ∈ g e then u e else 0

def surviving (g : β → Finset α) (A : Finset β) (V : Finset α) :=
  A.filter fun e => Disjoint (g e) V

theorem site_bound (nn : ∀ e ∈ A,0 ≤ u e) (g : β → Finset α) (x : α) :
    0 ≤ atSite g u A x ∧ atSite g u A x ≤ ∑ e ∈ A,u e := by
  unfold atSite
  constructor
  · exact sum_nonneg fun e he => by split <;> first | exact le_rfl | exact nn e he
  exact sum_le_sum fun e he => by split <;> first | exact le_rfl | exact nn e he

theorem avoids (clear : ∀ e ∈ A,Disjoint (g e) V) (on : x ∈ V) (u : β → ℝ) :
    atSite g u A x = 0 :=
  sum_eq_zero fun e he => ite_eq_right (fun h => disjoint_left.mp (clear e he) h on)

theorem load_bound (nn : ∀ e ∈ A,0 ≤ u e)
    (rank : ∀ e ∈ A,((g e).card:ℝ) ≤ r) (Ω : Finset α) :
    (∑ x ∈ Ω,atSite g u A x) ≤ r*(∑ e ∈ A,u e) := by
  unfold atSite
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e he
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card
    (show (Ω.filter fun x => x ∈ g e) ⊆ g e from fun _ hx => (mem_filter.mp hx).2))).trans
      (rank e he)) (nn e he)

theorem erasure (nn : ∀ e ∈ A,0 ≤ u e) (g : β → Finset α) (V : Finset α) :
    (∑ e ∈ A,u e) ≤ (∑ e ∈ surviving g A V,u e)+∑ x ∈ V,atSite g u A x := by
  unfold surviving atSite
  rw [sum_filter,sum_comm,←sum_add_distrib]
  apply sum_le_sum
  intro e he
  have bound (x : α) (_ : x ∈ V) : 0 ≤ if x ∈ g e then u e else 0 :=
    by split <;> first | exact le_rfl | exact nn e he
  split
  · exact le_add_of_nonneg_right (sum_nonneg bound)
  rename_i no
  obtain ⟨x,hx,on⟩ := not_disjoint_iff.mp no
  rw [zero_add]
  exact (ite_eq_left hx : (if x ∈ g e then u e else 0)=u e).symm.trans_le
    (single_le_sum bound on)

theorem erasure_sum {F : ι → Finset β}
    (nn : ∀ i ∈ K,∀ e ∈ F i,0 ≤ u e)
    (cost : ∀ x,∑ i ∈ K,atSite g u (F i) x ≤ b) (V : Finset α) :
    (∑ i ∈ K,∑ e ∈ F i,u e) ≤
      (∑ i ∈ K,∑ e ∈ surviving g (F i) V,u e)+V.card*b := by
  have d := sum_le_sum fun i hi => erasure (nn i hi) g V
  rw [sum_add_distrib,sum_comm (s:=K) (t:=V)] at d
  apply d.trans
  rw [←nsmul_eq_mul,←sum_const]
  exact add_le_add le_rfl (sum_le_sum fun x _ => cost x)

def weight (u : β → ℝ) (family : Finset α → ι → Finset β) (V : Finset α) (i : ι) :=
  ∑ e ∈ family V i,u e

def eligible (I : Finset ι) (J : Finset β) (g : β → Finset α)
    (u : β → ℝ) (q : ℕ) (h : ℝ) (family : Finset α → ι → Finset β) :=
  ∀ V : Finset α,V.card ≤ q → ∀ i ∈ I,
    family V i ⊆ surviving g J V ∧ weight u family V i ≤ h ∧
    ∀ W : Finset α,W.card ≤ q → V ⊆ W → weight u family W i ≤ weight u family V i

theorem edge_feasible (ok : eligible I J g u q h family)
    (nn : ∀ e ∈ J,0 ≤ u e) (rank : ∀ e ∈ J,((g e).card:ℝ) ≤ r) (Ω : Finset α) :
    feasible I Ω q r h h (weight u family) (fun V i => atSite g u (family V i)) := by
  intro V hv i hi
  obtain ⟨sub,bound,mono⟩ := ok V hv.2 i hi
  have inside : family V i ⊆ J := sub.trans (filter_subset ..)
  have nn' e he := nn e (inside he)
  refine ⟨bound,load_bound nn' (fun e he => rank e (inside he)) Ω,?_,fun W hw => mono W hw.2⟩
  intro x _
  obtain ⟨low,high⟩ := site_bound nn' g x
  exact ⟨low,high.trans bound,fun hx => avoids (fun _ he => (mem_filter.mp (sub he)).2) hx u⟩

/-- Select one surviving bundle per chosen item. Each item uses one
of a nested sequence of deletion sets. Once chosen, the bundles are
kept fixed for every further deletion test, with no budget restriction
on the new test. -/
theorem select_bundles (ok : eligible I J g u q h family)
    (nn : ∀ e ∈ J,0 ≤ u e) (rank : ∀ e ∈ J,((g e).card:ℝ) ≤ r)
    (yp : 0 ≤ Y) (rp : 0 ≤ r) (hp : 0 ≤ h)
    (rich : ∀ V : Finset α,V.card ≤ q → Y < ∑ i ∈ I,weight u family V i) :
    ∃ K ⊆ I,∃ D : ι → Finset α,
      (∀ i ∈ K,(D i).card ≤ q ∧ 0 < weight u family (D i) i) ∧
      (∀ i ∈ K,∀ j ∈ K,D i ⊆ D j ∨ D j ⊆ D i) ∧
      let F i := family (D i) i
      let a := r*Y/(q+1:ℝ)+h
      let Z := ∑ i ∈ K,∑ e ∈ F i,u e
      Y < Z ∧ Z ≤ Y+h ∧
      (∀ x,∑ i ∈ K,atSite g u (F i) x ≤ a) ∧
      ∀ V : Finset α,Z ≤ (∑ i ∈ K,∑ e ∈ surviving g (F i) V,u e)+V.card*a := by
  let Ω := J.biUnion g
  obtain ⟨K,sub,D,can,chain,low,high,bound⟩ := select (edge_feasible ok nn rank Ω)
    yp rp hp hp (fun V hv => rich V hv.2)
  let F i := family (D i) i
  have inside i hi : F i ⊆ J :=
    (ok _ (can i hi).1.2 _ (sub hi)).1.trans (filter_subset ..)
  have cap : ∀ x,∑ i ∈ K,atSite g u (F i) x ≤ r*Y/(q+1:ℝ)+h := by
    intro x
    by_cases hx : x ∈ Ω
    · exact bound x hx
    have zero : (∑ i ∈ K,atSite g u (F i) x) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact sum_eq_zero fun e he => ite_eq_right fun hit =>
        hx (mem_biUnion.mpr ⟨e,inside i hi he,hit⟩)
    rw [zero]
    positivity
  exact ⟨K,sub,D,fun i hi => ⟨(can i hi).1.2,(can i hi).2⟩,chain,low,high,cap,
    erasure_sum (fun i hi e he => nn e (inside i hi he)) cap⟩

variable {σ : Type*} {plans : ι → Finset σ} {edges : ι → σ → Finset β}
  {choosePlan : Finset α → ι → σ}

def retainedValue (g : β → Finset α) (u : β → ℝ) (edges : ι → σ → Finset β)
    (V : Finset α) (i : ι) (s : σ) := ∑ e ∈ surviving g (edges i s) V,u e

def optimal (I : Finset ι) (plans : ι → Finset σ) (edges : ι → σ → Finset β)
    (g : β → Finset α) (u : β → ℝ) (choosePlan : Finset α → ι → σ) :=
  ∀ V,∀ i ∈ I,choosePlan V i ∈ plans i ∧
    ∀ s ∈ plans i,retainedValue g u edges V i s ≤ retainedValue g u edges V i (choosePlan V i)

theorem optimizers {base : ι → σ} (possible : ∀ i ∈ I,base i ∈ plans i)
    (edges : ι → σ → Finset β) (g : β → Finset α) (u : β → ℝ) :
    ∃ f,optimal I plans edges g u f := by
  have per (V : Finset α) (i : ι) :
      ∃ t : σ,i ∈ I → t ∈ plans i ∧ ∀ s ∈ plans i,
        retainedValue g u edges V i s ≤ retainedValue g u edges V i t := by
    by_cases on : i ∈ I
    · obtain ⟨t,ht,h⟩ := (plans i).exists_max_image (retainedValue g u edges V i)
        ⟨_,possible i on⟩
      exact ⟨t,fun _ => ⟨ht,h⟩⟩
    exact ⟨base i,fun h => (on h).elim⟩
  choose f hf using per
  exact ⟨f,hf⟩

theorem surviving_mono {A' : Finset β} (sub : A ⊆ A') (more : V ⊆ W) :
    surviving g A W ⊆ surviving g A' V := by
  intro e he
  obtain ⟨mem,no⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨sub mem,Disjoint.mono_right more no⟩

theorem plan_eligible (best : optimal I plans edges g u choosePlan)
    (sub : ∀ i ∈ I,∀ s ∈ plans i,edges i s ⊆ J)
    (nn : ∀ e ∈ J,0 ≤ u e) (cap : ∀ i ∈ I,∀ s ∈ plans i,(∑ e ∈ edges i s,u e) ≤ h)
    (q : ℕ) :
    eligible I J g u q h (fun V i => surviving g (edges i (choosePlan V i)) V) := by
  intro V _ i hi
  have sv := sub _ hi _ (best V i hi).1
  refine ⟨surviving_mono sv (Subset.refl _),?_,?_⟩
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun e he _ => nn e (sv he))).trans (cap _ hi _ (best V i hi).1)
  intro W _ more
  have sw := sub _ hi _ (best W i hi).1
  have keep := surviving_mono (g:=g) (Subset.refl (edges i (choosePlan W i))) more
  exact (sum_le_sum_of_subset_of_nonneg keep (fun e he _ => nn e (sw (mem_filter.mp he).1))).trans
    ((best V i hi).2 _ (best W i hi).1)

/-- A choice made after seeing the deleted sites gives a single
deterministic choice with a quantitative guarantee against all
deletions. It suffices to choose the plans on a subset of the items. -/
theorem freeze (sub : ∀ i ∈ I,∀ s ∈ plans i,edges i s ⊆ J)
    (nn : ∀ e ∈ J,0 ≤ u e) (rank : ∀ e ∈ J,((g e).card:ℝ) ≤ r)
    (cap : ∀ i ∈ I,∀ s ∈ plans i,(∑ e ∈ edges i s,u e) ≤ h)
    (yp : 0 ≤ Y) (rp : 0 ≤ r) (hp : 0 ≤ h)
    (rich : ∀ V : Finset α,V.card ≤ q → ∃ f : ι → σ,(∀ i ∈ I,f i ∈ plans i) ∧
      Y < ∑ i ∈ I,retainedValue g u edges V i (f i)) :
    ∃ K ⊆ I,∃ f : ι → σ,(∀ i ∈ I,f i ∈ plans i) ∧
      ∃ D : ι → Finset α,(∀ i ∈ K,(D i).card ≤ q ∧
        0 < retainedValue g u edges (D i) i (f i)) ∧
      (∀ i ∈ K,∀ j ∈ K,D i ⊆ D j ∨ D j ⊆ D i) ∧
      let F i := surviving g (edges i (f i)) (D i)
      let a := r*Y/(q+1:ℝ)+h
      let Z := ∑ i ∈ K,∑ e ∈ F i,u e
      Y < Z ∧ Z ≤ Y+h ∧
      (∀ x,∑ i ∈ K,atSite g u (F i) x ≤ a) ∧
      ∀ V : Finset α,Z ≤ (∑ i ∈ K,retainedValue g u edges V i (f i))+V.card*a := by
  obtain ⟨base,possible,_⟩ := rich ∅ (by simp)
  obtain ⟨c,best⟩ := optimizers possible edges g u
  have ok := plan_eligible best sub nn cap q
  have gt (V : Finset α) (hv : V.card ≤ q) :
      Y < ∑ i ∈ I,retainedValue g u edges V i (c V i) := by
    obtain ⟨f,on,high⟩ := rich V hv
    exact high.trans_le (sum_le_sum fun i hi => (best V i hi).2 _ (on i hi))
  obtain ⟨K,inc,D,pos,chain,low,high,bound,keep⟩ := select_bundles ok nn rank yp rp hp gt
  let f i := c (D i) i
  have on i hi : f i ∈ plans i := (best (D i) i hi).1
  refine ⟨K,inc,f,on,D,pos,chain,low,high,bound,?_⟩
  intro V
  apply (keep V).trans
  apply add_le_add_left
  apply sum_le_sum
  intro i hi
  have more := surviving_mono (g:=g) (show surviving g (edges i (f i)) (D i) ⊆ edges i (f i)
    from filter_subset ..) (Subset.refl V)
  exact sum_le_sum_of_subset_of_nonneg more (fun e he _ => nn e
    (sub _ (inc hi) _ (on i (inc hi)) (mem_filter.mp he).1))

end

end GoldbachCircleToolkit.SpreadSelection
