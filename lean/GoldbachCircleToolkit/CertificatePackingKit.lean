import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Finite.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Hall matchings under arbitrary certificate choices

A monotone map K assigns a finite set of outputs to each finite set
of resources. For each output choose any subset of resources that
already produces it. Match requests to distinct outputs whose chosen
subsets meet the respective request sets, even after banning k outputs.

The exact test counts outputs that disappear completely on deletion
of the resources in a union of requests. A variational argument gives
a subset satisfying the test for any quotas covered by a given fee.
For concave degree costs we split the whole fee into simultaneous
quotas on a family of sets and their individual resources.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.CertificatePacking

open scoped Classical

section

variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]
  {K : Finset α → Finset β} {G H R : Finset α}
  {request : ι → Finset α} {k : ℕ}

/-- K lists the distinct outputs supported by any set of resources.
Only outputs that disappear entirely count towards a deletion. -/
def lost (K : Finset α → Finset β) (G D : Finset α) := K G \ K (G \ D)

/-- A sufficient subset for each output can be chosen adversarially.
One may also ban up to k outputs in total before matching requests. -/
def resilient (K : Finset α → Finset β) (G : Finset α) (request : ι → Finset α)
    (k : ℕ) : Prop :=
  ∀ s : β → Finset α,(∀ z ∈ K G,s z ⊆ G ∧ z ∈ K (s z)) →
  ∀ B : Finset β,B.card ≤ k →
    ∃ f : ι → β,Function.Injective f ∧
      ∀ i,f i ∈ K G \ B ∧ (s (f i) ∩ request i).Nonempty

def cuts (K : Finset α → Finset β) (G : Finset α) (request : ι → Finset α)
    (k : ℕ) : Prop :=
  ∀ J : Finset ι,J.Nonempty → J.card + k ≤ (lost K G (J.biUnion request)).card

theorem hit (mono : Monotone K) {s : Finset α} {z : β} {D : Finset α}
    (inG : s ⊆ G) (cert : z ∈ K s) (gone : z ∈ lost K G D) :
    (s ∩ D).Nonempty := by
  by_contra no
  apply (mem_sdiff.mp gone).2
  apply mono (show s ⊆ G \ D from ?_) cert
  exact fun x hx => mem_sdiff.mpr ⟨inG hx,fun h => no ⟨x,mem_inter.mpr ⟨hx,h⟩⟩⟩

theorem of_cuts [Finite ι] (mono : Monotone K) (h : cuts K G request k) :
    resilient K G request k := by
  intro s cert B cap
  let t (i : ι) := (K G \ B).filter fun z => (s z ∩ request i).Nonempty
  apply (all_card_le_biUnion_card_iff_existsInjective' t).mp
    (show ∀ J : Finset ι,J.card ≤ (J.biUnion t).card from ?_) |>.imp
  · intro f hf
    exact ⟨hf.1,fun i => mem_filter.mp (hf.2 i)⟩
  intro J
  rcases J.eq_empty_or_nonempty with zero | ne
  · simp [zero]
  let D := lost K G (J.biUnion request)
  have sub : D \ B ⊆ J.biUnion t := by
    intro z hz
    obtain ⟨gone,out⟩ := mem_sdiff.mp hz
    have mem := (mem_sdiff.mp gone).1
    obtain ⟨x,hx⟩ := hit mono (cert z mem).1 (cert z mem).2 gone
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨i,hi,xr⟩ := mem_biUnion.mp b
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem,out⟩,
      x,mem_inter.mpr ⟨a,xr⟩⟩⟩
  have size : J.card+k ≤ D.card := h J ne
  have count := card_sdiff_add_card_inter D B
  have paid := card_le_card (show D ∩ B ⊆ B from inter_subset_right)
  exact le_trans (by omega : J.card ≤ (D \ B).card) (card_le_card sub)

/-- To test one cut, choose a certificate avoiding every resource
in that cut whenever this is possible. -/
theorem cuts_of_resilient (h : resilient K G request k) : cuts K G request k := by
  intro J ne
  let D := J.biUnion request
  let L := lost K G D
  obtain ⟨B,sub,card⟩ := exists_subset_card_eq (show min k L.card ≤ L.card from min_le_right ..)
  let s := fun z => if z ∈ K (G \ D) then G \ D else G
  have valid (z : β) (hz : z ∈ K G) : s z ⊆ G ∧ z ∈ K (s z) := by
    unfold s
    split
    · exact ⟨sdiff_subset,by assumption⟩
    · exact ⟨Subset.rfl,hz⟩
  obtain ⟨f,inj,ok⟩ := h s valid B (card.le.trans (min_le_left ..))
  have incl : J.image f ⊆ L \ B := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨mem,⟨x,hx⟩⟩ := ok i
    obtain ⟨live,out⟩ := mem_sdiff.mp mem
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨live,?_⟩,out⟩
    intro keep
    obtain ⟨xs,xr⟩ := mem_inter.mp hx
    simp only [s,ite_eq_left keep] at xs
    exact (mem_sdiff.mp xs).2 (mem_biUnion.mpr ⟨i,hi,xr⟩)
  have bound := card_le_card incl
  rw [card_image_of_injective _ inj,card_sdiff_of_subset sub,card] at bound
  change J.card+k ≤ L.card
  have pos := card_pos.mpr ne
  omega

theorem resilient_iff [Finite ι] (mono : Monotone K) :
    resilient K G request k ↔ cuts K G request k :=
  ⟨cuts_of_resilient,of_cuts mono⟩

def net (K : Finset α → Finset β) (p : Finset α → ℝ) (G : Finset α) :=
  ((K G).card:ℝ)-p G

def strict (K : Finset α → Finset β) (p : Finset α → ℝ) (H : Finset α) : Prop :=
  ∀ R ⊂ H,p H-p R < ((K H \ K R).card:ℝ)

omit [DecidableEq α] in
/-- Maximise net revenue, then minimise the number of resources.
Every proper restriction loses strictly more distinct outputs than
the charge it saves. The initial choice does not depend on requests. -/
theorem select (K : Finset α → Finset β) (p : Finset α → ℝ) (G : Finset α) :
    ∃ H ⊆ G,strict K p H ∧ ∀ R ⊆ G,net K p R ≤ net K p H := by
  let V := G.powerset
  let f := net K p
  obtain ⟨A,ha,top⟩ := V.exists_max_image f ⟨G,mem_powerset.mpr Subset.rfl⟩
  let W := V.filter fun R => f R = f A
  obtain ⟨H,hh,least⟩ := W.exists_min_image Finset.card ⟨A,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨inV,eq⟩ := mem_filter.mp hh
  have sub := mem_powerset.mp inV
  refine ⟨H,sub,?_,fun R hR => (top R (mem_powerset.mpr hR)).trans_eq eq.symm⟩
  intro R hR
  have mem : R ∈ V := mem_powerset.mpr (hR.1.trans sub)
  have lower : f R < f H := by
    rw [eq]
    exact lt_of_le_of_ne (top R mem) fun e =>
      (card_lt_card hR).not_ge (least R (mem_filter.mpr ⟨mem,e⟩))
  have cnt : ((K H).card:ℝ) ≤ ((K H \ K R).card:ℝ)+(K R).card := by
    have h := card_sdiff_add_card_inter (K H) (K R)
    have le := card_le_card (show K H ∩ K R ⊆ K R from inter_subset_right)
    exact_mod_cast (show (K H).card ≤ (K H \ K R).card + (K R).card by omega)
  unfold f net at lower
  linarith only [cnt,lower]



variable {p : Finset α → ℝ}

theorem strict.loss (h : strict K p H) (sub : R ⊆ H) (ne : R.Nonempty) :
    p H-p (H \ R) < ((lost K H R).card:ℝ) :=
  h _ (sdiff_ssubset sub ne)

/-- Every nonempty coalition may ask for all the fees it releases.
Strict comparison leaves one extra output, even for integral fees. -/
theorem strict.resilient [Finite ι] (h : strict K p H) (mono : Monotone K)
    (sub : ∀ i,request i ⊆ H)
    (budget : ∀ J : Finset ι,J.Nonempty →
      (J.card:ℝ)+k ≤ p H-p (H \ J.biUnion request)) :
    CertificatePacking.resilient K H request (k+1) := by
  apply of_cuts mono
  intro J ne
  have pay := budget J ne
  have non : (J.biUnion request).Nonempty := by
    by_contra! no
    have pos : 0 < (J.card:ℝ) := by exact_mod_cast card_pos.mpr ne
    rw [no,sdiff_empty,sub_self] at pay
    linarith only [pay,pos,Nat.cast_nonneg (α:=ℝ) k]
  have inc : J.biUnion request ⊆ H :=
    biUnion_subset_iff_forall_subset.mpr fun i _ => sub i
  have bound : J.card+k < (lost K H (J.biUnion request)).card :=
    by exact_mod_cast pay.trans_lt (h.loss inc non)
  omega

/-- The resources can be selected before specifying the finite
request family and the certificates. -/
theorem choose (mono : Monotone K) (p : Finset α → ℝ) (G : Finset α) :
    ∃ H ⊆ G,net K p G ≤ net K p H ∧ strict K p H ∧
      ∀ (ι : Type) [Finite ι] (request : ι → Finset α) (k : ℕ),
        (∀ i,request i ⊆ H) →
        (∀ J : Finset ι,J.Nonempty →
          (J.card:ℝ)+k ≤ p H-p (H \ J.biUnion request)) →
        resilient K H request (k+1) := by
  obtain ⟨H,sub,h,maximum⟩ := select K p G
  exact ⟨H,sub,maximum G Subset.rfl,h,fun _ _ _ _ => h.resilient mono⟩

/-- Each index gets its own quota. Conditions only have to be checked
on entire groups, even if their resource sets overlap. -/
theorem strict.quotas [Finite ι] (h : strict K p H) (mono : Monotone K)
    (q : ι → ℕ) (sub : ∀ i,request i ⊆ H)
    (budget : ∀ J : Finset ι,J.Nonempty →
      (∑ i ∈ J,(q i:ℝ))+k ≤ p H-p (H \ J.biUnion request)) :
    CertificatePacking.resilient K H (fun i : Σ j,Fin (q j) => request i.1) (k+1) := by
  apply h.resilient (request:=fun i : Σ j,Fin (q j) => request i.1) mono (fun i => sub i.1)
  intro J ne
  let I := J.image Sigma.fst
  have cover : J ⊆ I.sigma (fun i => (univ : Finset (Fin (q i)))) :=
    fun i hi => mem_sigma.mpr ⟨mem_image_of_mem _ hi,mem_univ _⟩
  have size : (J.card:ℝ) ≤ ∑ i ∈ I,(q i:ℝ) := by
    have bound := card_le_card cover
    rw [card_sigma] at bound
    simp only [card_univ,Fintype.card_fin] at bound
    exact_mod_cast bound
  have eq : (J.biUnion fun i => request i.1) = I.biUnion request := by
    ext x
    simp [I]
  rw [eq]
  exact (add_le_add size le_rfl).trans (budget I (ne.image Sigma.fst))

end

/-- An integer fee depending only on the degree. The local rate
at the current degree lower bounds every earlier increment. -/
structure Tariff where
  cost : ℕ → ℕ
  rate : ℕ → ℕ
  zero : cost 0 = 0
  margin : ∀ {m n : ℕ},m ≤ n → cost m + (n-m)*rate n ≤ cost n

namespace Tariff

variable {p : Tariff} {m n : ℕ}

def residual (p : Tariff) (n : ℕ) := p.cost n - n*p.rate n

theorem base (p : Tariff) (n : ℕ) : n*p.rate n ≤ p.cost n := by
  simpa only [p.zero,zero_add,Nat.sub_zero] using p.margin (Nat.zero_le n)

theorem recover (p : Tariff) (n : ℕ) :
    p.residual n + n*p.rate n = p.cost n := Nat.sub_add_cancel (p.base n)

theorem mono (p : Tariff) : Monotone p.cost :=
  fun _ _ le => (Nat.le_add_right ..).trans (p.margin le)

theorem charge (p : Tariff) (h : m ≤ n) :
    (if m = 0 then p.residual n else 0)+(n-m)*p.rate n+p.cost m ≤ p.cost n := by
  split
  next zero => rw [zero,p.zero,Nat.sub_zero,p.recover,add_zero]
  next => rw [zero_add,add_comm];exact p.margin h

/-- A flat entry fee followed by a nonincreasing sequence of prices. -/
def graduated (a : ℕ) (w : ℕ → ℕ) (anti : Antitone w) : Tariff where
  cost n := (if n = 0 then 0 else a) + ∑ j ∈ range n,w (j+1)
  rate := w
  zero := by simp
  margin := by
    intro m n h
    have sub := range_mono h
    have lower : (n-m)*w n ≤ ∑ j ∈ range n \ range m,w (j+1) := by
      convert sum_le_sum (s:=range n \ range m)
        (g:=fun j => w (j+1)) (f:=fun _ => w n)
        (fun j hj => anti (mem_range.mp (mem_sdiff.mp hj).1)) using 1
      simp only [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_range]
    rw [←sum_sdiff sub]
    split_ifs <;> omega

variable {α β ι : Type*} [DecidableEq α] [Fintype ι]
  {S : ι → Finset α} {F : ι → Tariff} {H R D : Finset α}

def total (S : ι → Finset α) (F : ι → Tariff) (H : Finset α) :=
  ∑ i,(F i).cost (S i ∩ H).card

def target (S : ι → Finset α) (H : Finset α) : ι ⊕ ↥H → Finset α
  | .inl i => S i ∩ H
  | .inr e => {e.val}

def quota (S : ι → Finset α) (F : ι → Tariff) (H : Finset α) : ι ⊕ ↥H → ℕ
  | .inl i => (F i).residual (S i ∩ H).card
  | .inr e => ∑ i,if e.val ∈ S i then (F i).rate (S i ∩ H).card else 0

omit [Fintype ι] in
theorem requests_inside (S : ι → Finset α) (H : Finset α) (i : ι ⊕ ↥H) :
    target S H i ⊆ H := by
  cases i with
  | inl => exact inter_subset_right
  | inr e => exact singleton_subset_iff.mpr e.property

theorem star_charge (H D A : Finset α) (p : Tariff) (J : Finset H)
    (inside : ∀ e ∈ J,e.val ∈ D) :
    (∑ e ∈ J,if e.val ∈ A then p.rate (A ∩ H).card else 0) ≤
      ((A ∩ H).card - (A ∩ (H \ D)).card)*p.rate (A ∩ H).card := by
  let L := J.filter fun e => e.val ∈ A
  have sub : L.image Subtype.val ⊆ (A ∩ H) \ (A ∩ (H \ D)) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨j,a⟩ := mem_filter.mp he
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,e.property⟩,?_⟩
    exact fun h => (mem_sdiff.mp (mem_inter.mp h).2).2 (inside _ j)
  have size := card_le_card sub
  rw [card_image_of_injective L Subtype.val_injective,
    card_sdiff_of_subset (inter_subset_inter Subset.rfl sdiff_subset)] at size
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ size

theorem saved (S : ι → Finset α) (F : ι → Tariff) (H D : Finset α)
    (J : Finset (ι ⊕ ↥H)) (incl : ∀ j ∈ J,target S H j ⊆ D) :
    (∑ j ∈ J,quota S F H j) + total S F (H \ D) ≤ total S F H := by
  classical
  have right (e : H) (he : e ∈ J.toRight) : e.val ∈ D :=
    singleton_subset_iff.mp (incl _ (mem_toRight.mp he))
  have left (i : ι) (hi : i ∈ J.toLeft) : S i ∩ (H \ D) = ∅ := by
    rw [←inter_sdiff_assoc]
    exact sdiff_eq_empty_iff_subset.mpr (incl _ (mem_toLeft.mp hi))
  conv_lhs => lhs;rw [←toLeft_disjSum_toRight (u:=J),sum_disjSum]
  simp only [quota,total]
  rw [sum_comm (s:=J.toRight)]
  have eq : (∑ i ∈ J.toLeft,(F i).residual (S i ∩ H).card) =
      ∑ i,if i ∈ J.toLeft then (F i).residual (S i ∩ H).card else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [eq,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have le := card_le_card (inter_subset_inter (Subset.rfl : S i ⊆ S i)
    (show H \ D ⊆ H from sdiff_subset))
  apply le_trans _ ((F i).charge le)
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (star_charge H D (S i) (F i) J.toRight right)
  by_cases h : i ∈ J.toLeft
  · simp [h,left i h]
  simp [h]

theorem quota_total (S : ι → Finset α) (F : ι → Tariff) (H : Finset α) :
    (∑ j,quota S F H j) = total S F H := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [quota,total]
  rw [sum_comm (s:= (univ : Finset H)),←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have key : (∑ e : H,if e.val ∈ S i then (F i).rate (S i ∩ H).card else 0) =
      (S i ∩ H).card*(F i).rate (S i ∩ H).card := by
    rw [univ_eq_attach]
    rw [sum_attach H (fun e => if e ∈ S i then (F i).rate (S i ∩ H).card else 0)]
    rw [←sum_filter,filter_mem_eq_inter,inter_comm H,sum_const,smul_eq_mul]
  rw [key,(F i).recover]

variable [DecidableEq β] {K : Finset α → Finset β}

def supports (S : ι → Finset α) (F : ι → Tariff) (K : Finset α → Finset β)
    (H : Finset α) :=
  strict K (fun D => (total S F D:ℝ)) H

theorem supports.assign (h : supports S F K H) (mono : Monotone K) :
    resilient K H (fun j : Σ i,Fin (quota S F H i) => target S H j.1) 1 := by
  apply strict.quotas (k:=0) h mono (quota S F H) (requests_inside S H)
  intro J _
  simp only [Nat.cast_zero,add_zero,le_sub_iff_add_le]
  have b := saved S F H (J.biUnion (target S H)) J
    (fun j hj => subset_biUnion_of_mem _ hj)
  exact_mod_cast b

theorem supports.charge (h : supports S F K H) (sub : D ⊆ H) (ne : D.Nonempty) :
    total S F H < (lost K H D).card + total S F (H \ D) := by
  have a := strict.loss h sub ne
  rw [sub_lt_iff_lt_add] at a
  exact_mod_cast a

theorem supports.necessary (h : supports S F K H) (i : ι ⊕ ↥H)
    (ne : (target S H i).Nonempty) :
    quota S F H i < (lost K H (target S H i)).card := by
  have pay := h.charge (requests_inside S H i) ne
  have cut := saved S F H (target S H i) {i} (by simp)
  rw [sum_singleton] at cut
  omega

theorem supports.above (h : supports S F K H) (ne : H.Nonempty) :
    total S F H < (K H).card := by
  have pay := h.charge Subset.rfl ne
  have empty : total S F ∅ = 0 := by simp [total,fun i => (F i).zero]
  rw [show H \ H = ∅ from sdiff_eq_empty_iff_subset.mpr Subset.rfl,empty,add_zero] at pay
  exact pay.trans_le (card_le_card sdiff_subset)

/-- Endpoint reserves and individual resource quotas spend exactly
the same total fee. Both are served at once, after any choice of
certificates and even with a single output banned. -/
theorem allocation (K : Finset α → Finset β) (S : ι → Finset α) (F : ι → Tariff)
    (G : Finset α) :
    ∃ H ⊆ G,(K G).card + total S F H ≤ (K H).card + total S F G ∧
      supports S F K H := by
  obtain ⟨H,sub,h,peak⟩ := select K (fun D => (total S F D:ℝ)) G
  refine ⟨H,sub,?_,h⟩
  have gain := peak G Subset.rfl
  unfold net at gain
  have comp : ((K G).card:ℝ) + total S F H ≤ ((K H).card:ℝ) + total S F G := by
    linarith only [gain]
  exact_mod_cast comp

end Tariff

end GoldbachCircleToolkit.CertificatePacking
