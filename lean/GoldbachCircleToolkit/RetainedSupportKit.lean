import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Keeping a marked term in an independent representation

Given a finite weighted sum of vectors, suppose every subsum containing
a chosen index is nonzero. Then the same total can be represented on
an independent subset containing that index, with every new coefficient
nonzero. The proof uses circuit elimination after adjoining the target.
The index type and the ambient vector space may both be infinite.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.RetainedSupport

open Finset

open scoped Classical

variable {α F V : Type} [Field F] [AddCommGroup V] [Module F V] [DecidableEq α]
variable {v : α → V} {p q : α → F} {S T U : Finset α} {i j x : α}

def Vanishes (v : α → V) (S : Finset α) (p : α → F) :=
  ∑ i ∈ S,p i • v i=0

def Restricted (S : Finset α) (p : α → F) (i : α) : F :=
  if i ∈ S then p i else 0

omit [DecidableEq α] in
theorem Vanishes.combine (a : Vanishes v S p) (b : Vanishes v S q) (x : α) :
    Vanishes v S (fun i => q x*p i-p x*q i) := by
  unfold Vanishes at *
  simp only [sub_smul,mul_smul,sum_sub_distrib,←Finset.smul_sum,a,b,smul_zero,sub_zero]

theorem Vanishes.larger (h : Vanishes v S p) (sub : S ⊆ T) :
    Vanishes v T (Restricted S p) := by
  unfold Vanishes
  rw [←sum_subset sub (by intro a _ ha;simp [Restricted,ha])]
  exact (sum_congr rfl fun i hi => by rw [show Restricted S p i=p i from ite_eq_left hi]).trans h

theorem Vanishes.drop (h : Vanishes v S p) (z : p x=0) :
    Vanishes v (S.erase x) p := by
  unfold Vanishes
  exact (sum_subset (erase_subset x S) fun i hi off => by
    have e : i=x := by by_contra ne;exact off (mem_erase.mpr ⟨ne,hi⟩)
    rw [e,z,zero_smul]).trans h

theorem Restricted.inside (p : α → F) (hi : i ∈ S) : Restricted S p i=p i := ite_eq_left hi
theorem Restricted.outside (p : α → F) (hi : i ∉ S) : Restricted S p i=0 := ite_eq_right hi

def Minimal (F : Type) [Field F] [Module F V] (v : α → V) (S : Finset α) :=
  (∃ p : α → F,Vanishes v S p ∧ ∀ i ∈ S,p i ≠ 0) ∧
    (∀ T ⊂ S,∀ q : α → F,Vanishes v T q → ∀ j ∈ T,q j=0) ∧ S.Nonempty

theorem extract (h : Vanishes v S p) (hi : i ∈ S) (pi : p i ≠ 0) :
    ∃ T ⊆ S,i ∈ T ∧ Minimal F v T := by
  let D := S.powerset.filter fun T => i ∈ T ∧ ∃ q : α → F,Vanishes v T q ∧ q i ≠ 0
  have nonempty : D.Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hi,p,h,pi⟩⟩
  obtain ⟨T,hT,best⟩ := exists_min_image D card nonempty
  obtain ⟨mem,it,a,zero,live⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp mem
  have ban (U : Finset α) (inc : U ⊂ T) (is : i ∈ U)
      (b : α → F) (eq : Vanishes v U b) : b i=0 := by
    by_contra ne
    exact (card_lt_card inc).not_ge (best _ (mem_filter.mpr
      ⟨mem_powerset.mpr (inc.1.trans sub),is,b,eq,ne⟩))
  refine ⟨T,sub,it,⟨a,zero,?_⟩,?_,⟨i,it⟩⟩
  · intro x hx dead
    have ne : i ≠ x := by intro e;rw [e] at live;exact live dead
    exact live (ban _ (erase_ssubset hx) (mem_erase.mpr ⟨ne,it⟩) a (zero.drop dead))
  intro U inc b eq j hj
  let c := Restricted U b
  have ci : c i=0 := by
    by_cases e : i ∈ U
    · exact (Restricted.inside b e).trans (ban U inc e b eq)
    exact Restricted.outside b e
  have cj : c j=b j := Restricted.inside b hj
  by_contra ne
  have ij : i ≠ j := by intro e;apply ne;rw [←cj,←e,ci]
  have rel := zero.combine (show Vanishes v T c from eq.larger inc.1) j
  have cut := rel.drop (x:=j) (by ring)
  have z := ban _ (erase_ssubset (inc.1 hj)) (mem_erase.mpr ⟨ij,it⟩) _ cut
  rw [ci,mul_zero,sub_zero,cj] at z
  exact (mul_ne_zero ne live) z

theorem Minimal.remove (a : Minimal F v S) (b : Minimal F v T)
    (ht : x ∈ T) (hi : i ∈ S) (out : i ∉ T) :
    ∃ U ⊆ (S ∪ T).erase x,i ∈ U ∧ Minimal F v U := by
  obtain ⟨p,hp,lp⟩ := a.1
  obtain ⟨q,hq,lq⟩ := b.1
  have rel := (hp.larger (subset_union_left (s₂:=T))).combine
    (hq.larger subset_union_right) x
  have cut := rel.drop (x:=x) (by ring)
  refine extract cut (mem_erase.mpr ⟨fun e => out (e.symm ▸ ht),mem_union_left _ hi⟩) ?_
  rw [Restricted.inside q ht,Restricted.inside p hi,Restricted.outside q out,
    mul_zero,sub_zero]
  exact mul_ne_zero (lq _ ht) (lp _ hi)

theorem Minimal.escapes (a : Minimal F v S) (b : Minimal F v U)
    (sub : U ⊆ (S ∪ T).erase x) (hs : x ∈ S) (hi : i ∈ U) :
    ∃ j ∈ U,j ∈ T ∧ j ∉ S := by
  by_contra! trapped
  have inc : U ⊂ S := by
    refine ⟨fun j hj => ?_,fun back => notMem_erase _ _ (sub (back hs))⟩
    exact (mem_union.mp (mem_erase.mp (sub hj)).2).elim id (trapped j hj)
  obtain ⟨p,hp,lp⟩ := b.1
  exact lp _ hi (a.2.1 U inc p hp _ hi)

/-- The endpoints of two intersecting circuits belong to a common
circuit inside the union. The induction does not require a finite ground set. -/
theorem Minimal.join (a : Minimal F v S) (b : Minimal F v T)
    (hs : x ∈ S) (ht : x ∈ T) (hi : i ∈ S) (hj : j ∈ T) :
    ∃ W ⊆ S ∪ T,i ∈ W ∧ j ∈ W ∧ Minimal F v W := by
  suffices aux : ∀ n : ℕ,(S ∪ T).card=n → ∃ W ⊆ S ∪ T,i ∈ W ∧ j ∈ W ∧ Minimal F v W from
    aux _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing S T i j x with
  | ind n ih =>
    rintro rfl
    by_cases it : i ∈ T
    · exact ⟨T,subset_union_right,it,hj,b⟩
    by_cases js : j ∈ S
    · exact ⟨S,subset_union_left,hi,js,a⟩
    obtain ⟨U,su,iu,u⟩ := a.remove b ht hi it
    obtain ⟨Y,sy,jy,y⟩ := b.remove a hs hj js
    obtain ⟨l,lu,lt,_⟩ := a.escapes u su hs iu
    obtain ⟨r,ry,_,rt⟩ := b.escapes y sy ht jy
    rw [union_comm T S] at sy
    by_cases meet : ∃ k ∈ U,k ∈ Y
    · obtain ⟨k,ku,ky⟩ := meet
      have sub : U ∪ Y ⊂ S ∪ T := ⟨(union_subset su sy).trans (erase_subset ..),
        fun back => notMem_erase _ _ (union_subset su sy (back (mem_union_left _ hs)))⟩
      obtain ⟨W,sw,h,k,c⟩ := ih _ (card_lt_card sub) u y ku ky iu jy rfl
      exact ⟨W,sw.trans sub.1,h,k,c⟩
    have sub : U ∪ T ⊂ S ∪ T := by
      refine ⟨union_subset (su.trans (erase_subset ..)) subset_union_right,fun back => ?_⟩
      have ru := (mem_union.mp (back (mem_erase.mp (sy ry)).2)).resolve_right rt
      exact meet ⟨r,ru,ry⟩
    obtain ⟨W,sw,h,k,c⟩ := ih _ (card_lt_card sub) u b lu lt iu hj rfl
    exact ⟨W,sw.trans sub.1,h,k,c⟩

variable {W : Type} [AddCommGroup W] [Module F W] {w : α → W}

/-- A family of linear relations is generated by its relations of
minimal nonempty support. We state this as a test with a second family. -/
theorem Vanishes.transfer (h : Vanishes v S p)
    (test : ∀ T ⊆ S,Minimal F v T → ∀ q : α → F,Vanishes v T q → Vanishes w T q) :
    Vanishes w S p := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    by_cases nz : ∃ i ∈ S,p i ≠ 0
    · obtain ⟨i,hi,pi⟩ := nz
      obtain ⟨T,sub,it,a⟩ := extract h hi pi
      obtain ⟨q,e,live⟩ := a.1
      let r := Restricted T q
      have vt : Vanishes v S r := e.larger sub
      have wt : Vanishes w S r := (test _ sub a q e).larger sub
      let b (k) := r i*p k-p i*r k
      have bi : b i=0 := by dsimp only [b];ring
      have eq : Vanishes v (S.erase i) b := (h.combine vt i).drop bi
      have low := ih _ (erase_ssubset hi) eq (fun U inc =>
        test U (inc.trans (erase_subset ..)))
      have big : Vanishes w S b := by
        unfold Vanishes
        rw [←add_sum_erase _ _ hi,bi,zero_smul,zero_add]
        exact low
      unfold Vanishes at big wt ⊢
      simp only [b,sub_smul,mul_smul,sum_sub_distrib,←Finset.smul_sum,wt,smul_zero,sub_zero] at big
      have ri : r i ≠ 0 := fun bad => live i it ((Restricted.inside q it).symm.trans bad)
      have cancel := congrArg (fun z => (r i)⁻¹ • z) big
      simpa only [inv_smul_smul₀ ri,smul_zero] using cancel
    push Not at nz
    exact sum_eq_zero (fun i hi => by rw [nz i hi,zero_smul])

def Linked (F : Type) [Field F] [Module F V] (v : α → V) (S : Finset α) (i j : α) :=
  ∃ T ⊆ S,i ∈ T ∧ j ∈ T ∧ Minimal F v T

theorem Linked.along (h : Linked F v S i j) (sub : T ⊆ S)
    (a : Minimal F v T) (mem : j ∈ T) (hx : x ∈ T) : Linked F v S i x := by
  obtain ⟨U,b,iu,ju,u⟩ := h
  obtain ⟨Y,c,rest⟩ := u.join a ju mem iu hx
  exact ⟨Y,c.trans (union_subset b sub),rest⟩

theorem Vanishes.component (h : Vanishes v S p) (i : α) :
    Vanishes v (S.filter (Linked F v S i)) p := by
  let w (j : α) : V := if Linked F v S i j then v j else 0
  have r : Vanishes w S p := by
    refine h.transfer ?_
    intro T sub a q eq
    by_cases hit : ∃ j ∈ T,Linked F v S i j
    · obtain ⟨j,hj,link⟩ := hit
      have all (k) (hk : k ∈ T) : w k=v k := ite_eq_left (link.along sub a hj hk)
      exact (sum_congr rfl (fun k hk => by rw [all k hk])).trans eq
    push Not at hit
    exact sum_eq_zero (fun k hk => by simp [w,hit k hk])
  unfold Vanishes at r ⊢
  simpa only [sum_filter,w,smul_ite,smul_zero] using r

/-- In any vanishing combination, if the terms at i and j cannot be
separated into two vanishing subsums, there is a circuit through both. -/
theorem Vanishes.pair (h : Vanishes v S p) (hi : i ∈ S) (live : p i ≠ 0)
    (together : ∀ T ⊆ S,i ∈ T → Vanishes v T p → j ∈ T) :
    Linked F v S i j := by
  obtain ⟨T,sub,it,a⟩ := extract h hi live
  have self : Linked F v S i i := ⟨T,sub,it,it,a⟩
  exact (mem_filter.mp (together _ (filter_subset ..)
    (mem_filter.mpr ⟨hi,self⟩) (h.component i))).2

variable {R : Finset (Option α)} {b : V}

def extend {β : Type} (b : β) (v : α → β) (i : Option α) := i.elim b v

theorem pick (hi : i ∈ S) (sum : ∑ j ∈ S,p j • v j=b)
    (nozero : ∀ T ⊆ S,i ∈ T → (∑ j ∈ T,p j • v j) ≠ 0) :
    ∃ R ⊆ insertNone S,some i ∈ R ∧ none ∈ R ∧ Minimal F (extend b v) R := by
  have eq : Vanishes (extend b v) (insertNone S) (extend (-1) p) := by
    simp [Vanishes,sum_insertNone,extend,sum]
  have live : extend (-1) p (some i) ≠ 0 := by
    intro dead
    apply nozero {i} (singleton_subset_iff.mpr hi) (mem_singleton_self i)
    change p i=0 at dead
    simp [dead]
  refine eq.pair (some_mem_insertNone.mpr hi) live ?_
  intro T sub mem zero
  by_contra off
  have inc : eraseNone T ⊆ S :=
    fun j hj => some_mem_insertNone.mp (sub (mem_eraseNone.mp hj))
  apply nozero _ inc (mem_eraseNone.mpr mem)
  have same : (eraseNone T).image some=T := by
    rw [image_some_eraseNone,erase_eq_of_notMem off]
  unfold Vanishes at zero
  rw [←same,sum_image (Option.some_injective α).injOn] at zero
  exact zero

theorem Minimal.independent (a : Minimal F (extend b v) R) (nr : none ∈ R) :
    LinearIndepOn F v (eraseNone R) := by
  apply linearIndepOn_iff'.mpr
  intro T p sub eq i hi
  have inc : T.image some ⊂ R := by
    refine ⟨?_,fun back => ?_⟩
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      exact mem_eraseNone.mp (sub hk)
    simpa using back nr
  have vanish : Vanishes (extend b v) (T.image some) (extend 0 p) := by
    rw [Vanishes,sum_image (Option.some_injective α).injOn]
    exact eq
  exact a.2.1 _ inc _ vanish (some i) (mem_image_of_mem _ hi)

theorem Minimal.normalize (a : Minimal F (extend b v) R) (nr : none ∈ R) :
    ∃ q : α → F,(∀ j ∈ eraseNone R,q j ≠ 0) ∧ (∑ j ∈ eraseNone R,q j • v j)=b := by
  obtain ⟨p,eq,live⟩ := a.1
  have nz := neg_ne_zero.mpr (live none nr)
  refine ⟨fun j => (-p none)⁻¹*p (some j),
    fun j hj => mul_ne_zero (inv_ne_zero nz) (live _ (mem_eraseNone.mp hj)),?_⟩
  have old : (∑ j ∈ eraseNone R,p (some j) • v j)=(-p none) • b := by
    have same : insertNone (eraseNone R)=R := by rw [insertNone_eraseNone,insert_eq_of_mem nr]
    unfold Vanishes at eq
    rw [←same,sum_insertNone] at eq
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right eq
  simp only [mul_smul,←Finset.smul_sum,old,inv_smul_smul₀ nz]

/-- Any marked term that does not occur in a vanishing subsum can be
kept, with a nonzero coefficient, on an independent support for the same total. -/
theorem retain (hi : i ∈ S) (sum : ∑ j ∈ S,p j • v j=b)
    (nozero : ∀ T ⊆ S,i ∈ T → (∑ j ∈ T,p j • v j) ≠ 0) :
    ∃ U ⊆ S,i ∈ U ∧ LinearIndepOn F v U ∧ ∃ q : α → F,
      (∀ j ∈ U,q j ≠ 0) ∧ ∑ j ∈ U,q j • v j=b := by
  obtain ⟨R,sub,mem,nr,a⟩ := pick hi sum nozero
  exact ⟨eraseNone R,fun _ hj => some_mem_insertNone.mp (sub (mem_eraseNone.mp hj)),
    mem_eraseNone.mpr mem,a.independent nr,a.normalize nr⟩

end GoldbachCircleToolkit.RetainedSupport
