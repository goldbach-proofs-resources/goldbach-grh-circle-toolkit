import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of support counts on fixed-size subsets

Choose s of b vertices without replacement. Each label i is counted
when all vertices in its support f i have been chosen. Labels may
share a support. At step r of the moment expansion fix the supports
already seen, and charge only the remaining vertices of each label.

A second counting argument transports the tail bounds to one common
permutation of a prescribed family of windows. Window sizes and
forbidden families may vary with the window.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset
noncomputable section

namespace GoldbachCircleToolkit.SubsetMoment

open scoped Classical
variable {α ι : Type*} [DecidableEq α] {B D A W : Finset α} {s d k n : ℕ} {x : α}
variable {E : Finset ι} {f : ι → Finset α} {p C Y : ℝ}

def extensions (B : Finset α) (s : ℕ) (D : Finset α) :=
  (powersetCard s B).filter fun A => D ⊆ A

theorem mem_extensions : A ∈ extensions B s D ↔ A ⊆ B ∧ A.card=s ∧ D ⊆ A := by
  simp only [extensions,mem_filter,mem_powersetCard,and_assoc]

theorem extensions_empty (B : Finset α) (s : ℕ) :
    extensions B s ∅ = powersetCard s B := filter_true_of_mem fun _ _ => empty_subset _

theorem extensions_card (sub : D ⊆ B) (le : s ≤ B.card) :
    (extensions B s D).card = (B.card-D.card).choose (B.card-s) := by
  rw [←card_sdiff_of_subset sub,←card_powersetCard]
  apply card_bij' (fun A _ => B \ A) (fun W _ => B \ W)
  · intro A h
    obtain ⟨inc,eq,l⟩ := mem_extensions.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (Subset.refl _) l,
      (card_sdiff_of_subset inc).trans (by rw [eq])⟩
  · intro W h
    obtain ⟨inc,eq⟩ := mem_powersetCard.mp h
    rw [mem_extensions,card_sdiff_of_subset (inc.trans sdiff_subset),eq]
    refine ⟨sdiff_subset,by omega,?_⟩
    intro x hx
    exact mem_sdiff.mpr ⟨sub hx,fun hw => (mem_sdiff.mp (inc hw)).2 hx⟩
  · intro A h
    exact Finset.sdiff_sdiff_eq_self (mem_extensions.mp h).1
  intro W h
  exact Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp h).1.trans sdiff_subset)

private theorem next_count (sub : D ⊆ B) (le : s ≤ B.card) (on : x ∈ B) (off : x ∉ D) :
    (extensions B s (insert x D)).card * B.card ≤ (extensions B s D).card * s := by
  have inside := insert_subset on sub
  have small := card_le_card inside
  rw [card_insert_of_notMem off] at small
  rw [extensions_card inside le,extensions_card sub le,card_insert_of_notMem off]
  let n := B.card-(D.card+1)
  let k := B.card-s
  have eq : n+1 = B.card-D.card := by unfold n;omega
  have fee := Nat.choose_mul_succ_eq n k
  rw [eq,show B.card-D.card-k = s-D.card by unfold k;omega] at fee
  change n.choose k*B.card ≤ (B.card-D.card).choose k*s
  apply le_of_mul_le_mul_right _ (show 0 < B.card-D.card by omega)
  rw [mul_right_comm,fee,mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  by_cases h : s ≤ D.card
  · rw [Nat.sub_eq_zero_of_le h,zero_mul];exact Nat.zero_le _
  have a := Nat.sub_add_cancel (show D.card ≤ s by omega)
  have b := Nat.sub_add_cancel (show D.card ≤ B.card by omega)
  nlinarith only [congrArg (fun m => m*B.card) a,congrArg (fun m => s*m) b,
    Nat.mul_le_mul_right D.card le]

private theorem add_one (sub : D ⊆ B) (le : s ≤ B.card)
    (prob : (s:ℝ) ≤ p*B.card) (on : x ∈ B) (off : x ∉ D) :
    ((extensions B s (insert x D)).card:ℝ) ≤ (extensions B s D).card*p := by
  have pos : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨x,on⟩
  apply le_of_mul_le_mul_right _ pos
  apply le_trans (b:=((extensions B s D).card:ℝ)*s)
  · exact_mod_cast next_count sub le on off
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left prob (Nat.cast_nonneg _)

private theorem extend_disjoint (sub : D ⊆ B) (le : s ≤ B.card) (pp : 0 ≤ p)
    (prob : (s:ℝ) ≤ p*B.card) (inside : W ⊆ B) (dis : Disjoint D W) :
    ((extensions B s (D ∪ W)).card:ℝ) ≤ (extensions B s D).card*p^W.card := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert x W off ih =>
    obtain ⟨on,inc⟩ := insert_subset_iff.mp inside
    have fresh : x ∉ D := fun h => disjoint_left.mp dis h (mem_insert_self ..)
    have sep : Disjoint D W := dis.mono_right (subset_insert ..)
    rw [card_insert_of_notMem off,pow_succ,←mul_assoc,union_insert]
    exact (add_one (union_subset sub inc) le prob on
      (fun h => (mem_union.mp h).elim fresh off)).trans
        (mul_le_mul_of_nonneg_right (ih inc sep) pp)

theorem extension_bound (sub : D ⊆ B) (le : s ≤ B.card) (pp : 0 ≤ p)
    (prob : (s:ℝ) ≤ p*B.card) (inside : W ⊆ B) :
    ((extensions B s (D ∪ W)).card:ℝ) ≤ (extensions B s D).card*p^(W \ D).card := by
  have dis : Disjoint D (W \ D) := disjoint_left.mpr fun _ h w => (mem_sdiff.mp w).2 h
  simpa only [Finset.union_sdiff_self_eq_union] using
    extend_disjoint sub le pp prob (sdiff_subset.trans inside) dis

def hits (E : Finset ι) (f : ι → Finset α) (A : Finset α) := E.filter fun i => f i ⊆ A

def charge (E : Finset ι) (f : ι → Finset α) (p : ℝ) (D : Finset α) :=
  ∑ i ∈ E,p^(f i \ D).card

private theorem unfold_moment (B : Finset α) (s : ℕ) (D : Finset α) (E : Finset ι)
    (f : ι → Finset α) (n : ℕ) :
    (∑ A ∈ extensions B s D,((hits E f A).card:ℝ)^(n+1)) =
    ∑ i ∈ E,∑ A ∈ extensions B s (D ∪ f i),((hits E f A).card:ℝ)^n := by
  let g (A : Finset α) := ((hits E f A).card:ℝ)^n
  have eq (A : Finset α) :
      ((hits E f A).card:ℝ)^(n+1) = ∑ i ∈ E,if f i ⊆ A then g A else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,pow_succ']
    rfl
  simp_rw [eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←sum_filter]
  have same : (extensions B s D).filter (fun A => f i ⊆ A) = extensions B s (D ∪ f i) := by
    ext A
    simp only [mem_filter,mem_extensions,union_subset_iff]
    tauto
  rw [same]

theorem conditional_moment (le : s ≤ B.card) (pp : 0 ≤ p) (prob : (s:ℝ) ≤ p*B.card)
    (inside : ∀ i ∈ E,f i ⊆ B) (arity : ∀ i ∈ E,(f i).card ≤ d)
    (cost : ∀ W ⊆ B, W.card ≤ d*k → charge E f p W ≤ C)
    (sub : D ⊆ B) (room : D.card+d*n ≤ d*k) :
    (∑ A ∈ extensions B s D,((hits E f A).card:ℝ)^n) ≤ (extensions B s D).card*C^n := by
  have cp : 0 ≤ C := (sum_nonneg fun _ _ => pow_nonneg pp _).trans
    (cost ∅ (empty_subset _) (Nat.zero_le _))
  induction n generalizing D with
  | zero => simp
  | succ n ih =>
    rw [unfold_moment]
    have each (i) (hi : i ∈ E) :
        (∑ A ∈ extensions B s (D ∪ f i),((hits E f A).card:ℝ)^n) ≤
          (extensions B s D).card*p^(f i \ D).card*C^n := by
      have next : (D ∪ f i).card+d*n ≤ d*k := by
        have t := card_union_le D (f i)
        have u := arity i hi
        rw [Nat.mul_succ] at room
        omega
      exact (ih (union_subset sub (inside i hi)) next).trans
        (mul_le_mul_of_nonneg_right (extension_bound sub le pp prob (inside i hi)) (by positivity))
    apply (sum_le_sum each).trans
    rw [←sum_mul,←mul_sum,pow_succ',←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cost D sub (by omega)) (Nat.cast_nonneg _)) (by positivity)

theorem moment (le : s ≤ B.card) (pp : 0 ≤ p) (prob : (s:ℝ) ≤ p*B.card)
    (inside : ∀ i ∈ E,f i ⊆ B) (arity : ∀ i ∈ E,(f i).card ≤ d)
    (cost : ∀ W ⊆ B, W.card ≤ d*k → charge E f p W ≤ C) :
    (∑ A ∈ powersetCard s B,((hits E f A).card:ℝ)^k) ≤ (B.card.choose s:ℝ)*C^k := by
  have h := conditional_moment le pp prob inside arity cost (empty_subset B) (n:=k) (by simp)
  rwa [extensions_empty,card_powersetCard] at h

theorem tail (le : s ≤ B.card) (pp : 0 ≤ p) (prob : (s:ℝ) ≤ p*B.card)
    (inside : ∀ i ∈ E,f i ⊆ B) (arity : ∀ i ∈ E,(f i).card ≤ d)
    (cost : ∀ W ⊆ B, W.card ≤ d*k → charge E f p W ≤ C) (yp : 0 ≤ Y) :
    (((powersetCard s B).filter fun A => Y < (hits E f A).card).card:ℝ)*Y^k ≤
      (B.card.choose s:ℝ)*C^k := by
  let I := (powersetCard s B).filter fun A => Y < (hits E f A).card
  have h := sum_le_sum (s:=I) fun A ha => pow_le_pow_left₀ yp (mem_filter.mp ha).2.le k
  rw [sum_const,nsmul_eq_mul] at h
  apply h.trans
  apply le_trans _ (moment le pp prob inside arity cost)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)

namespace Shuffle

open scoped Classical
open Equiv
variable {α ι : Type*} [DecidableEq α] {B S T A : Finset α} {D : Finset (Finset α)}
variable {I : Finset ι} {s : ι → Finset α} {F : ι → Finset (Finset α)} {p : ι → ℝ}

def move (e : Perm B) (S : Finset α) := S.map (Perm.ofSubtype e).toEmbedding

theorem move_card (e : Perm B) (S : Finset α) : (move e S).card = S.card := card_map _

private theorem move_mul (f e : Perm B) (S : Finset α) : move (f*e) S = move f (move e S) := by
  unfold move
  rw [map_mul,map_map]
  rfl

private theorem move_one (S : Finset α) : move (1 : Perm B) S = S := by
  unfold move
  rw [map_one]
  exact map_refl

theorem move_sub (e : Perm B) (h : S ⊆ B) : move e S ⊆ B := by
  intro y hy
  obtain ⟨x,mem,rfl⟩ := mem_map.mp hy
  change Perm.ofSubtype e x ∈ B
  rw [Perm.ofSubtype_apply_of_mem e (h mem)]
  exact (e ⟨x,h mem⟩).property

private theorem move_subtype (e : Perm B) (h : S ⊆ B) :
    move e S = ((S.subtype (· ∈ B)).map e.toEmbedding).map
      (Function.Embedding.subtype (· ∈ B)) := by
  let inc := Function.Embedding.subtype (fun x => x ∈ B)
  have eq : (S.subtype (· ∈ B)).map inc = S := subtype_map_of_mem fun _ a => h a
  have emb : inc.trans (Perm.ofSubtype e).toEmbedding = e.toEmbedding.trans inc := by
    ext x
    exact Perm.ofSubtype_apply_coe e x
  unfold move
  conv_lhs => rw [←eq,map_map,emb]
  rw [map_map]

theorem transitive (hs : S ⊆ B) (ht : T ⊆ B) (eq : S.card = T.card) :
    ∃ e : Perm B,move e S = T := by
  have same : (S.subtype (· ∈ B)).card = (T.subtype (· ∈ B)).card := by
    rw [card_subtype,card_subtype,filter_true_of_mem (fun _ h => hs h),
      filter_true_of_mem (fun _ h => ht h),eq]
  obtain ⟨e,he⟩ := Perm.exists_map_finset_eq _ _ same
  refine ⟨e,?_⟩
  rw [move_subtype e hs,he,subtype_map_of_mem (fun _ h => ht h)]

private def landing (B S T : Finset α) := univ.filter fun e : Perm B => move e S = T
def avoidable (B S : Finset α) (D : Finset (Finset α)) :=
  univ.filter fun e : Perm B => move e S ∈ D

private theorem same_size (hs : S ⊆ B) (ht : T ⊆ B) (eq : S.card = T.card) (A : Finset α) :
    (landing B A S).card = (landing B A T).card := by
  obtain ⟨g,eg⟩ := transitive hs ht eq
  apply card_nbij' (fun e => g*e) (fun e => g⁻¹*e)
  · intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [move_mul,(mem_filter.mp he).2,eg]
  · intro e he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [move_mul,(mem_filter.mp he).2,←eg,←move_mul,inv_mul_cancel,move_one]
  · exact fun _ _ => inv_mul_cancel_left ..
  exact fun _ _ => mul_inv_cancel_left ..

private theorem fibre_formula (hs : S ⊆ B) (hD : D ⊆ powersetCard S.card B) :
    (avoidable B S D).card = D.card*(landing B S S).card := by
  unfold avoidable
  rw [←sum_card_fiberwise_eq_card_filter _ D (fun e => move e S)]
  calc
    _ = ∑ _ ∈ D,(landing B S S).card := by
      apply sum_congr rfl
      intro T ht
      obtain ⟨sub,eq⟩ := mem_powersetCard.mp (hD ht)
      exact same_size sub hs eq S
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem uniform (hs : S ⊆ B) (hD : D ⊆ powersetCard S.card B) :
    (avoidable B S D).card * B.card.choose S.card =
      D.card * Fintype.card (Perm B) := by
  have eq : avoidable B S (powersetCard S.card B) = univ :=
    filter_true_of_mem fun e _ => mem_powersetCard.mpr ⟨move_sub e hs,move_card ..⟩
  have all := fibre_formula hs (Subset.refl (powersetCard S.card B))
  rw [eq,card_univ,card_powersetCard] at all
  rw [fibre_formula hs hD,all]
  ring

private theorem one_set (hs : S ⊆ B) (hD : D ⊆ powersetCard S.card B) {q : ℝ}
    (ratio : (D.card:ℝ) ≤ q*(B.card.choose S.card:ℝ)) :
    ((avoidable B S D).card:ℝ) ≤ q*Fintype.card (Perm B) := by
  have pos : (0:ℝ) < B.card.choose S.card := by exact_mod_cast Nat.choose_pos (card_le_card hs)
  apply le_of_mul_le_mul_right _ pos
  rw [←Nat.cast_mul,uniform hs hD,Nat.cast_mul,mul_right_comm q]
  exact mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _)

theorem union_estimate (inside : ∀ i ∈ I,s i ⊆ B)
    (sub : ∀ i ∈ I,F i ⊆ powersetCard (s i).card B)
    (ratio : ∀ i ∈ I,((F i).card:ℝ) ≤ p i*(B.card.choose (s i).card:ℝ)) :
    ((I.biUnion fun i => avoidable B (s i) (F i)).card:ℝ) ≤
      (∑ i ∈ I,p i)*Fintype.card (Perm B) := by
  have h := sum_le_sum (s:=I) fun i hi => one_set (inside i hi) (sub i hi) (ratio i hi)
  rw [←Nat.cast_sum,←sum_mul] at h
  exact (Nat.cast_le.mpr card_biUnion_le).trans h

theorem simultaneously (inside : ∀ i ∈ I,s i ⊆ B)
    (sub : ∀ i ∈ I,F i ⊆ powersetCard (s i).card B)
    (ratio : ∀ i ∈ I,((F i).card:ℝ) ≤ p i*(B.card.choose (s i).card:ℝ))
    (small : ∑ i ∈ I,p i < 1) :
    ∃ e : Perm B,∀ i ∈ I,move e (s i) ∉ F i := by
  have z := (union_estimate inside sub ratio).trans_lt
    (mul_lt_of_lt_one_left (show (0:ℝ) < Fintype.card (Perm B) by positivity) small)
  rw [Nat.cast_lt,←card_univ] at z
  obtain ⟨e,_,out⟩ := exists_mem_notMem_of_card_lt_card z
  exact ⟨e,fun i hi mem => out (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,mem⟩⟩)⟩

end Shuffle

end GoldbachCircleToolkit.SubsetMoment
