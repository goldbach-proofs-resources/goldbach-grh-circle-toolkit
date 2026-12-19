import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring

/-!
# A crossing bound for graphs on ordered vertices

An edge extends from an earlier to a later vertex. Each vertex in its
interior is strictly on one side of the edge. The data consist only of
these comparisons. A crossing is witnessed by a reversal of the order of
two edges on their common interval.

The noncrossing bound uses binary comparisons and first disagreements.
Sampling the vertices then bounds the number of edges in terms of
crossing pairs, separately for three and four distinct endpoints.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset
open scoped Classical

namespace GoldbachCircleToolkit.OrderedGraphCrossing

variable {α β ι : Type*} [LinearOrder α] [LinearOrder ι]

private def First (K : Finset ι) (f : β → ι → Bool) (a b : β) (k : ι) : Prop :=
  k ∈ K ∧ f a k ≠ f b k ∧ ∀ j ∈ K,j < k → f a j=f b j

private theorem first_exists {K : Finset ι} {f : β → ι → Bool} {a b : β}
    (diff : ∃ k ∈ K,f a k ≠ f b k) : ∃ k,First K f a b k := by
  let T := K.filter (fun k => f a k ≠ f b k)
  have pos : T.Nonempty := by
    obtain ⟨k,hk,d⟩ := diff
    exact ⟨k,mem_filter.mpr ⟨hk,d⟩⟩
  obtain ⟨on,ne⟩ := mem_filter.mp (min'_mem T pos)
  exact ⟨_,on,ne,fun j hj lt => by
    by_contra miss
    exact lt.not_ge (min'_le T j (mem_filter.mpr ⟨hj,miss⟩))⟩

/-- A binary trie has one fewer branch than leaves. The first
disagreement positions may be reused only when the prefixes agree. -/
private theorem prefix_count {E : Finset β} {K : Finset ι}
    (g : β → α) (f : β → ι → Bool)
    (sep : ∀ a ∈ E,∀ b ∈ E,g a=g b → a ≠ b → ∃ k ∈ K,f a k ≠ f b k)
    (same : ∀ a ∈ E,∀ b ∈ E,∀ c ∈ E,∀ d ∈ E,∀ k,
      g a=g b → g c=g d → First K f a b k → First K f c d k →
      g a=g c ∧ ∀ j ∈ K,j < k → f a j=f c j) :
    E.card ≤ (E.image g).card+K.card := by
  have aux (T : Finset β) (sub : T ⊆ E) (U : Finset ι)
      (keep : ∀ a ∈ T,∀ b ∈ T,∀ k,g a=g b → First K f a b k → k ∈ U) :
      T.card ≤ (T.image g).card+U.card := by
    induction T using Finset.induction_on generalizing U with
    | empty => simp
    | @insert a T ha ih =>
      have ae := sub (mem_insert_self a T)
      have inc := (subset_insert a T).trans sub
      rw [card_insert_of_notMem ha,image_insert]
      by_cases old : g a ∈ T.image g
      · rw [insert_eq_of_mem old]
        let R := U.filter (fun k => ∃ b ∈ T,g a=g b ∧ First K f a b k)
        have pos : R.Nonempty := by
          obtain ⟨b,hb,e⟩ := mem_image.mp old
          obtain ⟨k,hk⟩ := first_exists (sep a ae b (inc hb) e.symm
            (fun eq => ha (eq.symm ▸ hb)))
          exact ⟨k,mem_filter.mpr ⟨keep a (mem_insert_self ..) b (mem_insert_of_mem hb) k
            e.symm hk,b,hb,e.symm,hk⟩⟩
        let k := R.max' pos
        obtain ⟨ku,b,hb,ab,first⟩ := mem_filter.mp (max'_mem R pos)
        have none (x) (hx : x ∈ T) (gx : g a=g x)
            (pre : ∀ j ∈ K,j < k → f a j=f x j) : f a k ≠ f x k := by
          intro eq
          obtain ⟨l,hl⟩ := first_exists (sep a ae x (inc hx) gx (fun e => ha (e.symm ▸ hx)))
          have lu := keep a (mem_insert_self ..) x (mem_insert_of_mem hx) l gx hl
          have le : l ≤ k := le_max' R l (mem_filter.mpr ⟨lu,x,hx,gx,hl⟩)
          exact hl.2.1 (le.eq_or_lt.elim (fun z => z.symm ▸ eq) (pre l hl.1))
        have bound := ih inc (U.erase k) (by
          intro c hc d hd j cd fj
          refine mem_erase.mpr ⟨?_,keep c (mem_insert_of_mem hc) d (mem_insert_of_mem hd) j cd fj⟩
          intro eq
          subst j
          obtain ⟨ac,pre⟩ := same a ae b (inc hb) c (inc hc) d (inc hd) k ab cd first fj
          have l := none c hc ac pre
          have r := none d hd (ac.trans cd)
            (fun i hi lt => (pre i hi lt).trans (fj.2.2 i hi lt))
          exact fj.2.1 (by
            cases h : f a k <;> simp [h] at l r <;> simp [l,r]))
        rw [card_erase_of_mem ku] at bound
        have kp := card_pos.mpr (show U.Nonempty from ⟨k,ku⟩)
        omega
      rw [card_insert_of_notMem old]
      have bound := ih inc U (fun c hc d hd j =>
        keep c (mem_insert_of_mem hc) d (mem_insert_of_mem hd) j)
      omega
  exact aux E Subset.rfl K (fun _ _ _ _ _ _ h => h.1)


variable {V : Finset α} {E : Finset β} {l r : β → α} {h : β → α → ℤ}
  {e f a b c d : β} {x y : α}

/-- The endpoints of each edge belong to V in increasing order.
Heights are zero at the endpoints and nonzero at intermediate vertices.
There is at most one edge with a given pair of endpoints. -/
structure Layout (V : Finset α) (E : Finset β) (l r : β → α) (h : β → α → ℤ) : Prop where
  left : ∀ e ∈ E,l e ∈ V
  right : ∀ e ∈ E,r e ∈ V
  forward : ∀ e ∈ E,l e < r e
  start : ∀ e ∈ E,h e (l e)=0
  finish : ∀ e ∈ E,h e (r e)=0
  clear : ∀ e ∈ E,∀ x ∈ V,l e < x → x < r e → h e x ≠ 0
  simple : ∀ e ∈ E,∀ f ∈ E,l e=l f → r e=r f → e=f

/-- An ordered crossing pair has two points in the common interval
where the first edge goes from below the second edge to above it. -/
def Cross (l r : β → α) (h : β → α → ℤ) (e f : β) : Prop :=
  ∃ x y : α,l e ≤ x ∧ l f ≤ x ∧ x < y ∧ y ≤ r e ∧ y ≤ r f ∧
    h e x < h f x ∧ h f y < h e y

private abbrev Key (α : Type*) := α ×ₗ Bool

private def keys (V : Finset α) : Finset (Key α) :=
  (V ×ˢ (univ : Finset Bool)).image toLex

private theorem key_mem (hx : x ∈ V) (i : Bool) : toLex (x,i) ∈ keys V :=
  mem_image_of_mem _ (mem_product.mpr ⟨hx,mem_univ _⟩)

private def bit (z : ℤ) (i : Bool) : Bool :=
  if i then decide (0 < z) else decide (0 ≤ z)

private theorem bit_lt {z w : ℤ} {i : Bool} (a : bit z i = false) (b : bit w i = true) :
    z < w := by
  cases i <;> simp [bit] at a b <;> omega

private theorem bit_zero {z : ℤ} (ne : z ≠ 0) : ∃ i,bit 0 i ≠ bit z i := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨false,by simp [bit,lt]⟩
  exact ⟨true,by simp [bit,gt]⟩

private def word (l : β → α) (h : β → α → ℤ) (e : β) (k : Key α) : Bool :=
  if (ofLex k).1 < l e then false else bit (h e (ofLex k).1) (ofLex k).2

private theorem word_at {k : Key α} (le : l e ≤ (ofLex k).1) :
    word l h e k=bit (h e (ofLex k).1) (ofLex k).2 := ite_eq_right le.not_gt

private theorem earlier (L : Layout V E l r h) (ha : a ∈ E) (hb : b ∈ E)
    (eq : l a=l b) (lt : r a < r b) :
    ∃ i,word l h a (toLex (r a,i)) ≠ word l h b (toLex (r a,i)) := by
  have la := L.forward _ ha
  have lb : l b < r a := eq ▸ la
  obtain ⟨i,diff⟩ := bit_zero (L.clear _ hb _ (L.right _ ha) lb lt)
  refine ⟨i,?_⟩
  rw [word_at (k:=toLex (r a,i)) la.le,word_at (k:=toLex (r a,i)) lb.le]
  simp only [ofLex_toLex,L.finish _ ha]
  exact diff

private theorem separated (L : Layout V E l r h) (a) (ha : a ∈ E) (b) (hb : b ∈ E)
    (eq : l a=l b) (ne : a ≠ b) :
    ∃ k ∈ keys V,word l h a k ≠ word l h b k := by
  rcases lt_or_gt_of_ne (fun z => ne (L.simple _ ha _ hb eq z)) with lt|gt
  · obtain ⟨i,diff⟩ := earlier L ha hb eq lt
    exact ⟨_,key_mem (L.right _ ha) i,diff⟩
  obtain ⟨i,diff⟩ := earlier L hb ha eq.symm gt
  exact ⟨_,key_mem (L.right _ hb) i,diff.symm⟩

private abbrev Split (V : Finset α) (l : β → α) (h : β → α → ℤ) :=
  First (keys V) (word l h)

variable {k j : Key α}

private theorem first_range (L : Layout V E l r h) (ha : a ∈ E) (hb : b ∈ E)
    (eq : l a=l b) (diff : Split V l h a b k) :
    l a < (ofLex k).1 ∧ (ofLex k).1 ≤ r a ∧ (ofLex k).1 ≤ r b := by
  have ne : a ≠ b := fun g => diff.2.1 (by rw [g])
  have lo : l a < (ofLex k).1 := by
    rcases lt_trichotomy (l a) (ofLex k).1 with z|z|z
    · exact z
    · exact False.elim (diff.2.1 (by
        rw [word_at z.le,word_at (eq.symm.trans z).le,←z,L.start _ ha,eq,L.start _ hb]))
    exact False.elim (diff.2.1 (by simp only [word,ite_eq_left z,ite_eq_left (z.trans_eq eq)]))
  refine ⟨lo,?_⟩
  rcases lt_or_gt_of_ne (fun z => ne (L.simple _ ha _ hb eq z)) with lt|gt
  · obtain ⟨i,d⟩ := earlier L ha hb eq lt
    have le : (ofLex k).1 ≤ r a :=
      le_of_not_gt fun t => d (diff.2.2 _ (key_mem (L.right _ ha) i)
        (Prod.Lex.lt_iff.mpr (Or.inl t)))
    exact ⟨le,le.trans lt.le⟩
  obtain ⟨i,d⟩ := earlier L hb ha eq.symm gt
  have le : (ofLex k).1 ≤ r b :=
    le_of_not_gt fun t => d (diff.2.2 _ (key_mem (L.right _ hb) i)
      (Prod.Lex.lt_iff.mpr (Or.inl t))).symm
  exact ⟨le.trans gt.le,le⟩


private theorem choose_side (L : Layout V E l r h) (ha : a ∈ E) (hb : b ∈ E)
    (eq : l a=l b) (diff : Split V l h a b k)
    (hj : j ∈ keys V) (lt : j < k) (lo : l a ≤ (ofLex j).1) (s : Bool) :
    ∃ e ∈ E,l e ≤ (ofLex j).1 ∧ (ofLex k).1 ≤ r e ∧
      word l h e k=s ∧ word l h e j=word l h a j := by
  have z := first_range L ha hb eq diff
  by_cases m : word l h a k=s
  · exact ⟨a,ha,lo,z.2.1,m,rfl⟩
  have n := diff.2.1
  have bval : word l h b k=s := by
    cases w : word l h a k <;> simp [w] at n m <;> simp [n,m]
  exact ⟨b,hb,eq.ge.trans lo,z.2.2,bval,(diff.2.2 j hj lt).symm⟩

private def Clean (E : Finset β) (l r : β → α) (h : β → α → ℤ) :=
  ∀ e ∈ E,∀ f ∈ E,¬ Cross l r h e f

private theorem no_reverse (L : Layout V E l r h) (clean : Clean E l r h)
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hd : d ∈ E)
    (ab : l a=l b) (cd : l c=l d) (D : Split V l h a b k) (F : Split V l h c d k)
    (hj : j ∈ keys V) (lt : j < k) (la : l a ≤ (ofLex j).1) (lc : l c ≤ (ofLex j).1)
    (u : word l h a j=false) (v : word l h c j=true) : False := by
  obtain ⟨e,he,le,re,p,t⟩ := choose_side L ha hb ab D hj lt la true
  obtain ⟨f,hf,lf,rf,q,w⟩ := choose_side L hc hd cd F hj lt lc false
  have before := t.trans u
  have after := w.trans v
  have xy : (ofLex j).1 ≤ (ofLex k).1 :=
    (Prod.Lex.lt_iff.mp lt).elim LT.lt.le (fun h => h.1.le)
  rw [word_at le] at before
  rw [word_at lf] at after
  rw [word_at (le.trans xy)] at p
  rw [word_at (lf.trans xy)] at q
  have low := bit_lt before after
  have high := bit_lt q p
  rcases xy.eq_or_lt with eq|lt'
  · rw [eq] at low
    exact (not_lt_of_ge high.le) low
  exact clean _ he _ hf ⟨_,_,le,lf,lt',re,rf,low,high⟩

private theorem common_bits (L : Layout V E l r h) (clean : Clean E l r h)
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hd : d ∈ E)
    (ab : l a=l b) (cd : l c=l d) (D : Split V l h a b k) (F : Split V l h c d k)
    (hj : j ∈ keys V) (lt : j < k) (la : l a ≤ (ofLex j).1) (lc : l c ≤ (ofLex j).1) :
    word l h a j=word l h c j := by
  cases u : word l h a j <;> cases v : word l h c j
  · rfl
  · exact False.elim (no_reverse L clean ha hb hc hd ab cd D F hj lt la lc u v)
  · exact False.elim (no_reverse L clean hc hd ha hb cd ab F D hj lt lc la v u)
  rfl


private theorem common_start (L : Layout V E l r h) (clean : Clean E l r h)
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hd : d ∈ E)
    (ab : l a=l b) (cd : l c=l d) (D : Split V l h a b k) (F : Split V l h c d k) :
    l c ≤ l a := by
  apply le_of_not_gt
  intro earlier'
  have x := (first_range L ha hb ab D).2.1
  have y := (first_range L hc hd cd F).1
  obtain ⟨i,ne⟩ := bit_zero (L.clear a ha _ (L.left _ hc) earlier' (y.trans_le x))
  have j := key_mem (L.left _ hc) i
  have eq := common_bits L clean ha hb hc hd ab cd D F j
    (Prod.Lex.lt_iff.mpr (Or.inl y)) earlier'.le le_rfl
  rw [word_at (k:=toLex (l c,i)) earlier'.le,word_at (l:=l) (e:=c) (k:=toLex (l c,i)) le_rfl] at eq
  simp only [ofLex_toLex,L.start _ hc] at eq
  exact ne eq.symm

/-- Without any witnessed reversal there are at most three times
as many edges as vertices. -/
theorem noncrossing_bound (L : Layout V E l r h)
    (clean : ∀ e ∈ E,∀ f ∈ E,¬ Cross l r h e f) : E.card ≤ 3*V.card := by
  have bound : E.card ≤ (E.image l).card+(keys V).card := by
    apply prefix_count l (word l h) (separated L)
    intro a ha b hb c hc d hd k ab cd D F
    have eq := le_antisymm (common_start L clean hc hd ha hb cd ab F D)
      (common_start L clean ha hb hc hd ab cd D F)
    refine ⟨eq,?_⟩
    intro j hj lt
    rcases lt_or_ge (ofLex j).1 (l a) with lo|lo
    · unfold word
      rw [eq] at lo ⊢
      simp only [ite_eq_left lo]
    exact common_bits L clean ha hb hc hd ab cd D F hj lt lo (eq.ge.trans lo)
  have left : E.image l ⊆ V := image_subset_iff.mpr L.left
  have size : (keys V).card ≤ V.card*2 := by
    apply card_image_le.trans_eq
    simp
  exact bound.trans ((Nat.add_le_add (card_le_card left) size).trans_eq (by ring))


private theorem Layout.restrict {U : Finset α} {T : Finset β}
    (L : Layout V E l r h) (uv : U ⊆ V) (te : T ⊆ E)
    (left : ∀ e ∈ T,l e ∈ U) (right : ∀ e ∈ T,r e ∈ U) :
    Layout U T l r h where
  left := left
  right := right
  forward := fun _ he => L.forward _ (te he)
  start := fun _ he => L.start _ (te he)
  finish := fun _ he => L.finish _ (te he)
  clear := fun _ he _ hx => L.clear _ (te he) _ (uv hx)
  simple := fun _ he _ hf => L.simple _ (te he) _ (te hf)

/-- The ordered pairs witnessing reversals, counted once for each
direction, regardless of how many witnesses there are. -/
noncomputable def crossings (E : Finset β) (l r : β → α) (h : β → α → ℤ) :=
  (E ×ˢ E).filter fun z => Cross l r h z.1 z.2

private theorem remove (L : Layout V E l r h) :
    E.card ≤ 3*V.card+(crossings E l r h).card := by
  let S := (crossings E l r h).image Prod.fst
  have sub : E \ S ⊆ E := sdiff_subset
  have ok := L.restrict (Subset.rfl : V ⊆ V) sub
    (fun _ h => L.left _ (sub h)) (fun _ h => L.right _ (sub h))
  have cap := noncrossing_bound ok (by
    intro e he f hf cross
    exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨(e,f),mem_filter.mpr
      ⟨mem_product.mpr ⟨sub he,sub hf⟩,cross⟩,rfl⟩))
  have cnt : S.card ≤ (crossings E l r h).card := card_image_le
  have inc : E ⊆ (E \ S) ∪ S := by
    intro e he
    by_cases h : e ∈ S
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,h⟩)
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add cap cnt))

/-- All endpoints used by an ordered pair of edges. -/
def ends (l r : β → α) (z : β × β) : Finset α :=
  {l z.1,r z.1,l z.2,r z.2}

/-- Crossing pairs sharing one endpoint. -/
noncomputable def adjacent (E : Finset β) (l r : β → α) (h : β → α → ℤ) :=
  (crossings E l r h).filter fun z => (ends l r z).card = 3


private theorem end_size (L : Layout V E l r h) {z : β × β} (hz : z ∈ crossings E l r h) :
    (ends l r z).card = 3 ∨ (ends l r z).card = 4 := by
  obtain ⟨on,x,y,lx,lf,xy,yr,yf,lo,_⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp on
  have ll := (lx.trans_lt xy).trans_le yr
  have lr := (lx.trans_lt xy).trans_le yf
  have rl := (lf.trans_lt xy).trans_le yr
  have rr := (lf.trans_lt xy).trans_le yf
  have de : Disjoint ({l z.1,l z.2} : Finset α) {r z.1,r z.2} := by
    simp only [disjoint_left,mem_insert,mem_singleton]
    rintro i (rfl|rfl) <;> simp [ll.ne,lr.ne,rl.ne,rr.ne]
  have eq : ends l r z = {l z.1,l z.2} ∪ ({r z.1,r z.2} : Finset α) := by
    ext
    simp only [ends,mem_union,mem_insert,mem_singleton]
    tauto
  rw [eq,card_union_of_disjoint de]
  by_cases same : l z.1=l z.2
  · have ne : r z.1 ≠ r z.2 := fun t => lo.ne (by rw [L.simple _ a _ b same t])
    rw [card_pair ne,same]
    simp
  rw [card_pair same]
  by_cases e : r z.1=r z.2
  · simp [e]
  rw [card_pair e]
  decide

private theorem count_avoiding (V T : Finset α) (t : ℕ) :
    (∑ S ∈ V.powerset,if Disjoint T S then t^S.card else 0) = (t+1)^(V \ T).card := by
  rw [← sum_filter]
  have eq : V.powerset.filter (Disjoint T) = (V \ T).powerset := by
    ext s
    rw [mem_filter,mem_powerset,mem_powerset,subset_sdiff,disjoint_comm]
  rw [eq]
  simpa only [one_pow,mul_one] using sum_pow_mul_eq_add_pow t 1 (V \ T)

private theorem weighted {γ : Type*} (T : Finset γ) (D : γ → Finset α) (t : ℕ)
    (inside : ∀ a ∈ T,D a ⊆ V) (size : ∀ a ∈ T,(D a).card ≤ 4) :
    (∑ S ∈ V.powerset,t^S.card*(T.filter fun a => Disjoint (D a) S).card)*(t+1)^4 =
      (t+1)^V.card * ∑ a ∈ T,(t+1)^(4-(D a).card) := by
  simp only [card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [count_avoiding,←pow_add,←pow_add,card_sdiff_of_subset (inside a ha)]
  exact congrArg ((t+1) ^ ·) (by have := size a ha;have := card_le_card (inside a ha);omega)


private theorem sample (L : Layout V E l r h) (S : Finset α) :
    (E.filter fun e => Disjoint ({l e,r e} : Finset α) S).card ≤
      3*(V.filter fun x => Disjoint ({x} : Finset α) S).card +
      ((crossings E l r h).filter fun z => Disjoint (ends l r z) S).card := by
  let T := E.filter fun e => Disjoint ({l e,r e} : Finset α) S
  let U := V.filter fun x => Disjoint ({x} : Finset α) S
  have sub : T ⊆ E := filter_subset ..
  have good : Layout U T l r h := by
    apply L.restrict (filter_subset ..) sub
    · intro e he
      exact mem_filter.mpr ⟨L.left _ (sub he),Disjoint.mono_left
        (singleton_subset_iff.mpr (mem_insert_self ..)) (mem_filter.mp he).2⟩
    intro e he
    exact mem_filter.mpr ⟨L.right _ (sub he),Disjoint.mono_left
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _))) (mem_filter.mp he).2⟩
  apply (remove good).trans
  apply Nat.add_le_add_left
  apply card_le_card
  intro z hz
  obtain ⟨on,cross⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp on
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub a,sub b⟩,cross⟩,?_⟩
  have both := disjoint_union_left.mpr ⟨(mem_filter.mp a).2,(mem_filter.mp b).2⟩
  exact both.mono_left (by
    intro x hx
    simp only [ends,mem_union,mem_insert,mem_singleton] at hx ⊢
    tauto)

private theorem crossing_weight (L : Layout V E l r h) (t : ℕ) :
    (∑ z ∈ crossings E l r h,(t+1)^(4-(ends l r z).card)) =
      (crossings E l r h).card+t*(adjacent E l r h).card := by
  rw [adjacent,card_filter,mul_sum]
  have eq : (crossings E l r h).card = ∑ _z ∈ crossings E l r h,(1:ℕ) := by simp
  rw [eq,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  rcases end_size L hz with e|e <;> simp [e,add_comm]

/-- For each positive integer k,
k² |E| ≤ 3 k³ |V| + X + (k − 1) A, where X counts ordered crossing
pairs and A counts those sharing a vertex. The proof sums over deleted
sets S with weight (k − 1)^|S|. -/
theorem crossing_bound (L : Layout V E l r h) (k : ℕ) (pos : 0 < k) :
    k^2*E.card ≤ 3*k^3*V.card+(crossings E l r h).card+(k-1)*(adjacent E l r h).card := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have ve := weighted (V:=V) E (fun e => {l e,r e}) t
    (fun e he => by
      intro x hx
      rcases mem_insert.mp hx with h|h
      · exact h.symm ▸ L.left _ he
      exact (mem_singleton.mp h).symm ▸ L.right _ he)
    (fun e he => by rw [card_pair (L.forward _ he).ne];decide)
  have vv := weighted (V:=V) V (fun x => {x}) t
    (fun x hx => singleton_subset_iff.mpr hx) (fun x _ => by simp)
  have vx := weighted (V:=V) (crossings E l r h) (ends l r) t
    (fun z hz => by
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
      intro x hx
      simp only [ends,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact L.left _ a
      · exact L.right _ a
      · exact L.left _ b
      exact L.right _ b)
    (fun z hz => by rcases end_size L hz with e|e <;> omega)
  rw [crossing_weight L] at vx
  have ecount : (∑ e ∈ E,(t+1)^(4-({l e,r e} : Finset α).card)) =
      E.card*(t+1)^2 := by
    apply Eq.trans (b:=∑ _e ∈ E,(t+1)^2)
    · exact sum_congr rfl (fun e he => by rw [card_pair (L.forward _ he).ne])
    simp
  rw [ecount] at ve
  conv at vv => rhs; simp
  have estimate := sum_le_sum (s:=V.powerset) (fun S _ => Nat.mul_le_mul_left
    (t^S.card) (sample L S))
  simp only [mul_add,mul_left_comm _ 3,sum_add_distrib,← mul_sum] at estimate
  have all := Nat.mul_le_mul_right ((t+1)^4) estimate
  rw [add_mul,mul_assoc 3,ve,vv,vx] at all
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (t+1)^V.card from pow_pos (Nat.succ_pos _) _)
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  exact le_trans (le_of_eq (by ring)) (all.trans_eq (by ring))

end GoldbachCircleToolkit.OrderedGraphCrossing
