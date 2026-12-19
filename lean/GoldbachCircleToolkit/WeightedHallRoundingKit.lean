import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Hall rounding with a separate tolerance at each vertex

Each item z may be sent to any one vertex i in f z. Its value v z
is independent of the destination. Given demands w i and tolerances δ i,
assume that v z ≤ δ i on every incidence. Suppose that in every
nonempty group J, the total demand is less than the weight of the
neighboring items plus the smallest tolerance in J.

Then there is a disjoint allocation of whole items with every shortfall
strictly smaller than the corresponding tolerance. See `rounding`.
No integrality, positivity or common tolerance is required in this
version. The usual weighted Hall condition is treated separately.

For sums of capped coverage functions, `Capped.Covered.allocate`
realizes every cap exactly while preserving all neighborhood bounds.
The resulting values of an item across rows can be rounded together
by `Capped.Covered.rounding`.
-/

noncomputable section

namespace GoldbachCircleToolkit.WeightedHallRounding

open Finset
open scoped Classical

variable {α β : Type*} {U V : Finset α} {I J : Finset β}
  {f : α → Finset β} {w : β → ℝ}
  {v : α → ℝ} {δ : β → ℝ} {z : α} {i : β} {g : β → Finset α}

def touching (V : Finset α) (f : α → Finset β) (J : Finset β) :=
  V.filter fun z => ∃ i ∈ J,i ∈ f z

def Fits (U : Finset α) (I : Finset β) (f : α → Finset β)
    (v : α → ℝ) (w : β → ℝ) (δ : β → ℝ) :=
  ∀ J ⊆ I,∀ j ∈ J, (∑ i ∈ J,w i) < (∑ z ∈ touching U f J,v z)+δ j

def Assigned (U : Finset α) (I : Finset β) (f : α → Finset β)
    (v : α → ℝ) (w : β → ℝ) (δ : β → ℝ) (g : β → Finset α) :=
  (∀ i ∈ I,g i ⊆ U ∧ (∀ z ∈ g i,i ∈ f z) ∧ w i < (∑ z ∈ g i,v z)+δ i) ∧
  ∀ i ∈ I,∀ j ∈ I,i ≠ j → Disjoint (g i) (g j)

theorem touching_sub (U : Finset α) (f : α → Finset β) (J : Finset β) :
    touching U f J ⊆ U :=
  filter_subset _ U

theorem touching_mono (h : J ⊆ I) : touching U f J ⊆ touching U f I := by
  intro a ha
  obtain ⟨ha,b,hb,e⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,b,h hb,e⟩

theorem nested (h : J ⊆ I) :
    touching (touching U f I) f J = touching U f J := by
  ext a
  constructor
  · exact fun ha => mem_filter.mpr ⟨(touching_sub U f I) (mem_filter.mp ha).1,
      (mem_filter.mp ha).2⟩
  · exact fun ha => mem_filter.mpr ⟨touching_mono h ha,(mem_filter.mp ha).2⟩

theorem separate (U : Finset α) (f : α → Finset β) (I J : Finset β) :
    touching U f (I ∪ J) = touching (U \ touching U f J) f I ∪ touching U f J := by
  ext z
  simp only [touching,mem_filter,mem_union,mem_sdiff]
  grind

theorem after_erase (U : Finset α) (f : α → Finset β) (I : Finset β) (z : α) :
    touching (U.erase z) f I = (touching U f I).erase z := by
  ext a
  simp only [touching,mem_filter,mem_erase,and_assoc]

theorem Fits.part (fit : Fits U I f v w δ) (sub : J ⊆ I) :
    Fits (touching U f J) J f v w δ := by
  intro L ls j hj
  rw [nested ls]
  exact fit _ (ls.trans sub) j hj

theorem Fits.remainder (fit : Fits U I f v w δ) (sub : J ⊆ I)
    (h : (∑ z ∈ touching U f J,v z) ≤ ∑ i ∈ J,w i) :
    Fits (U \ touching U f J) (I \ J) f v w δ := by
  intro L ls j hj
  have dl : Disjoint L J :=
    disjoint_left.mpr fun _ ha => (mem_sdiff.mp (ls ha)).2
  have d : Disjoint (touching (U \ touching U f J) f L) (touching U f J) :=
    disjoint_left.mpr fun _ ha => (mem_sdiff.mp (touching_sub _ _ _ ha)).2
  have s := fit (L ∪ J) (union_subset (ls.trans sdiff_subset) sub) j (mem_union_left _ hj)
  rw [sum_union dl,separate,sum_union d] at s
  linarith only [s,h]

theorem combine {g₁ g₂ : β → Finset α}
    (a : Assigned (touching U f J) J f v w δ g₁)
    (b : Assigned (U \ touching U f J) (I \ J) f v w δ g₂) :
    Assigned U I f v w δ (fun i => if i ∈ J then g₁ i else g₂ i) := by
  have cross : ∀ i ∈ J,∀ j ∈ I \ J,Disjoint (g₁ i) (g₂ j) := by
    intro i hi j hj
    exact disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp ((b.1 j hj).1 hb)).2 ((a.1 i hi).1 ha)
  constructor
  · intro i hi
    by_cases h : i ∈ J
    · simp only [ite_eq_left h]
      exact ⟨(a.1 i h).1.trans (touching_sub _ _ _),(a.1 i h).2⟩
    have g := b.1 i (mem_sdiff.mpr ⟨hi,h⟩)
    simp only [ite_eq_right h]
    exact ⟨g.1.trans sdiff_subset,g.2⟩
  intro i hi j hj ne
  dsimp only
  split_ifs with x y z
  · exact a.2 _ x _ y ne
  · exact cross _ x _ (mem_sdiff.mpr ⟨hj,y⟩)
  · exact (cross _ z _ (mem_sdiff.mpr ⟨hi,x⟩)).symm
  · exact b.2 _ (mem_sdiff.mpr ⟨hi,x⟩) _ (mem_sdiff.mpr ⟨hj,z⟩) ne

def debit (w : β → ℝ) (i : β) (r : ℝ) (j : β) := w j - if j=i then r else 0

theorem debit_sum (w : β → ℝ) (J : Finset β) (i : β) (r : ℝ) :
    ∑ j ∈ J,debit w i r j = (∑ j ∈ J,w j) - if i ∈ J then r else 0 := by
  simp [debit,sum_sub_distrib]

theorem Fits.debit_one (fit : Fits U I f v w δ) (hi : i ∈ I) (hz : z ∈ U) (hit : i ∈ f z)
    (small : ∀ j ∈ I,v z ≤ δ j)
    (strictGap : ∀ J ⊂ I,J.Nonempty → (∑ j ∈ J,w j) < ∑ a ∈ touching U f J,v a) :
    Fits (U.erase z) I f v (debit w i (v z)) δ := by
  intro J sub j hj
  rw [after_erase,debit_sum]
  by_cases on : i ∈ J
  · rw [ite_eq_left on]
    have mem : z ∈ touching U f J := mem_filter.mpr ⟨hz,i,on,hit⟩
    linarith only [fit J sub j hj,add_sum_erase (touching U f J) v mem]
  rw [ite_eq_right on,sub_zero]
  by_cases mem : z ∈ touching U f J
  · have gap := strictGap J ⟨sub,fun g => on (g hi)⟩ ⟨j,hj⟩
    linarith only [gap,small j (sub hj),add_sum_erase (touching U f J) v mem]
  rw [erase_eq_of_notMem mem]
  exact fit J sub j hj

theorem Assigned.insert_one
    (a : Assigned (U.erase z) I f v (debit w i (v z)) δ g)
    (hz : z ∈ U) (hit : i ∈ f z) :
    Assigned U I f v w δ (fun j => if j=i then insert z (g j) else g j) := by
  have fresh : ∀ j ∈ I,z ∉ g j :=
    fun j hj h => (mem_erase.mp ((a.1 j hj).1 h)).1 rfl
  constructor
  · intro j hj
    obtain ⟨sub,on,lt⟩ := a.1 j hj
    by_cases eq : j=i
    · subst j
      simp only [debit,ite_true] at lt
      simp only [ite_true,sum_insert (fresh i hj)]
      refine ⟨insert_subset hz (sub.trans (erase_subset _ _)),?_,by linarith only [lt]⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact hit
      exact on b hb
    simp only [debit,ite_eq_right eq,sub_zero] at lt
    simp only [ite_eq_right eq]
    exact ⟨sub.trans (erase_subset _ _),on,lt⟩
  intro j hj k hk ne
  have d := a.2 _ hj _ hk ne
  dsimp only
  split_ifs with x y y
  · exact False.elim (ne (x.trans y.symm))
  · exact disjoint_insert_left.mpr ⟨fresh k hk,d⟩
  · exact disjoint_insert_right.mpr ⟨fresh j hj,d⟩
  · exact d

theorem Fits.isolated (fit : Fits U I f v w δ) (hi : i ∈ I)
    (no : touching U f {i} = ∅) :
    Assigned (touching U f {i}) {i} f v w δ (fun _ => ∅) := by
  have lt := fit {i} (singleton_subset_iff.mpr hi) i (mem_singleton_self _)
  simp only [no,sum_empty,sum_singleton,zero_add] at lt
  simp [Assigned,lt]

def Bounded (U : Finset α) (I : Finset β) (f : α → Finset β) (v : α → ℝ) (δ : β → ℝ) :=
  ∀ i ∈ I,∀ z ∈ U,i ∈ f z → v z ≤ δ i

theorem Bounded.sub (h : Bounded U I f v δ) (hu : V ⊆ U) (hi : J ⊆ I) :
    Bounded V J f v δ := fun i a z b => h i (hi a) z (hu b)

theorem fewer (h : J ⊆ I) (ne : J.Nonempty) : (I \ J).card < I.card := by
  obtain ⟨j,hj⟩ := ne
  exact card_lt_card ⟨sdiff_subset,fun a => (mem_sdiff.mp (a (h hj))).2 hj⟩

theorem solve (n : ℕ) (size : I.card+U.card ≤ n)
    (fit : Fits U I f v w δ) (cap : Bounded U I f v δ) :
    ∃ g,Assigned U I f v w δ g := by
  induction n generalizing U I w with
  | zero =>
    have e : I = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun _ => ∅,by simp [e,Assigned]⟩
  | succ n ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · exact ⟨fun _ => ∅,by simp [Assigned]⟩
    by_cases bad : ∃ J ⊂ I,J.Nonempty ∧ (∑ z ∈ touching U f J,v z) ≤ ∑ j ∈ J,w j
    · obtain ⟨J,lt,on,high⟩ := bad
      have lt₁ := card_lt_card lt
      have le₁ := card_le_card (touching_sub U f J)
      obtain ⟨g₁,a⟩ := ih (w:=w) (I:=J) (U:=touching U f J) (by omega)
        (fit.part lt.1) (cap.sub (touching_sub _ _ _) lt.1)
      have lt₂ := fewer lt.1 on
      have le₂ := card_le_card (sdiff_subset (s:=U) (t:=touching U f J))
      obtain ⟨g₂,b⟩ := ih (w:=w) (I:=I \ J) (U:=U \ touching U f J) (by omega)
        (fit.remainder lt.1 high) (cap.sub sdiff_subset sdiff_subset)
      exact ⟨_,combine a b⟩
    obtain ⟨i,hi,least⟩ := I.exists_min_image δ ne
    rcases (touching U f {i}).eq_empty_or_nonempty with empty|⟨z,hit⟩
    · have sub := singleton_subset_iff.mpr hi
      have lt := fewer sub (singleton_nonempty i)
      have rest : Fits (U \ touching U f {i}) (I \ {i}) f v w δ := by
        rw [empty,sdiff_empty]
        exact fun J js => fit J (js.trans sdiff_subset)
      have le := card_le_card (sdiff_subset (s:=U) (t:=touching U f {i}))
      obtain ⟨g,b⟩ := ih (I:=I \ {i}) (U:=U \ touching U f {i}) (by omega) rest
        (cap.sub sdiff_subset sdiff_subset)
      exact ⟨_,combine (fit.isolated hi empty) b⟩
    obtain ⟨hz,j,hj,on⟩ := mem_filter.mp hit
    obtain rfl := mem_singleton.mp hj
    have red := fit.debit_one hi hz on (fun k hk => (cap _ hi _ hz on).trans (least k hk))
      (fun J js on => lt_of_not_ge fun h => bad ⟨J,js,on,h⟩)
    have lt := card_lt_card (erase_ssubset hz)
    obtain ⟨g,a⟩ := ih (I:=I) (U:=U.erase z) (by omega) red (cap.sub (erase_subset ..) Subset.rfl)
    exact ⟨_,a.insert_one hz on⟩

/-- Assign disjoint subsets of incident items with each shortfall strictly
below its local tolerance. A nonempty group may have a positive deficit
provided this is strictly below the tolerance of every member. -/
theorem rounding (fit : Fits U I f v w δ) (cap : Bounded U I f v δ) :
    ∃ g,Assigned U I f v w δ g :=
  solve _ le_rfl fit cap

/-- In particular, the usual weighted neighborhood inequalities suffice
whenever the tolerances are positive and dominate the incident weights. -/
theorem weighted_hall (fit : ∀ J ⊆ I,(∑ j ∈ J,w j) ≤ ∑ z ∈ touching U f J,v z)
    (pos : ∀ i ∈ I,0 < δ i) (cap : Bounded U I f v δ) :
    ∃ g,Assigned U I f v w δ g :=
  rounding (fun J sub j hj => (fit J sub).trans_lt
    (lt_add_of_pos_right _ (pos j (sub hj)))) cap

/-- Rounding integer demands with unit items loses no item. -/
theorem unit_hall {n : β → ℕ} (fit : ∀ J ⊆ I,(∑ j ∈ J,n j) ≤ (touching U f J).card) :
    ∃ g : β → Finset α,(∀ i ∈ I,g i ⊆ U ∧ (∀ z ∈ g i,i ∈ f z) ∧ n i ≤ (g i).card) ∧
    ∀ i ∈ I,∀ j ∈ I,i ≠ j → Disjoint (g i) (g j) := by
  have cover : ∀ J ⊆ I,(∑ j ∈ J,(n j:ℝ)) ≤ ∑ _z ∈ touching U f J,(1:ℝ) := by
    intro J sub
    rw [← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (fit _ sub)
  obtain ⟨g,on,d⟩ := weighted_hall (δ:=fun _ => 1) cover (fun _ _ => zero_lt_one)
    (fun _ _ _ _ _ => le_rfl)
  refine ⟨g,fun i hi => ⟨(on i hi).1,(on i hi).2.1,?_⟩,d⟩
  have h := (on i hi).2.2
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  change (n i:ℝ) < ((g i).card:ℝ)+1 at h
  exact Nat.le_of_lt_succ (by rw [Nat.succ_eq_add_one];exact_mod_cast h)

end GoldbachCircleToolkit.WeightedHallRounding

namespace GoldbachCircleToolkit.WeightedHallRounding.Capped

open Finset
open scoped Classical

variable {α β : Type*} {U A : Finset α} {I J : Finset β}
  {f : α → Finset β} {w : β → ℝ}


variable {γ : Type*} {S : Finset γ} {c b : α → ℝ} {D : Finset β → ℝ}
  {R : ℝ} {K : Finset β} {z : α} {a : γ} {cap : γ → ℝ} {v : γ → α → ℝ}

def Submod (I : Finset β) (D : Finset β → ℝ) :=
  ∀ J ⊆ I,∀ K ⊆ I,D (J ∪ K)+D (J ∩ K) ≤ D J+D K

def mass (U : Finset α) (f : α → Finset β) (c : α → ℝ) (J : Finset β) :=
  ∑ z ∈ touching U f J,c z

theorem Submod.add {G : Finset β → ℝ} (p : Submod I D) (q : Submod I G) :
    Submod I (fun J => D J+G J) := by
  intro J js K ks
  linarith only [p J js K ks,q J js K ks]

theorem Submod.sum {G : γ → Finset β → ℝ} (p : ∀ a ∈ S,Submod I (G a)) :
    Submod I (fun J => ∑ a ∈ S,G a J) := by
  intro J js K ks
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun a h => p a h J js K ks

theorem touches_union (U : Finset α) (f : α → Finset β) (J K : Finset β) :
    touching U f (J ∪ K) = touching U f J ∪ touching U f K := by
  ext z
  simp only [touching,mem_filter,mem_union]
  grind

theorem monotone (nn : ∀ z ∈ U,0 ≤ c z) (sub : J ⊆ K) :
    mass U f c J ≤ mass U f c K :=
  sum_le_sum_of_subset_of_nonneg (WeightedHallRounding.touching_mono sub)
    (fun z hz _ => nn z (WeightedHallRounding.touching_sub _ _ _ hz))

theorem coverage (nn : ∀ z ∈ U,0 ≤ c z) : Submod I (mass U f c) := by
  intro J _ K _
  have inc : touching U f (J ∩ K) ⊆ touching U f J ∩ touching U f K :=
    subset_inter (WeightedHallRounding.touching_mono inter_subset_left) (WeightedHallRounding.touching_mono inter_subset_right)
  unfold mass
  rw [touches_union]
  conv_rhs => rw [←sum_union_inter]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg inc
    (fun z hz _ => nn z (WeightedHallRounding.touching_sub _ _ _ (mem_inter.mp hz).1)))

theorem truncated (nn : ∀ z ∈ U,0 ≤ c z) : Submod I (fun J => min R (mass U f c J)) := by
  intro J js K ks
  dsimp only
  by_cases p : R ≤ mass U f c J
  · rw [min_eq_left p]
    exact add_le_add (min_le_left ..) (min_le_min_left _ (monotone nn inter_subset_right))
  by_cases q : R ≤ mass U f c K
  · rw [min_eq_left q,add_comm (min R (mass U f c J))]
    exact add_le_add (min_le_left ..) (min_le_min_left _ (monotone nn inter_subset_left))
  rw [min_eq_right (le_of_not_ge p),min_eq_right (le_of_not_ge q)]
  exact (add_le_add (min_le_right ..) (min_le_right ..)).trans (coverage nn J js K ks)

def Feasible (U : Finset α) (I : Finset β) (f : α → Finset β)
    (D : Finset β → ℝ) (c : α → ℝ) :=
  ∀ J ⊆ I,0 ≤ D J+mass U f c J

def Tight (U : Finset α) (I : Finset β) (f : α → Finset β)
    (D : Finset β → ℝ) (c : α → ℝ) (J : Finset β) :=
  J ⊆ I ∧ D J+mass U f c J=0

theorem mass_le (le : ∀ z ∈ U,b z ≤ c z) : mass U f b J ≤ mass U f c J :=
  sum_le_sum fun z hz => le z (WeightedHallRounding.touching_sub _ _ _ hz)

theorem Tight.keep (old : Tight U I f D c J) (feas : Feasible U I f D b)
    (le : ∀ z ∈ U,b z ≤ c z) : Tight U I f D b J :=
  ⟨old.1,le_antisymm ((add_le_add le_rfl (mass_le le)).trans_eq old.2) (feas J old.1)⟩

theorem Tight.union (a : Tight U I f D c J) (b : Tight U I f D c K)
    (sd : Submod I D) (nn : ∀ z ∈ U,0 ≤ c z) (feas : Feasible U I f D c) :
    Tight U I f D c (J ∪ K) := by
  have sub := union_subset a.1 b.1
  have h := (sd.add (coverage (I:=I) (f:=f) nn)) J a.1 K b.1
  dsimp only at h
  refine ⟨sub,le_antisymm ?_ (feas _ sub)⟩
  linarith only [a.2,b.2,h,feas (J ∩ K) (inter_subset_left.trans a.1)]

theorem less_one (U : Finset α) (f : α → Finset β) (c : α → ℝ)
    (J : Finset β) (z : α) (r : ℝ) :
    mass U f (WeightedHallRounding.debit c z r) J =
      mass U f c J - if z ∈ touching U f J then r else 0 :=
  WeightedHallRounding.debit_sum c _ z r

theorem lower (feas : Feasible U I f D c) (nn : ∀ a ∈ U,0 ≤ c a)
    {r : ℝ} (rp : 0 ≤ r) (rs : r ≤ c z)
    (bound : ∀ J ⊆ I,z ∈ touching U f J → r ≤ D J+mass U f c J) :
    (∀ a ∈ U,0 ≤ WeightedHallRounding.debit c z r a ∧ WeightedHallRounding.debit c z r a ≤ c a) ∧
      Feasible U I f D (WeightedHallRounding.debit c z r) := by
  constructor
  · intro a ha
    by_cases h : a=z
    · subst a
      simp only [WeightedHallRounding.debit,ite_true]
      exact ⟨sub_nonneg.mpr rs,sub_le_self _ rp⟩
    simp [WeightedHallRounding.debit,h,nn a ha]
  intro J js
  rw [less_one]
  split
  · linarith only [bound J js (by assumption)]
  rw [sub_zero]
  exact feas J js

theorem trim_one (feas : Feasible U I f D c) (nn : ∀ a ∈ U,0 ≤ c a) (hz : z ∈ U) :
    ∃ b : α → ℝ,(∀ a ∈ U,0 ≤ b a ∧ b a ≤ c a) ∧ Feasible U I f D b ∧
      (0 < b z → ∃ J,Tight U I f D b J ∧ z ∈ touching U f J) := by
  let K := I.powerset.filter fun J => z ∈ touching U f J
  let slack (J : Finset β) := D J + mass U f c J
  let H := insert (c z) (K.image slack)
  have ne : H.Nonempty := insert_nonempty ..
  let r := H.min' ne
  have mem : r ∈ H := H.min'_mem ne
  have rp : 0 ≤ r := by
    rcases mem_insert.mp mem with eq|on
    · exact eq.symm ▸ nn z hz
    obtain ⟨J,hj,eq⟩ := mem_image.mp on
    rw [← eq]
    exact feas J (mem_powerset.mp (mem_filter.mp hj).1)
  have rs : r ≤ c z := H.min'_le _ (mem_insert_self ..)
  have top : ∀ J ⊆ I,z ∈ touching U f J → r ≤ D J+mass U f c J := by
    intro J js hit
    exact H.min'_le _ (mem_insert_of_mem
      (mem_image.mpr ⟨J,mem_filter.mpr ⟨mem_powerset.mpr js,hit⟩,rfl⟩))
  obtain ⟨le,good⟩ := lower feas nn rp rs top
  refine ⟨_,le,good,?_⟩
  intro h
  simp only [WeightedHallRounding.debit,ite_true] at h
  obtain ⟨J,hj,eq⟩ := mem_image.mp ((mem_insert.mp mem).resolve_left (sub_pos.mp h).ne)
  obtain ⟨sub,hit⟩ := mem_filter.mp hj
  refine ⟨J,⟨mem_powerset.mp sub,?_⟩,hit⟩
  rw [less_one,ite_eq_left hit,←add_sub_assoc]
  exact sub_eq_zero.mpr eq

theorem trim_aux (sd : Submod I D) (zero : D ∅=0)
    (feas : Feasible U I f D c) (nn : ∀ z ∈ U,0 ≤ c z) (sub : A ⊆ U) :
    ∃ b : α → ℝ,(∀ z ∈ U,0 ≤ b z ∧ b z ≤ c z) ∧ Feasible U I f D b ∧
      ∃ J,Tight U I f D b J ∧ ∀ z ∈ A,0 < b z → z ∈ touching U f J := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨c,fun z hz => ⟨nn z hz,le_rfl⟩,feas,∅,⟨empty_subset _,by simp [mass,touching,zero]⟩,
      fun z hz => False.elim (notMem_empty z hz)⟩
  | @insert z A _ ih =>
    obtain ⟨hz,inc⟩ := insert_subset_iff.mp sub
    obtain ⟨b,bb,fb,J,tj,all⟩ := ih inc
    obtain ⟨d,dd,fd,new⟩ := trim_one fb (fun a ha => (bb a ha).1) hz
    have keep := tj.keep fd (fun a ha => (dd a ha).2)
    have prev : ∀ a ∈ A,0 < d a → a ∈ touching U f J :=
      fun a ha h => all a ha (h.trans_le (dd a (inc ha)).2)
    refine ⟨d,fun a ha => ⟨(dd a ha).1,(dd a ha).2.trans (bb a ha).2⟩,fd,?_⟩
    by_cases pos : 0 < d z
    · obtain ⟨K,tk,hit⟩ := new pos
      refine ⟨J ∪ K,keep.union tk sd (fun a ha => (dd a ha).1) fd,?_⟩
      intro a ha h
      rw [touches_union]
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_union_right _ hit
      exact mem_union_left _ (prev a ha h)
    refine ⟨J,keep,?_⟩
    intro a ha h
    rcases mem_insert.mp ha with rfl|ha
    · exact (pos h).elim
    exact prev a ha h

theorem trim (sd : Submod I D) (zero : D ∅=0) (nn : ∀ z ∈ U,0 ≤ c z)
    (feas : ∀ J ⊆ I,0 ≤ D J+min R (mass U f c J)) :
    ∃ b : α → ℝ,(∀ z ∈ U,0 ≤ b z ∧ b z ≤ c z) ∧ Feasible U I f D b ∧
      (∑ z ∈ U,b z) ≤ R := by
  have good : Feasible U I f D c :=
    fun J js => (feas J js).trans (add_le_add le_rfl (min_le_right ..))
  obtain ⟨b,le,ok,J,eq,on⟩ := trim_aux sd zero good nn Subset.rfl
  have tot : mass U f b J = ∑ z ∈ U,b z := by
    apply sum_subset (WeightedHallRounding.touching_sub _ _ _)
    intro z hz out
    exact le_antisymm (not_lt.mp fun h => out (on z hz h)) (le z hz).1
  refine ⟨b,le,ok,?_⟩
  have h := (feas J eq.1).trans (add_le_add le_rfl (min_le_left ..))
  linarith only [tot,eq.2,h]

theorem fill (le : ∀ z ∈ U,b z ≤ c z)
    (low : (∑ z ∈ U,b z) ≤ R) (high : R ≤ ∑ z ∈ U,c z) :
    ∃ d : α → ℝ,(∀ z ∈ U,b z ≤ d z ∧ d z ≤ c z) ∧ (∑ z ∈ U,d z) = R := by
  rcases low.eq_or_lt with eq|lt
  · exact ⟨b,fun z hz => ⟨le_rfl,le z hz⟩,eq⟩
  let x := R - ∑ z ∈ U,b z
  let y := (∑ z ∈ U,c z) - ∑ z ∈ U,b z
  have yp : 0 < y := sub_pos.mpr (lt.trans_le high)
  have xp : 0 < x := sub_pos.mpr lt
  have u : x/y ≤ 1 := (div_le_one yp).mpr (by unfold x y;linarith only [high])
  refine ⟨fun z => b z+(x/y)*(c z-b z),?_,?_⟩
  · intro z hz
    have nn := sub_nonneg.mpr (le z hz)
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg xp.le yp.le) nn)
    linarith only [mul_le_mul_of_nonneg_right u nn]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,show
    (∑ z ∈ U,c z) - ∑ z ∈ U,b z=y from rfl,div_mul_cancel₀ x yp.ne']
  unfold x
  ring

theorem full_trim (sd : Submod I D) (zero : D ∅=0) (nn : ∀ z ∈ U,0 ≤ c z)
    (high : R ≤ ∑ z ∈ U,c z) (feas : ∀ J ⊆ I,0 ≤ D J+min R (mass U f c J)) :
    ∃ d : α → ℝ,(∀ z ∈ U,0 ≤ d z ∧ d z ≤ c z) ∧ Feasible U I f D d ∧
      (∑ z ∈ U,d z) = R := by
  obtain ⟨b,le,ok,low⟩ := trim sd zero nn feas
  obtain ⟨d,bd,eq⟩ := fill (fun z hz => (le z hz).2) low high
  exact ⟨d,fun z hz => ⟨(le z hz).1.trans (bd z hz).1,(bd z hz).2⟩,
    fun J js => (ok J js).trans (add_le_add le_rfl (mass_le fun z hz => (bd z hz).1)),eq⟩

def Exact (U : Finset α) (S : Finset γ) (v : γ → α → ℝ)
    (cap : γ → ℝ) (x : γ → α → ℝ) :=
  ∀ a ∈ S,(∀ z ∈ U,0 ≤ x a z ∧ x a z ≤ v a z) ∧ (∑ z ∈ U,x a z) = cap a

theorem simultaneous (sd : Submod I D) (zero : D ∅=0)
    (nn : ∀ a ∈ S,∀ z ∈ U,0 ≤ v a z) (cp : ∀ a ∈ S,0 ≤ cap a)
    (high : ∀ a ∈ S,cap a ≤ ∑ z ∈ U,v a z)
    (feas : ∀ J ⊆ I,0 ≤ D J+∑ a ∈ S,min (cap a) (mass U f (v a) J)) :
    ∃ x,Exact U S v cap x ∧ ∀ J ⊆ I,0 ≤ D J+∑ a ∈ S,mass U f (x a) J := by
  induction S using Finset.induction_on generalizing D with
  | empty => exact ⟨v,by simp [Exact],fun J js => feas J js |>.trans_eq (by simp)⟩
  | @insert a S ha ih =>
    have mem := mem_insert_self a S
    let H (J : Finset β) := D J+∑ i ∈ S,min (cap i) (mass U f (v i) J)
    have hs : Submod I H := sd.add (Submod.sum (G:=fun i J => min (cap i) (mass U f (v i) J))
      fun i hi => truncated (nn i (mem_insert_of_mem hi)))
    have h0 : H ∅=0 := by
      unfold H
      rw [zero,zero_add]
      exact sum_eq_zero fun i hi => by
        simp [mass,touching,min_eq_right (cp i (mem_insert_of_mem hi))]
    have step : ∀ J ⊆ I,0 ≤ H J+min (cap a) (mass U f (v a) J) := by
      intro J js
      have h := feas J js
      rw [sum_insert ha] at h
      unfold H
      linarith only [h]
    obtain ⟨b,le,ok,eq⟩ := full_trim hs h0 (nn a mem) (high a mem) step
    let G (J : Finset β) := D J+mass U f b J
    have gs : Submod I G := sd.add (coverage fun z hz => (le z hz).1)
    have g0 : G ∅=0 := by simp [G,zero,mass,touching]
    have get : ∀ J ⊆ I,0 ≤ G J+∑ i ∈ S,min (cap i) (mass U f (v i) J) := by
      intro J js
      have h := ok J js
      unfold H at h
      unfold G
      linarith only [h]
    obtain ⟨y,ey,all⟩ := ih gs g0 (fun i hi => nn i (mem_insert_of_mem hi))
      (fun i hi => cp i (mem_insert_of_mem hi)) (fun i hi => high i (mem_insert_of_mem hi)) get
    let x (i : γ) := if i=a then b else y i
    have xa : x a=b := by simp [x]
    have xy : ∀ i ∈ S,x i=y i := fun i hi =>
      ite_eq_right (show i ≠ a from fun e => ha (e ▸ hi))
    refine ⟨x,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [xa]
        exact ⟨le,eq⟩
      rw [xy i hi]
      exact ey i hi
    intro J js
    rw [sum_insert ha,xa,sum_congr rfl
      (show ∀ i ∈ S,mass U f (x i) J=mass U f (y i) J from fun i hi => by rw [xy i hi]),←add_assoc]
    exact all J js

def Covered (U : Finset α) (I : Finset β) (f : α → Finset β) (w : β → ℝ)
    (S : Finset γ) (v : γ → α → ℝ) (cap : γ → ℝ) :=
  ∀ J ⊆ I,(∑ i ∈ J,w i) ≤ ∑ a ∈ S,min (cap a) (mass U f (v a) J)

def total (S : Finset γ) (x : γ → α → ℝ) (z : α) := ∑ a ∈ S,x a z

theorem total_mass (U : Finset α) (f : α → Finset β) (S : Finset γ)
    (v : γ → α → ℝ) (J : Finset β) :
    mass U f (total S v) J = ∑ a ∈ S,mass U f (v a) J :=
  sum_comm

theorem Covered.allocate (cover : Covered U I f w S v cap)
    (nn : ∀ a ∈ S,∀ z ∈ U,0 ≤ v a z) (cp : ∀ a ∈ S,0 ≤ cap a)
    (high : ∀ a ∈ S,cap a ≤ ∑ z ∈ U,v a z) :
    ∃ x,Exact U S v cap x ∧ ∀ J ⊆ I,(∑ i ∈ J,w i) ≤ mass U f (total S x) J := by
  let D := fun J : Finset β => -∑ i ∈ J,w i
  have sd : Submod I D := by
    intro J _ K _
    unfold D
    rw [← neg_add,← neg_add,sum_union_inter]
  have zero : D ∅=0 := by simp [D]
  have fit : ∀ J ⊆ I,0 ≤ D J + ∑ a ∈ S,min (cap a) (mass U f (v a) J) := by
    intro J js
    unfold D
    linarith only [cover J js]
  obtain ⟨x,ex,h⟩ := simultaneous sd zero nn cp high fit
  refine ⟨x,ex,?_⟩
  intro J js
  rw [total_mass]
  have le := h J js
  unfold D at le
  linarith only [le]

theorem Exact.bounds {x : γ → α → ℝ} (e : Exact U S v cap x) (hz : z ∈ U) :
    0 ≤ total S x z ∧ total S x z ≤ total S v z :=
  ⟨sum_nonneg fun a ha => ((e a ha).1 z hz).1,
   sum_le_sum fun a ha => ((e a ha).1 z hz).2⟩

theorem Exact.sum {x : γ → α → ℝ} (e : Exact U S v cap x) :
    (∑ z ∈ U,total S x z) = ∑ a ∈ S,cap a := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun a ha => (e a ha).2

theorem Covered.rounding (cover : Covered U I f w S v cap)
    (nn : ∀ a ∈ S,∀ z ∈ U,0 ≤ v a z) (cp : ∀ a ∈ S,0 ≤ cap a)
    (high : ∀ a ∈ S,cap a ≤ ∑ z ∈ U,v a z)
    {δ : β → ℝ} (pos : ∀ i ∈ I,0 < δ i)
    (upper : WeightedHallRounding.Bounded U I f (total S v) δ) :
    ∃ x,Exact U S v cap x ∧ ∃ g,WeightedHallRounding.Assigned U I f (total S x) w δ g := by
  obtain ⟨x,ex,h⟩ := cover.allocate nn cp high
  exact ⟨x,ex,WeightedHallRounding.weighted_hall h pos
    (fun i hi z hz on => (ex.bounds hz).2.trans (upper i hi z hz on))⟩

end GoldbachCircleToolkit.WeightedHallRounding.Capped
