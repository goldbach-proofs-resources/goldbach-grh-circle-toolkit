import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large subsets of common translates with small difference sets

For a finite set D in an abelian group consider W with W and W + t
both contained in D. Delete at most j elements of W, leaving C.
The quantity j |W|^(3/2) |C − C|^(1/2) has a common budget over
all translations t. The construction of C uses only D, W and j.
A second selection rule bounds how often each individual point is lost.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset
noncomputable section

namespace GoldbachCircleToolkit.CommonTranslate

open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {D W U S : Finset G} {x y : G} {f : G → Finset G}

def frequency (D : Finset G) (z : G) := ((D ×ˢ D).filter fun p => p.1 - p.2 = z).card

def frequent (D : Finset G) (q : ℝ) := (D - D).filter fun z => q ≤ frequency D z

theorem total_frequency (D U : Finset G) : ∑ z ∈ U,frequency D z ≤ D.card^2 := by
  unfold frequency
  rw [sum_card_fiberwise_eq_card_filter (D ×ˢ D) U (fun p : G × G => p.1 - p.2),sq]
  exact (card_filter_le ..).trans_eq (card_product ..)

theorem frequent_size (D : Finset G) (q : ℝ) :
    (frequent D q).card*q ≤ (D.card:ℝ)^2 := by
  have u := sum_le_sum (s:=frequent D q) (fun _ h => (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul,←Nat.cast_sum] at u
  exact u.trans (by exact_mod_cast total_frequency D (frequent D q))

def rare (U W : Finset G) := (W ×ˢ W).filter fun p => p.1-p.2 ∉ U

/-- The set of x with both x and x + t in D. -/
def offsets (D : Finset G) (t : G) := D.filter fun x => x+t ∈ D

theorem count_translates (D S : Finset G) (held : ∀ t ∈ S, f t ⊆ offsets D t)
    (p : G × G) :
    (S.filter fun t => p ∈ f t ×ˢ f t).card ≤ frequency D (p.1-p.2) := by
  apply card_le_card_of_injOn (fun t => (p.1+t,p.2+t))
  · intro t ht
    obtain ⟨mem,h⟩ := mem_filter.mp ht
    obtain ⟨l,r⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨(mem_filter.mp (held _ mem l)).2,(mem_filter.mp (held _ mem r)).2⟩,
      add_sub_add_right_eq_sub ..⟩
  intro s _ t _ eq
  exact add_left_cancel (Prod.mk.inj eq).1

/-- Each pair pays the reciprocal of the total number of pairs with its difference. -/
def fee (D W : Finset G) := ∑ p ∈ W ×ˢ W,(frequency D (p.1-p.2):ℝ)⁻¹

theorem fee_nn (D W : Finset G) : 0 ≤ fee D W := sum_nonneg fun _ _ => by positivity

theorem fee_pos (h : W ⊆ D) (ne : W.Nonempty) : 0 < fee D W := by
  obtain ⟨x,hx⟩ := ne
  have pos : 0 < frequency D (x-x) := card_pos.mpr
    ⟨(x,x),mem_filter.mpr ⟨mem_product.mpr ⟨h hx,h hx⟩,rfl⟩⟩
  exact sum_pos' (fun _ _ => by positivity)
    ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,show 0 < (frequency D (x-x):ℝ)⁻¹ by positivity⟩

theorem fee_total (held : ∀ t ∈ S, f t ⊆ offsets D t) :
    ∑ t ∈ S,fee D (f t) ≤ (D.card:ℝ)^2 := by
  let w (p : G × G) := (frequency D (p.1-p.2):ℝ)⁻¹
  have same (t) (ht : t ∈ S) : fee D (f t) =
      ∑ p ∈ D ×ˢ D,if p ∈ f t ×ˢ f t then w p else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr]
    · rfl
    have sub := (held t ht).trans (filter_subset ..)
    exact product_subset_product sub sub
  rw [sum_congr rfl same,sum_comm]
  have per (p : G × G) (hp : p ∈ D ×ˢ D) :
      (∑ t ∈ S,if p ∈ f t ×ˢ f t then w p else 0) ≤ 1 := by
    have pos : 0 < (frequency D (p.1-p.2):ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩)
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_translates D S held p))
      (inv_nonneg.mpr pos.le)).trans_eq (mul_inv_cancel₀ pos.ne')
  apply (sum_le_sum per).trans_eq
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,mul_one,sq]

theorem rare_bound (sub : W ⊆ D) {q : ℝ} (qp : 0 ≤ q) :
    ((rare (frequent D q) W).card:ℝ) ≤ q*fee D W := by
  have each (p : G × G) (hp : p ∈ rare (frequent D q) W) :
      (1:ℝ) ≤ q*(frequency D (p.1-p.2):ℝ)⁻¹ := by
    obtain ⟨on,off⟩ := mem_filter.mp hp
    have l := sub (mem_product.mp on).1
    have r := sub (mem_product.mp on).2
    have small : (frequency D (p.1-p.2):ℝ) ≤ q := le_of_not_gt fun h =>
      off (mem_filter.mpr ⟨mem_sub.mpr ⟨_,l,_,r,rfl⟩,h.le⟩)
    have pos : 0 < (frequency D (p.1-p.2):ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨l,r⟩,rfl⟩⟩)
    exact (mul_inv_cancel₀ pos.ne').symm.le.trans (mul_le_mul_of_nonneg_right small (by positivity))
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)) qp)

def missed (U W : Finset G) (x : G) := W.filter fun z => x-z ∉ U

def keep (U W : Finset G) := W.filter fun x => 4*(missed U W x).card ≤ W.card

theorem missed_total (U W : Finset G) :
    ∑ x ∈ W,(missed U W x).card = (rare U W).card := by
  unfold missed rare
  simp_rw [card_filter]
  rw [sum_product]

theorem discarded (U W : Finset G) :
    (W \ keep U W).card*W.card ≤ 4*(rare U W).card := by
  have per (x) (hx : x ∈ W \ keep U W) : W.card ≤ 4*(missed U W x).card := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact le_of_not_gt (fun h => n (mem_filter.mpr ⟨m,h.le⟩))
  have h := sum_le_sum per
  rw [sum_const,smul_eq_mul,←mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left 4
    ((sum_le_sum_of_subset sdiff_subset).trans_eq (missed_total U W)))

theorem keep_half (enough : 8*(rare U W).card ≤ W.card^2) :
    W.card ≤ 2*(keep U W).card := by
  have top := discarded U W
  have num := card_sdiff_add_card_eq_card (show keep U W ⊆ W from filter_subset ..)
  by_cases pos : 0 < W.card
  · apply le_of_mul_le_mul_right _ pos
    nlinarith only [congrArg (fun z => z*W.card) num,top,enough]
  omega

theorem common (hx : x ∈ keep U W) (hy : y ∈ keep U W) :
    W.card ≤ 2*frequency U (x-y) := by
  let R := missed U W x ∪ missed U W y
  have upper : 2*R.card ≤ W.card := by
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have h : R.card ≤ (missed U W x).card+(missed U W y).card := card_union_le ..
    omega
  have mul : (W \ R).card ≤ frequency U (x-y) := by
    apply card_le_card_of_injOn (fun z => (x-z,y-z))
    · intro z hz
      obtain ⟨mem,off⟩ := mem_sdiff.mp hz
      have l : x-z ∈ U := of_not_not fun h => off (mem_union_left _ (mem_filter.mpr ⟨mem,h⟩))
      have r : y-z ∈ U := of_not_not fun h => off (mem_union_right _ (mem_filter.mpr ⟨mem,h⟩))
      exact mem_filter.mpr ⟨mem_product.mpr ⟨l,r⟩,sub_sub_sub_cancel_right ..⟩
    intro s _ t _ eq
    exact sub_right_inj.mp (Prod.mk.inj eq).1
  have cover : W ⊆ (W \ R) ∪ R := by
    intro z hz
    by_cases h : z ∈ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have h := (card_le_card cover).trans (card_union_le ..)
  omega

theorem small_difference (U W : Finset G) :
    (keep U W - keep U W).card*W.card ≤ 2*U.card^2 := by
  have per (z) (hz : z ∈ keep U W - keep U W) : W.card ≤ 2*frequency U z := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    exact common hx hy
  have h := sum_le_sum per
  rw [sum_const,smul_eq_mul,←mul_sum] at h
  exact h.trans (Nat.mul_le_mul_left _ (total_frequency ..))

theorem fee_mono (D : Finset G) (h : W ⊆ U) : fee D W ≤ fee D U :=
  sum_le_sum_of_subset_of_nonneg (product_subset_product h h) fun _ _ _ => by positivity

theorem removal (D S : Finset G) (k : ℕ) :
    ∃ V ⊆ S,V.card ≤ k ∧ ∀ t ∈ S \ V,∀ W ⊆ offsets D t,
      ((k:ℝ)+1)*fee D W ≤ (D.card:ℝ)^2 := by
  let w (t : G) := fee D (offsets D t)
  let V := S.filter fun t => (D.card:ℝ)^2 < ((k:ℝ)+1)*w t
  have sub : V ⊆ S := filter_subset ..
  refine ⟨V,sub,?_,?_⟩
  · by_contra! h
    have non : V.Nonempty := card_pos.mp (by omega)
    have big := sum_lt_sum_of_nonempty non
      (fun _ hv => (mem_filter.mp hv).2)
    have total : ∑ t ∈ V,w t ≤ (D.card:ℝ)^2 :=
      fee_total (f:=offsets D) (fun _ _ => Subset.refl _)
    rw [sum_const,nsmul_eq_mul,←mul_sum] at big
    have le : (k:ℝ)+1 ≤ V.card := by exact_mod_cast h
    exact big.not_ge (mul_le_mul (le_refl _) total (by exact sum_nonneg fun _ _ => fee_nn ..)
      (by positivity) |>.trans (mul_le_mul_of_nonneg_right le (sq_nonneg _)))
  intro t ht W inc
  have small : ((k:ℝ)+1)*w t ≤ (D.card:ℝ)^2 :=
    le_of_not_gt fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,h⟩)
  exact (mul_le_mul_of_nonneg_left (fee_mono D inc) (by positivity)).trans small

/-- Keep the points with at least three quarters of their differences popular in D. -/
def adaptive (D W : Finset G) (j : ℕ) :=
  keep (frequent D ((j:ℝ)*W.card/(4*fee D W))) W

theorem adaptive_subset (D W : Finset G) (j : ℕ) : adaptive D W j ⊆ W := filter_subset ..

theorem adaptive_loss (sub : W ⊆ D) (j : ℕ) : (W \ adaptive D W j).card ≤ j := by
  rcases W.eq_empty_or_nonempty with e|ne
  · simp [e]
  have wp : (0:ℝ) < W.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have hp := fee_pos sub ne
  let q := (j:ℝ)*W.card/(4*fee D W)
  have low : ((W \ adaptive D W j).card:ℝ)*W.card ≤ 4*(rare (frequent D q) W).card := by
    exact_mod_cast discarded (frequent D q) W
  rw [←Nat.cast_le (α:=ℝ)]
  apply le_of_mul_le_mul_right _ wp
  apply low.trans
  apply (mul_le_mul_of_nonneg_left (rare_bound sub (by unfold q;positivity : 0 ≤ q))
    (show (0:ℝ) ≤ 4 by norm_num)).trans_eq
  unfold q
  field_simp

theorem adaptive_bound (sub : W ⊆ D) (j : ℕ) :
    let C := adaptive D W j
    ((C-C).card:ℝ)*(W.card:ℝ)^3*(j:ℝ)^2 ≤ 32*(D.card:ℝ)^4*(fee D W)^2 := by
  intro C
  rcases W.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,Nat.cast_zero]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
    positivity
  have hp := fee_pos sub ne
  let q := (j:ℝ)*W.card/(4*fee D W)
  let U := frequent D q
  have hu : (U.card:ℝ)*((j:ℝ)*W.card) ≤ (D.card:ℝ)^2*(4*fee D W) := by
    have h := frequent_size D q
    change (U.card:ℝ)*q ≤ _ at h
    unfold q at h
    rwa [←mul_div_assoc,div_le_iff₀ (by positivity)] at h
  have small : ((C-C).card:ℝ)*W.card ≤ 2*(U.card:ℝ)^2 := by
    exact_mod_cast small_difference U W
  calc
    _ = ((C-C).card:ℝ)*W.card*((j:ℝ)*W.card)^2 := by ring
    _ ≤ 2*(U.card:ℝ)^2*((j:ℝ)*W.card)^2 :=
      mul_le_mul_of_nonneg_right small (sq_nonneg _)
    _ = 2*((U.card:ℝ)*((j:ℝ)*W.card))^2 := by ring
    _ ≤ 2*((D.card:ℝ)^2*(4*fee D W))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by norm_num)
    _ = _ := by ring

def weight (C W : Finset G) (j : ℕ) :=
  Real.sqrt (((C-C).card:ℝ)*(W.card:ℝ)^3)*(j:ℝ)

theorem adaptive_weight (sub : W ⊆ D) (j : ℕ) :
    weight (adaptive D W j) W j ≤ Real.sqrt 32*(D.card:ℝ)^2*fee D W := by
  have hn := fee_nn D W
  apply le_of_sq_le_sq _ (by positivity)
  unfold weight
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num),
    ←pow_mul]
  exact adaptive_bound sub j

/-- A single bound for all translates, with a separate deletion budget for each. -/
theorem joint_weight (held : ∀ t ∈ S,f t ⊆ offsets D t) (j : G → ℕ) :
    (∑ t ∈ S,weight (adaptive D (f t) (j t)) (f t) (j t)) ≤
      Real.sqrt 32*(D.card:ℝ)^4 := by
  apply (sum_le_sum (fun t ht => adaptive_weight
    ((held t ht).trans (filter_subset ..)) (j t))).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (fee_total held)
    (by positivity : 0 ≤ Real.sqrt 32*(D.card:ℝ)^2)).trans_eq
  ring

/-- Remove at most k translates before the subsets and deletion budgets are known. -/
theorem simultaneous (D S : Finset G) (k : ℕ) :
    ∃ V ⊆ S,V.card ≤ k ∧ ∀ t ∈ S \ V,∀ W ⊆ offsets D t,∀ j : ℕ,
      let C := adaptive D W j
      C ⊆ W ∧ (W \ C).card ≤ j ∧
        ((C-C).card:ℝ)*(W.card:ℝ)^3*(j:ℝ)^2*((k:ℝ)+1)^2 ≤ 32*(D.card:ℝ)^8 := by
  obtain ⟨V,sub,sz,cap⟩ := removal D S k
  refine ⟨V,sub,sz,?_⟩
  intro t ht W inc j C
  have h := inc.trans (filter_subset ..)
  refine ⟨adaptive_subset ..,adaptive_loss h j,?_⟩
  apply (mul_le_mul_of_nonneg_right (adaptive_bound h j) (sq_nonneg _)).trans
  rw [mul_assoc (32*(D.card:ℝ)^4),←mul_pow,mul_comm (fee D W)]
  have nn := fee_nn D W
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (cap t ht W inc) 2)
    (by positivity : 0 ≤ 32*(D.card:ℝ)^4)).trans_eq
  ring

namespace Repeated

variable {j : ℕ} {n q : ℝ}
/-- A point is charged only on translates containing that point. -/
theorem missed_sum (x : G) (held : ∀ t ∈ S, f t ⊆ offsets D t)
    (hit : ∀ t ∈ S, x ∈ f t) (qp : 0 ≤ q) :
    ∑ t ∈ S, ((missed (frequent D q) (f t) x).card : ℝ) ≤ D.card*q := by
  let U := frequent D q
  have same (t) (ht : t ∈ S) :
      ((missed U (f t) x).card : ℝ) =
        ∑ y ∈ D, if y ∈ missed U (f t) x then (1:ℝ) else 0 := by
    rw [←sum_filter, filter_mem_eq_inter, inter_eq_right.mpr]
    · rw [sum_const, nsmul_eq_mul, mul_one]
    exact (filter_subset ..).trans ((held _ ht).trans (filter_subset ..))
  have per (y) (hy : y ∈ D) :
      ∑ t ∈ S, (if y ∈ missed U (f t) x then (1:ℝ) else 0) ≤ q := by
    by_cases h : x-y ∈ U
    · have none (t) : y ∉ missed U (f t) x := fun m => (mem_filter.mp m).2 h
      simpa [none] using qp
    rw [←sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have sub : (S.filter fun t => y ∈ missed U (f t) x) ⊆
        (S.filter fun t => (x,y) ∈ f t ×ˢ f t) := by
      intro t ht
      obtain ⟨on,m⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨on,mem_product.mpr ⟨hit _ on,(mem_filter.mp m).1⟩⟩
    rcases S.eq_empty_or_nonempty with e|⟨t,ht⟩
    · simp [e,qp]
    have hx := (mem_filter.mp (held _ ht (hit _ ht))).1
    have low : (frequency D (x-y):ℝ) ≤ q := le_of_not_gt fun l =>
      h (mem_filter.mpr ⟨mem_sub.mpr ⟨_,hx,_,hy,rfl⟩,l.le⟩)
    exact (Nat.cast_le.mpr ((card_le_card sub).trans (count_translates D S held (x,y)))).trans low
  rw [sum_congr rfl same, sum_comm]
  exact (sum_le_sum per).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem rare_sum (held : ∀ t ∈ S, f t ⊆ offsets D t) (qp : 0 ≤ q) :
    ∑ t ∈ S, ((rare (frequent D q) (f t)).card:ℝ) ≤ q*(D.card:ℝ)^2 := by
  apply (sum_le_sum fun t ht => rare_bound ((held t ht).trans (filter_subset ..)) qp).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (fee_total held) qp

def selected (U W : Finset G) : Finset G :=
  if W.card ≤ 2*(keep U W).card then keep U W else ∅

theorem selected_sub (U W : Finset G) : selected U W ⊆ W := by
  unfold selected
  split
  · exact filter_subset ..
  exact empty_subset _

theorem lost (size : j ≤ W.card) (cap : (W.card:ℝ) ≤ n)
    (on : x ∈ W) (off : x ∉ selected U W) :
    (j:ℝ)^2 ≤ 4*n*(missed U W x).card + 8*(rare U W).card := by
  have h : (j:ℝ) ≤ W.card := Nat.cast_le.mpr size
  have np := (Nat.cast_nonneg _).trans cap
  have jp := h.trans cap
  by_cases room : W.card ≤ 2*(keep U W).card
  · rw [selected,ite_eq_left room] at off
    have many : W.card ≤ 4*(missed U W x).card :=
      le_of_not_gt fun v => off (mem_filter.mpr ⟨on,v.le⟩)
    have m : (j:ℝ) ≤ 4*(missed U W x).card := by exact_mod_cast size.trans many
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact (le_of_eq (sq _)).trans
      ((mul_le_mul jp m (Nat.cast_nonneg _) np).trans_eq (by ring))
  apply le_add_of_nonneg_of_le (by positivity)
  have many : W.card^2 ≤ 8*(rare U W).card :=
    le_of_not_gt fun v => room (keep_half v.le)
  exact_mod_cast (Nat.pow_le_pow_left size 2).trans many

def cutoff (j : ℕ) (n : ℝ) := (j:ℝ)^3/(32*n^2)

def core (D W : Finset G) (j : ℕ) (n : ℝ) :=
  selected (frequent D (cutoff j n)) W

theorem failures (x : G) (held : ∀ t ∈ S, f t ⊆ offsets D t)
    (large : ∀ t ∈ S, j ≤ (f t).card)
    (hit : ∀ t ∈ S, x ∈ f t) (off : ∀ t ∈ S, x ∉ core D (f t) j n)
    (cap : (D.card:ℝ) ≤ n) (np : 0 < n) (jp : 0 < j) :
    2*S.card ≤ j := by
  let q := cutoff j n
  let U := frequent D q
  have qp : 0 ≤ q := by unfold q cutoff; positivity
  have per (t) (ht : t ∈ S) := lost (U:=U) (large t ht)
    ((Nat.cast_le.mpr (card_le_card ((held t ht).trans (filter_subset ..)))).trans cap)
      (hit t ht) (off t ht)
  have miss := (missed_sum x held hit qp).trans (mul_le_mul_of_nonneg_right cap qp)
  have rare := (rare_sum held qp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2) qp)
  have h := sum_le_sum per
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum] at h
  have cost : (S.card:ℝ)*(j:ℝ)^2 ≤ 4*n*(n*q)+8*(q*n^2) :=
    h.trans (add_le_add (mul_le_mul_of_nonneg_left miss (by positivity))
      (mul_le_mul_of_nonneg_left rare (by positivity)))
  have eq : 32*n^2*q=(j:ℝ)^3 := mul_div_cancel₀ _ (by positivity)
  have bound : 2*(S.card:ℝ) ≤ j := by
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)^2 by positivity)
    linarith only [cost,eq,show 0 ≤ (j:ℝ)^3 by positivity]
  exact_mod_cast bound

theorem retained (x : G) (held : ∀ t ∈ S, f t ⊆ offsets D t)
    (large : ∀ t ∈ S, j ≤ (f t).card)
    (cap : (D.card:ℝ) ≤ n) (np : 0 < n) (jp : 0 < j) :
    2*(S.filter fun t => x ∈ f t).card ≤
      j + 2*(S.filter fun t => x ∈ core D (f t) j n).card := by
  let A := S.filter fun t => x ∈ f t
  let B := S.filter fun t => x ∈ core D (f t) j n
  have inc : A \ B ⊆ S := sdiff_subset.trans (filter_subset ..)
  have hit (t) (ht : t ∈ A \ B) := (mem_filter.mp (mem_sdiff.mp ht).1).2
  have off (t) (ht : t ∈ A \ B) : x ∉ core D (f t) j n :=
    fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨inc ht,h⟩)
  have bill := failures x (fun t ht => held t (inc ht))
    (fun t ht => large t (inc ht)) hit off cap np jp
  have h := card_inter_add_card_sdiff A B
  have sub : (A ∩ B).card ≤ B.card := card_le_card inter_subset_right
  change 2*A.card ≤ j + 2*B.card
  omega

theorem many_cores (x : G) (held : ∀ t ∈ S, f t ⊆ offsets D t)
    (large : ∀ t ∈ S, j ≤ (f t).card)
    (cap : (D.card:ℝ) ≤ n) (np : 0 < n) (jp : 0 < j)
    (supply : j ≤ (S.filter fun t => x ∈ f t).card) :
    j ≤ 2*(S.filter fun t => x ∈ core D (f t) j n).card := by
  have v := retained x held large cap np jp
  omega

theorem doubling (cap : (D.card:ℝ) ≤ n) (np : 0 < n) (jp : 0 < j)
    (large : j ≤ W.card) :
    let C := core D W j n
    ((C-C).card:ℝ) ≤ 4096*(n/(j:ℝ))^8*C.card := by
  let q := cutoff j n
  let U := frequent D q
  let V := keep U W
  have qp : 0 < q := by unfold q cutoff;positivity
  change (((selected U W - selected U W).card:ℝ) ≤ 4096*(n/(j:ℝ))^8*(selected U W).card)
  unfold selected
  split
  next half =>
    have bound : (U.card:ℝ)*q ≤ n^2 :=
      (frequent_size D q).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2)
    have low : ((V-V).card:ℝ)*j ≤ 2*(U.card:ℝ)^2 := by
      exact_mod_cast (Nat.mul_le_mul_left (V-V).card large).trans (small_difference U W)
    have size : (j:ℝ) ≤ 2*V.card := by exact_mod_cast large.trans half
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ U.card*q) bound 2
    have eq : 4096*(n/(j:ℝ))^8*((j:ℝ)^2*q^2) = 4*(n^2)^2 := by
      unfold q cutoff
      field_simp
      ring
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)*q^2 by positivity)
    calc
      _ = ((V-V).card:ℝ)*j*q^2 := by ring
      _ ≤ 2*(U.card:ℝ)^2*q^2 := mul_le_mul_of_nonneg_right low (sq_nonneg _)
      _ = 2*((U.card:ℝ)*q)^2 := by ring
      _ ≤ 2*(n^2)^2 := by gcongr
      _ = 4096*(n/(j:ℝ))^8*((j:ℝ)^2*q^2)/2 := by rw [eq];ring
      _ ≤ _ := by
        have v := mul_le_mul_of_nonneg_left size
          (show 0 ≤ 4096*(n/(j:ℝ))^8*j*q^2 by positivity)
        change _ ≤ 4096*(n/(j:ℝ))^8*V.card*((j:ℝ)*q^2)
        linarith only [v]
  next => simp


/-- One choice of all the subsets. Every point occurring at least j times
still occurs at least half as often. Each chosen subset has bounded doubling
in the difference-set convention, including the empty case. -/
theorem uniform_retention (held : ∀ t ∈ S, f t ⊆ offsets D t)
    (large : ∀ t ∈ S, j ≤ (f t).card)
    (cap : (D.card:ℝ) ≤ n) (np : 0 < n) (jp : 0 < j) :
    ∃ C : G → Finset G,
      (∀ t ∈ S, C t ⊆ f t ∧
        ((C t-C t).card:ℝ) ≤ 4096*(n/(j:ℝ))^8*(C t).card) ∧
      ∀ x : G, 2*(S.filter fun t => x ∈ f t).card ≤
        j + 2*(S.filter fun t => x ∈ C t).card := by
  exact ⟨fun t => core D (f t) j n,
    fun _ ht => ⟨selected_sub ..,doubling cap np jp (large _ ht)⟩,
    fun x => retained x held large cap np jp⟩

end Repeated

end GoldbachCircleToolkit.CommonTranslate
