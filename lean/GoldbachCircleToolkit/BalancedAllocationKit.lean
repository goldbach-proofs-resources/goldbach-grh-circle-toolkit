import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Simultaneous optimization on a polymatroid

Fix a normalized monotone submodular rank on subsets of a finite
ground set and a strictly positive weight at each site. The theorem
`balance` constructs a base x saturating every lower level set of x / w.
The same x maximizes the sum of min (x i) (a * w i) for every real a.
The maximizing vector is unique on the ground set when all these
thresholds are imposed together.

For each required retained weight, `Balanced.saddle` gives a fractional
retention rule that keeps low ratios first and retains a common
fraction of all ties. The resulting payoff against x is minimal
among admissible rules and maximal among feasible allocations against
that rule. With unit weights and integer retention counts,
`Balanced.fixed_card` gives a uniform distribution on actual subsets
of the requested cardinality that achieves the same saddle property.

The construction uses repeated contraction at minimum
density subsets and works with arbitrary real weights and capacities.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

noncomputable section
namespace GoldbachCircleToolkit.BalancedAllocation

open scoped Classical

variable {ι : Type*} [DecidableEq ι] {S A B U V : Finset ι}
  {r : Finset ι → ℝ} {w x y : ι → ℝ} {b a : ℝ}

/-- A real-valued polymatroid rank, restricted to a finite ground set. -/
structure Rank (S : Finset ι) (r : Finset ι → ℝ) : Prop where
  zero : r ∅ = 0
  mono : ∀ A B,A ⊆ B → B ⊆ S → r A ≤ r B
  submod : ∀ A B,A ⊆ S → B ⊆ S → r (A ∪ B)+r (A ∩ B) ≤ r A+r B

def feasible (S : Finset ι) (r : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  (∀ i ∈ S,0 ≤ x i) ∧ ∀ A ⊆ S,(∑ i ∈ A,x i) ≤ r A

/-- The coordinates below a common weighted threshold. -/
def below (S : Finset ι) (w x : ι → ℝ) (a : ℝ) :=
  S.filter fun i => x i < a*w i

/-- Every strict lower level set is tight. -/
structure Balanced (S : Finset ι) (r : Finset ι → ℝ) (w x : ι → ℝ) : Prop where
  fits : feasible S r x
  full : (∑ i ∈ S,x i) = r S
  tight : ∀ a : ℝ,(∑ i ∈ below S w x a,x i) = r (below S w x a)

def contract (r : Finset ι → ℝ) (A B : Finset ι) := r (A ∪ B)-r A

theorem Rank.contract (rank : Rank S r) (inside : A ⊆ S) :
    Rank (S \ A) (BalancedAllocation.contract r A) := by
  constructor
  · simp [BalancedAllocation.contract]
  · intro U V uv vs
    exact sub_le_sub (rank.mono _ _ (union_subset_union Subset.rfl uv)
      (union_subset inside (vs.trans sdiff_subset))) le_rfl
  intro U V us vs
  have sub := rank.submod (A ∪ U) (A ∪ V)
    (union_subset inside (us.trans sdiff_subset))
    (union_subset inside (vs.trans sdiff_subset))
  have cup : A ∪ U ∪ (A ∪ V) = A ∪ (U ∪ V) := by ext;simp;tauto
  have cap : (A ∪ U) ∩ (A ∪ V) = A ∪ (U ∩ V) := by ext;simp;tauto
  rw [cup,cap] at sub
  simp only [BalancedAllocation.contract]
  linarith only [sub]

theorem density_block (ne : S.Nonempty) (wp : ∀ i ∈ S,0 < w i)
    (lower : ∀ U ⊆ S,b*(∑ i ∈ U,w i) ≤ r U) :
    ∃ A ⊆ S,A.Nonempty ∧ ∃ a : ℝ,b ≤ a ∧ a*(∑ i ∈ A,w i) = r A ∧
      ∀ U ⊆ S,a*(∑ i ∈ U,w i) ≤ r U := by
  let T := S.powerset.erase ∅
  let d (U : Finset ι) := r U / (∑ i ∈ U,w i)
  have incl {U : Finset ι} : U ∈ T ↔ U ⊆ S ∧ U.Nonempty := by
    simp [T,nonempty_iff_ne_empty,and_comm]
  have pos (U : Finset ι) (h : U ∈ T) : 0 < ∑ i ∈ U,w i := by
    obtain ⟨sub,on⟩ := incl.mp h
    exact sum_pos (fun i hi => wp i (sub hi)) on
  obtain ⟨A,mem,minimal⟩ := T.exists_min_image d ⟨S,incl.mpr ⟨Subset.rfl,ne⟩⟩
  obtain ⟨sub,on⟩ := incl.mp mem
  refine ⟨A,sub,on,d A,(le_div_iff₀ (pos A mem)).mpr (lower A sub),
    div_mul_cancel₀ _ (pos A mem).ne',?_⟩
  intro U us
  rcases U.eq_empty_or_nonempty with eq | yes
  · simpa [eq] using lower U us
  have h := incl.mpr ⟨us,yes⟩
  exact (le_div_iff₀ (pos U h)).mp (minimal U h)

theorem residual_floor (inside : A ⊆ S) (full : a*(∑ i ∈ A,w i) = r A)
    (low : ∀ U ⊆ S,a*(∑ i ∈ U,w i) ≤ r U) (V : Finset ι) (vs : V ⊆ S \ A) :
    a*(∑ i ∈ V,w i) ≤ contract r A V := by
  have dis : Disjoint A V := disjoint_left.mpr fun _ ha hv => (mem_sdiff.mp (vs hv)).2 ha
  have h := low _ (union_subset inside (vs.trans sdiff_subset))
  rw [sum_union dis,mul_add,full] at h
  exact le_sub_iff_add_le'.mpr h

def join (A : Finset ι) (a : ℝ) (w y : ι → ℝ) (i : ι) :=
  if i ∈ A then a*w i else y i

theorem join_sum (A : Finset ι) (a : ℝ) (w y : ι → ℝ) (U : Finset ι) :
    (∑ i ∈ U,join A a w y i) = a*(∑ i ∈ A ∩ U,w i) + ∑ i ∈ U \ A,y i := by
  have part := sum_sdiff (f:=join A a w y) (inter_subset_right (s₁:=A) (s₂:=U))
  rw [sdiff_inter_self_right] at part
  rw [←part,add_comm,mul_sum]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun i hi => ite_eq_left (mem_inter.mp hi).1
  exact sum_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2

theorem join_feasible (rank : Rank S r) (inside : A ⊆ S) (ap : 0 ≤ a)
    (wp : ∀ i ∈ S,0 < w i) (low : ∀ U ⊆ S,a*(∑ i ∈ U,w i) ≤ r U)
    (ok : feasible (S \ A) (contract r A) y) :
    feasible S r (join A a w y) := by
  constructor
  · intro i hi
    by_cases h : i ∈ A
    · rw [join,ite_eq_left h]
      exact mul_nonneg ap (wp i hi).le
    rw [join,ite_eq_right h]
    exact ok.1 i (mem_sdiff.mpr ⟨hi,h⟩)
  intro U us
  rw [join_sum]
  have rest := ok.2 (U \ A) (sdiff_subset_sdiff us Subset.rfl)
  have more := rank.submod A U inside us
  have eq : A ∪ (U \ A) = A ∪ U := by ext; simp
  rw [contract,eq] at rest
  linarith only [low (A ∩ U) (inter_subset_left.trans inside),rest,more]

theorem join_tight (full : a*(∑ i ∈ A,w i) = r A)
    (inside : A ⊆ U) (rest : (∑ i ∈ U \ A,y i) = contract r A (U \ A)) :
    (∑ i ∈ U,join A a w y i) = r U := by
  have cover : A ∪ (U \ A) = U := by ext i; simp; grind
  rw [join_sum,inter_eq_left.mpr inside,full,rest,contract,cover,add_sub_cancel]

theorem join_floor (floor : ∀ i ∈ S \ A,a*w i ≤ y i) :
    ∀ i ∈ S,a*w i ≤ join A a w y i := by
  intro i hi
  unfold join
  split
  · exact le_rfl
  next h => exact floor i (mem_sdiff.mpr ⟨hi,h⟩)

theorem join_balanced (rank : Rank S r) (inside : A ⊆ S) (ap : 0 ≤ a)
    (wp : ∀ i ∈ S,0 < w i) (low : ∀ U ⊆ S,a*(∑ i ∈ U,w i) ≤ r U)
    (full : a*(∑ i ∈ A,w i) = r A)
    (prev : Balanced (S \ A) (contract r A) w y) (floor : ∀ i ∈ S \ A,a*w i ≤ y i) :
    Balanced S r w (join A a w y) := by
  refine ⟨join_feasible rank inside ap wp low prev.fits,join_tight full inside prev.full,?_⟩
  intro c
  let U := below S w (join A a w y) c
  rcases le_or_gt c a with small|big
  · have miss : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨mem,lt⟩ := mem_filter.mp hi
      exact lt.not_ge ((mul_le_mul_of_nonneg_right small (wp i mem).le).trans
        (join_floor floor i mem))
    change (∑ i ∈ U,join A a w y i) = r U
    rw [miss,sum_empty,rank.zero]
  have seen : A ⊆ U := by
    intro i hi
    refine mem_filter.mpr ⟨inside hi,?_⟩
    rw [join,ite_eq_left hi]
    exact mul_lt_mul_of_pos_right big (wp i (inside hi))
  have cut : U \ A = below (S \ A) w y c := by
    ext i
    simp only [U,below,mem_sdiff,mem_filter]
    by_cases h : i ∈ A <;> simp [join,h]
  apply join_tight full seen
  rw [cut]
  exact prev.tight c

theorem fill_above (rank : Rank S r) (wp : ∀ i ∈ S,0 < w i) (bp : 0 ≤ b)
    (lower : ∀ U ⊆ S,b*(∑ i ∈ U,w i) ≤ r U) :
    ∃ x,Balanced S r w x ∧ ∀ i ∈ S,b*w i ≤ x i := by
  induction S using Finset.strongInductionOn generalizing r b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · subst S
      refine ⟨fun _ => 0,⟨?_,?_,?_⟩,?_⟩ <;> simp [feasible,below,rank.zero]
    obtain ⟨A,inside,on,a,le,full,low⟩ := density_block ne wp lower
    have pos := bp.trans le
    obtain ⟨y,prev,floor⟩ := ih (S \ A) (sdiff_ssubset inside on) (rank.contract inside)
      (fun i hi => wp i (mem_sdiff.mp hi).1) pos (residual_floor inside full low)
    refine ⟨join A a w y,join_balanced rank inside pos wp low full prev floor,?_⟩
    intro i hi
    exact (mul_le_mul_of_nonneg_right le (wp i hi).le).trans (join_floor floor i hi)

/-- One allocation simultaneously saturates all its strict lower level sets. -/
theorem balance (rank : Rank S r) (wp : ∀ i ∈ S,0 < w i) :
    ∃ x,Balanced S r w x := by
  have low : ∀ U ⊆ S,(0:ℝ)*(∑ i ∈ U,w i) ≤ r U := by
    intro U us
    rw [zero_mul,←rank.zero]
    exact rank.mono _ _ (empty_subset _) us
  obtain ⟨x,fit,_⟩ := fill_above rank wp le_rfl low
  exact ⟨x,fit⟩

def clipped (S : Finset ι) (w x : ι → ℝ) (a : ℝ) :=
  ∑ i ∈ S,min (x i) (a*w i)

def cut (S : Finset ι) (r : Finset ι → ℝ) (w : ι → ℝ) (a : ℝ) (U : Finset ι) :=
  r U + a*(∑ i ∈ S \ U,w i)

theorem clipped_split (S : Finset ι) (w x : ι → ℝ) (a : ℝ) :
    clipped S w x a = (∑ i ∈ below S w x a,x i)+a*(∑ i ∈ S \ below S w x a,w i) := by
  have sub : below S w x a ⊆ S := filter_subset _ _
  unfold clipped
  rw [←sum_sdiff sub,add_comm,mul_sum]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun _ hi => min_eq_left (mem_filter.mp hi).2.le
  apply sum_congr rfl
  intro i hi
  obtain ⟨m,h⟩ := mem_sdiff.mp hi
  exact min_eq_right (le_of_not_gt fun lo => h (mem_filter.mpr ⟨m,lo⟩))

theorem clipped_le_cut (ok : feasible S r y) (a : ℝ) (us : U ⊆ S) :
    clipped S w y a ≤ cut S r w a U := by
  unfold clipped cut
  rw [←sum_sdiff us,add_comm,mul_sum]
  exact add_le_add ((sum_le_sum fun i _ => min_le_left _ _).trans (ok.2 U us))
    (sum_le_sum fun i _ => min_le_right _ _)

theorem Balanced.exact_cut (ok : Balanced S r w x) (a : ℝ) :
    clipped S w x a = cut S r w a (below S w x a) := by
  rw [clipped_split,ok.tight,cut]

/-- The same allocation maximizes every weighted clipped sum. -/
theorem Balanced.maximal (ok : Balanced S r w x) (other : feasible S r y) (a : ℝ) :
    clipped S w y a ≤ clipped S w x a := by
  rw [ok.exact_cut]
  exact clipped_le_cut other a (filter_subset _ _)

theorem Balanced.minimum (ok : Balanced S r w x) (a : ℝ) (us : U ⊆ S) :
    cut S r w a (below S w x a) ≤ cut S r w a U := by
  rw [←ok.exact_cut]
  exact clipped_le_cut ok.fits a us

theorem clipped_lt_cut (ok : feasible S r x) (us : U ⊆ S)
    (miss : ¬ below S w x a ⊆ U) :
    clipped S w x a < cut S r w a U := by
  obtain ⟨i,hi,hu⟩ := not_subset.mp miss
  obtain ⟨m,lt⟩ := mem_filter.mp hi
  unfold clipped cut
  rw [←sum_sdiff us,add_comm,mul_sum]
  apply add_lt_add_of_le_of_lt ((sum_le_sum fun _ _ => min_le_left _ _).trans (ok.2 U us))
  exact sum_lt_sum (fun _ _ => min_le_right _ _)
    ⟨i,mem_sdiff.mpr ⟨m,hu⟩,lt_of_le_of_lt (min_le_left _ _) lt⟩

theorem Balanced.least_cut (ok : Balanced S r w x) (us : U ⊆ S)
    (opt : cut S r w a U ≤ clipped S w x a) : below S w x a ⊆ U := by
  by_contra h
  exact opt.not_gt (clipped_lt_cut ok.fits us h)

theorem Balanced.dominates (ok : Balanced S r w x) (wp : ∀ i ∈ S,0 < w i)
    (other : feasible S r y) (maximal : ∀ a,clipped S w x a ≤ clipped S w y a) :
    ∀ i ∈ S,x i ≤ y i := by
  intro i hi
  let a := x i / w i
  have eq : a*w i = x i := div_mul_cancel₀ _ (wp i hi).ne'
  by_contra! lt
  have lost : i ∈ below S w y a := mem_filter.mpr ⟨hi,by rwa [eq]⟩
  have add : below S w y a ⊆ below S w x a := by
    by_contra h
    have strict := clipped_lt_cut other (show below S w x a ⊆ S from filter_subset _ _) h
    rw [←ok.exact_cut] at strict
    exact strict.not_ge (maximal a)
  exact (mem_filter.mp (add lost)).2.ne eq.symm

theorem Balanced.unique (ok : Balanced S r w x) (wp : ∀ i ∈ S,0 < w i)
    (other : feasible S r y) (maximal : ∀ a,clipped S w x a ≤ clipped S w y a) :
    ∀ i ∈ S,x i = y i := by
  have le := ok.dominates wp other maximal
  intro i hi
  refine (le i hi).eq_of_not_lt ?_
  intro lt
  have strict := sum_lt_sum le ⟨i,hi,lt⟩
  rw [ok.full] at strict
  exact strict.not_ge (other.2 _ Subset.rfl)

def through (S : Finset ι) (w x : ι → ℝ) (a : ℝ) :=
  S.filter fun i => x i ≤ a*w i

omit [DecidableEq ι] in
theorem below_through (S : Finset ι) (w x : ι → ℝ) (a : ℝ) :
    below S w x a ⊆ through S w x a := by
  intro i hi
  obtain ⟨m,lt⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,lt.le⟩

theorem Balanced.through_tight (ok : Balanced S r w x)
    (wp : ∀ i ∈ S,0 < w i) (a : ℝ) :
    (∑ i ∈ through S w x a,x i) = r (through S w x a) := by
  let U := through S w x a
  change (∑ i ∈ U,x i) = r U
  by_cases done : S ⊆ U
  · rw [Subset.antisymm (show U ⊆ S from filter_subset _ _) done,ok.full]
  obtain ⟨i,m,out⟩ := not_subset.mp done
  obtain ⟨j,hj,minimal⟩ := (S \ U).exists_min_image (fun j => x j / w j)
    ⟨i,mem_sdiff.mpr ⟨m,out⟩⟩
  obtain ⟨inS,away⟩ := mem_sdiff.mp hj
  have lt : a < x j / w j := (lt_div_iff₀ (wp j inS)).mpr
    (lt_of_not_ge fun le => away (mem_filter.mpr ⟨inS,le⟩))
  have on : U = below S w x (x j / w j) := by
    ext k
    constructor
    · intro h
      obtain ⟨mem,lo⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem,lo.trans_lt (mul_lt_mul_of_pos_right lt (wp k mem))⟩
    intro h
    obtain ⟨mem,lo⟩ := mem_filter.mp h
    by_contra off
    exact (minimal k (mem_sdiff.mpr ⟨mem,off⟩)).not_gt ((div_lt_iff₀ (wp k mem)).mpr lo)
  rw [on,ok.tight]

omit [DecidableEq ι] in
theorem bracket (wp : ∀ i ∈ S,0 < w i) (xp : ∀ i ∈ S,0 ≤ x i)
    (hp : 0 ≤ b) (cap : b ≤ ∑ i ∈ S,w i) :
    ∃ a : ℝ,0 ≤ a ∧ (∑ i ∈ below S w x a,w i) ≤ b ∧ b ≤ ∑ i ∈ through S w x a,w i := by
  rcases hp.eq_or_lt with eq | pos
  · have em : below S w x 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨m,lt⟩ := mem_filter.mp hi
      rw [zero_mul] at lt
      exact lt.not_ge (xp i m)
    refine ⟨0,le_rfl,by rwa [em,sum_empty],?_⟩
    rw [←eq]
    exact sum_nonneg fun i hi => (wp i (mem_filter.mp hi).1).le
  have ne : S.Nonempty := by
    by_contra! e
    rw [e,sum_empty] at cap
    exact pos.not_ge cap
  let d (i : ι) := x i / w i
  let T := S.filter fun j => b ≤ ∑ i ∈ through S w x (d j),w i
  obtain ⟨k,hk,top⟩ := S.exists_max_image d ne
  have all : through S w x (d k) = S :=
    filter_eq_self.mpr fun i hi => (div_le_iff₀ (wp i hi)).mp (top i hi)
  have kt : k ∈ T := mem_filter.mpr ⟨hk,by rwa [all]⟩
  obtain ⟨j,hj,small⟩ := T.exists_min_image d ⟨k,kt⟩
  obtain ⟨m,hi⟩ := mem_filter.mp hj
  refine ⟨d j,div_nonneg (xp j m) (wp j m).le,?_,hi⟩
  rcases (below S w x (d j)).eq_empty_or_nonempty with e|on
  · rwa [e,sum_empty]
  obtain ⟨i,here,large⟩ := (below S w x (d j)).exists_max_image d on
  obtain ⟨mem,lt⟩ := mem_filter.mp here
  have lt' : d i < d j := (div_lt_iff₀ (wp i mem)).mpr lt
  by_contra! bad
  apply lt'.not_ge (small i (mem_filter.mpr ⟨mem,?_⟩))
  apply bad.le.trans
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    have hit := (mem_filter.mp hl).1
    exact mem_filter.mpr ⟨hit,(div_le_iff₀ (wp l hit)).mp (large l hl)⟩
  exact fun l hl _ => (wp l (mem_filter.mp hl).1).le

variable {v z : ι → ℝ} {t : ℝ}

def kept (S : Finset ι) (v x : ι → ℝ) := ∑ i ∈ S,v i*x i

def mixture (A B : Finset ι) (t : ℝ) (i : ι) :=
  (if i ∈ A then 1-t else 0) + (if i ∈ B then t else 0)

def allowed (S : Finset ι) (w : ι → ℝ) (b : ℝ) (v : ι → ℝ) :=
  (∀ i ∈ S,v i ∈ Set.Icc (0:ℝ) 1) ∧ b ≤ kept S v w

theorem mixture_sum (asub : A ⊆ S) (bsub : B ⊆ S) (t : ℝ) (x : ι → ℝ) :
    kept S (mixture A B t) x = (1-t)*(∑ i ∈ A,x i)+t*(∑ i ∈ B,x i) := by
  simp only [kept,mixture,add_mul,ite_mul,zero_mul,sum_add_distrib,←sum_filter,
    ←mul_sum,show S.filter (· ∈ A) = A by ext i;simp;grind,
    show S.filter (· ∈ B) = B by ext i;simp;grind]

theorem mixture_box (A B : Finset ι) (lo : 0 ≤ t) (hi : t ≤ 1) (i : ι) :
    mixture A B t i ∈ Set.Icc (0:ℝ) 1 := by
  rw [Set.mem_Icc]
  unfold mixture
  split_ifs <;> constructor <;> linarith

omit [DecidableEq ι] in
theorem interpolate {l u : ℝ} (le : l ≤ b) (ge : b ≤ u) :
    ∃ t : ℝ,0 ≤ t ∧ t ≤ 1 ∧ (1-t)*l+t*u=b := by
  rcases (le.trans ge).eq_or_lt with eq|lt
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  have pos := sub_pos.mpr lt
  refine ⟨(b-l)/(u-l),div_nonneg (sub_nonneg.mpr le) pos.le,
    (div_le_one pos).mpr (sub_le_sub ge le_rfl),?_⟩
  linarith only [div_mul_cancel₀ (b-l) pos.ne']

/-- The fractional cut is 1 below the threshold, t on it, 0 above it. -/
def retain (S : Finset ι) (w x : ι → ℝ) (a t : ℝ) :=
  mixture (below S w x a) (through S w x a) t

theorem Balanced.adversary (ok : Balanced S r w x) (wp : ∀ i ∈ S,0 < w i)
    (lo : 0 ≤ t) (hi : t ≤ 1) (other : feasible S r y) (a : ℝ) :
    kept S (retain S w x a t) y ≤ kept S (retain S w x a t) x := by
  have sub : below S w x a ⊆ S := filter_subset _ _
  have sub' : through S w x a ⊆ S := filter_subset _ _
  rw [retain,mixture_sum sub sub',mixture_sum sub sub' t x,ok.tight,ok.through_tight wp]
  exact add_le_add (mul_le_mul_of_nonneg_left (other.2 _ sub) (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left (other.2 _ sub') lo)

theorem retain_point {i : ι} (hi : i ∈ S) (box : v i ∈ Set.Icc (0:ℝ) 1)
    (a t : ℝ) : retain S w x a t i*(x i-a*w i) ≤ v i*(x i-a*w i) := by
  rcases lt_trichotomy (x i) (a*w i) with lt|eq|gt
  · have on : retain S w x a t i = 1 := by simp [retain,mixture,below,through,hi,lt,lt.le]
    exact mul_le_mul_of_nonpos_right (box.2.trans on.ge) (sub_nonpos.mpr lt.le)
  · rw [eq,sub_self,mul_zero,mul_zero]
  have off : retain S w x a t i = 0 := by
    simp [retain,mixture,below,through,hi,gt.not_ge,gt.not_gt]
  exact mul_le_mul_of_nonneg_right (off.le.trans box.1) (sub_nonneg.mpr gt.le)

theorem retain_minimal (ap : 0 ≤ a) (exactWeight : kept S (retain S w x a t) w = b)
    (alt : allowed S w b v) :
    kept S (retain S w x a t) x ≤ kept S v x := by
  have total := sum_le_sum (s:=S) fun i hi =>
    retain_point (w:=w) (x:=x) (v:=v) hi (alt.1 i hi) a t
  simp only [mul_sub,mul_left_comm (retain S w x a t _) a,mul_left_comm (v _) a,
    sum_sub_distrib,←mul_sum] at total
  change kept S (retain S w x a t) x - a * kept S (retain S w x a t) w ≤
    kept S v x - a * kept S v w at total
  rw [exactWeight] at total
  linarith only [total,mul_le_mul_of_nonneg_left alt.2 ap]

/-- A single allocation solves every fractional retention game.
The minimizing strategy depends only on its level sets and the budget.
It bounds the payoff of every other feasible allocation simultaneously. -/
theorem Balanced.saddle (ok : Balanced S r w x) (wp : ∀ i ∈ S,0 < w i)
    (hp : 0 ≤ b) (cap : b ≤ ∑ i ∈ S,w i) :
    ∃ a t : ℝ,0 ≤ a ∧ 0 ≤ t ∧ t ≤ 1 ∧
      let z := retain S w x a t
      allowed S w b z ∧ kept S z w = b ∧
      (∀ y,feasible S r y → kept S z y ≤ kept S z x) ∧
      (∀ v,allowed S w b v → kept S z x ≤ kept S v x) := by
  obtain ⟨a,ap,left,right⟩ := bracket wp ok.fits.1 hp cap
  obtain ⟨t,lo,hi,eq⟩ := interpolate left right
  have exactWeight : kept S (retain S w x a t) w = b := by
    rw [retain,mixture_sum (show below S w x a ⊆ S from filter_subset _ _)
      (show through S w x a ⊆ S from filter_subset _ _),eq]
  exact ⟨a,t,ap,lo,hi,⟨fun i _ => mixture_box _ _ lo hi i,exactWeight.ge⟩,exactWeight,
    fun _ other => ok.adversary wp lo hi other a,
    fun _ alt => retain_minimal ap exactWeight alt⟩

def frequency (U : Finset ι) (k : ℕ) :=
  if k = 0 then 0 else (U.card-1).choose (k-1)

theorem frequency_count (U : Finset ι) (k : ℕ) {i : ι} (hi : i ∈ U) :
    ((U.powersetCard k).filter (i ∈ ·)).card = frequency U k := by
  by_cases h : k = 0
  · simp [h,frequency]
  have eq := card_filter_powersetCard_subset {i} U k (singleton_subset_iff.mpr hi)
    (by rw [card_singleton];omega)
  simpa [frequency,h] using eq

theorem frequency_bound {U : Finset ι} {k : ℕ} (hk : k ≤ U.card) :
    frequency U k ≤ (U.powersetCard k).card := by
  rcases U.eq_empty_or_nonempty with e|⟨i,hi⟩
  · subst U
    have : k = 0 := by simpa using hk
    simp [frequency,this]
  rw [←frequency_count U k hi]
  exact card_filter_le _ _

theorem uniform_sum (U : Finset ι) (k : ℕ) (x : ι → ℝ) :
    (∑ J ∈ U.powersetCard k,∑ i ∈ J,x i) = (frequency U k:ℝ)*∑ i ∈ U,x i := by
  have inner (J : Finset ι) (h : J ∈ U.powersetCard k) :
      (∑ i ∈ J,x i) = ∑ i ∈ U,if i ∈ J then x i else 0 := by
    have sub := (mem_powersetCard.mp h).1
    rw [←sum_filter,show U.filter (· ∈ J) = J by ext;simp;grind]
  rw [sum_congr rfl inner,sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [←sum_filter,sum_const,nsmul_eq_mul,frequency_count U k hi]

def choices (A B : Finset ι) (k : ℕ) :=
  ((B \ A).powersetCard k).image fun J => J ∪ A

theorem choices_sum (ab : A ⊆ B) (k : ℕ) (x : ι → ℝ) :
    let n : ℝ := ((B \ A).powersetCard k).card
    let m : ℝ := frequency (B \ A) k
    (∑ J ∈ choices A B k,∑ i ∈ J,x i) = (n-m)*(∑ i ∈ A,x i)+m*(∑ i ∈ B,x i) := by
  intro n m
  have dis (J : Finset ι) (hj : J ∈ (B \ A).powersetCard k) : Disjoint J A :=
    disjoint_of_subset_left (mem_powersetCard.mp hj).1 disjoint_sdiff_self_left
  have inj : Set.InjOn (fun J => J ∪ A) (↑((B \ A).powersetCard k) : Set (Finset ι)) := by
    intro J hj U hu eq
    exact (union_sdiff_cancel_right (dis J hj)).symm.trans
      ((congrArg (· \ A) eq).trans (union_sdiff_cancel_right (dis U hu)))
  rw [choices,sum_image inj,sum_congr rfl (fun J hj => sum_union (dis J hj)),
    sum_add_distrib,uniform_sum,sum_const,nsmul_eq_mul,←sum_sdiff ab]
  unfold n m
  ring

theorem choices_comparison (ab : A ⊆ B) {k : ℕ} (hk : k ≤ (B \ A).card)
    (leA : (∑ i ∈ A,y i) ≤ ∑ i ∈ A,x i) (leB : (∑ i ∈ B,y i) ≤ ∑ i ∈ B,x i) :
    (∑ J ∈ choices A B k,∑ i ∈ J,y i) ≤ ∑ J ∈ choices A B k,∑ i ∈ J,x i := by
  rw [choices_sum ab k y,choices_sum ab k x]
  exact add_le_add (mul_le_mul_of_nonneg_left leA
    (sub_nonneg.mpr (Nat.cast_le.mpr (frequency_bound hk))))
    (mul_le_mul_of_nonneg_left leB (Nat.cast_nonneg _))

theorem exchange_bound (ap : 0 ≤ a) (size : U.card ≤ V.card)
    (lo : ∀ i ∈ U \ V,x i ≤ a) (hi : ∀ i ∈ V \ U,a ≤ x i) :
    (∑ i ∈ U,x i) ≤ ∑ i ∈ V,x i := by
  have su := inter_subset_left (s₁:=U) (s₂:=V)
  have sv := inter_subset_right (s₁:=U) (s₂:=V)
  have card : (U \ (U ∩ V)).card ≤ (V \ (U ∩ V)).card := by
    rw [card_sdiff_of_subset su,card_sdiff_of_subset sv]
    exact Nat.sub_le_sub_right size _
  rw [←sum_sdiff su,←sum_sdiff sv]
  refine add_le_add_left ?_ _
  have left := sum_le_sum lo
  have right := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul] at left right
  rw [sdiff_inter_self_left,sdiff_inter_self_right] at card ⊢
  exact left.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) ap).trans right)

theorem choices_data {k : ℕ} (ab : A ⊆ B) (h : U ∈ choices A B k) :
    A ⊆ U ∧ U ⊆ B ∧ U.card = k+A.card := by
  obtain ⟨J,hj,rfl⟩ := mem_image.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hj
  exact ⟨subset_union_right,union_subset (sub.trans sdiff_subset) ab,
    by rw [card_union_of_disjoint (disjoint_of_subset_left sub disjoint_sdiff_self_left),sz]⟩

theorem threshold_choice (ap : 0 ≤ a)
    (lo : below S (fun _ => 1) x a ⊆ U) (hi : U ⊆ through S (fun _ => 1) x a)
    (sub : V ⊆ S) (sz : U.card ≤ V.card) : (∑ i ∈ U,x i) ≤ ∑ i ∈ V,x i := by
  apply exchange_bound ap sz
  · intro i h
    simpa using (mem_filter.mp (hi (mem_sdiff.mp h).1)).2
  intro i h
  obtain ⟨m,off⟩ := mem_sdiff.mp h
  exact le_of_not_gt fun lt => off (lo (mem_filter.mpr ⟨sub m,by simpa⟩))

/-- With unit weights and an integer retention count there is an
exact saddle point using a uniform distribution on subsets of
that cardinality. Every subset in the support minimizes the sum of
the balanced allocation. -/
theorem Balanced.fixed_card (ok : Balanced S r (fun _ => 1) x) {m : ℕ} (ms : m ≤ S.card) :
    ∃ F : Finset (Finset ι),F.Nonempty ∧
      (∀ U ∈ F,U ⊆ S ∧ U.card = m ∧
        ∀ V ⊆ S,m ≤ V.card → (∑ i ∈ U,x i) ≤ ∑ i ∈ V,x i) ∧
      (∀ y,feasible S r y → (∑ U ∈ F,∑ i ∈ U,y i) ≤ ∑ U ∈ F,∑ i ∈ U,x i) := by
  let w (_ : ι) : ℝ := 1
  have wp : ∀ i ∈ S,0 < w i := fun _ _ => zero_lt_one
  have bound : (m:ℝ) ≤ ∑ i ∈ S,w i := by simpa [w] using ms
  obtain ⟨a,ap,le,ge⟩ := bracket wp ok.fits.1 (Nat.cast_nonneg m) bound
  let A := below S w x a
  let B := through S w x a
  have ab : A ⊆ B := below_through _ _ _ _
  have bs : B ⊆ S := filter_subset _ _
  have lo : A.card ≤ m := by simpa [A,w] using le
  have hi : m ≤ B.card := by simpa [B,w] using ge
  let k := m-A.card
  have hk : k ≤ (B \ A).card := by
    rw [card_sdiff_of_subset ab]
    exact Nat.sub_le_sub_right hi _
  refine ⟨choices A B k,(powersetCard_nonempty.mpr hk).image _,?_,?_⟩
  · intro U hu
    obtain ⟨au,ub,size⟩ := choices_data ab hu
    have exactSize := size.trans (Nat.sub_add_cancel lo)
    exact ⟨ub.trans bs,exactSize,fun _ sub sz =>
      threshold_choice ap au ub sub (exactSize.le.trans sz)⟩
  intro y fit
  exact choices_comparison ab hk ((fit.2 _ (ab.trans bs)).trans_eq (ok.tight a).symm)
    ((fit.2 _ bs).trans_eq (ok.through_tight wp a).symm)

end GoldbachCircleToolkit.BalancedAllocation
