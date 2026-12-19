import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite monotone covers of plane curves on the natural lattice

For a nonzero polynomial in two variables over the rationals, `zeros_split`
covers its natural points by finitely many relations on which an increase
of the first coordinate forces a weak increase of the second. Vertical
lines are allowed. The reflected version `gap_split` treats the difference
of the coordinates where that difference is nonnegative.

On each irreducible component, resultants rule out zero derivatives past
a fixed threshold. A root is marked by the signs of its horizontal
derivative and all its nonconstant-order vertical derivatives through the
vertical degree. The mean value theorem gives uniqueness on vertical lines.
Compactness in horizontal strips and the intermediate value theorem
allow the marked root to be followed to the left.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.MonotoneCurve

open Finset

open Polynomial Polynomial.Bivariate Filter
open scoped Topology Classical

abbrev Plane := Polynomial (Polynomial ℚ)
variable {P Q : Plane} {n k : ℕ} {x y r t a b l t₀ : ℝ} {F : Plane → ℝ}

/-! ## Resultants and derivatives -/

def dx (P : Plane) : Plane := swap (derivative (swap P))
def dy (P : Plane) (k : ℕ) : Plane := (⇑derivative)^[k] P

theorem resultant_nonzero (irr : Irreducible P) (pos : 0 < P.natDegree)
    (nd : ¬P ∣ Q) : resultant P Q ≠ 0 := by
  let M := FractionRing (Polynomial ℚ)
  let u := algebraMap (Polynomial ℚ) M
  have inj : Function.Injective u := IsFractionRing.injective _ _
  have prim := irr.isPrimitive pos.ne'
  have ir : Irreducible (P.map u) := prim.irreducible_iff_irreducible_map_fraction_map.mp irr
  have np : ¬ P.map u ∣ Q.map u :=
    fun dv => nd (prim.dvd_of_fraction_map_dvd_fraction_map dv)
  have ne := resultant_ne_zero _ _ (ir.coprime_iff_not_dvd.mpr np)
  rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,
    resultant_map_map] at ne
  exact fun h => ne (by rw [h,map_zero])

theorem dy_zero_iff (P : Plane) (k : ℕ) :
    dy P k=0 ↔ P=0 ∨ P.natDegree < k := by
  cases k with
  | zero => simp [dy]
  | succ k =>
    have degree (P : Plane) (k : ℕ) : (dy P k).natDegree=P.natDegree-k := by
      induction k with
      | zero => simp [dy]
      | succ k ih =>
        rw [show dy P (k+1)=derivative (dy P k) from Function.iterate_succ_apply' ..,
          natDegree_derivative,ih]
        omega
    rw [show dy P (k+1)=derivative (dy P k) from Function.iterate_succ_apply' ..,
      derivative_eq_zero,degree]
    by_cases z : P=0
    · simp [z]
    rw [or_iff_right z]
    omega

theorem dy_not_dvd (nz : P ≠ 0) (hk : 0 < k) (le : k ≤ P.natDegree) :
    ¬ P ∣ dy P k := by
  intro dv
  have live : dy P k ≠ 0 := (dy_zero_iff ..).not.mpr (not_or.mpr ⟨nz,not_lt.mpr le⟩)
  have h := (natDegree_le_of_dvd dv live).trans (natDegree_iterate_derivative P k)
  omega

theorem dx_not_dvd (nz : P ≠ 0) (h : 0 < (swap P).natDegree) :
    ¬P ∣ dx P := by
  intro dv
  have d := map_dvd swap dv
  rw [dx,swap_swap_apply] at d
  exact dy_not_dvd (show swap P ≠ 0 by simpa using nz) Nat.one_pos h d

def val (P : Plane) (x y : ℝ) := aevalAeval x y P
def vertical (P : Plane) (x : ℝ) := P.map (aeval x).toRingHom

theorem val_swap (P : Plane) (x y : ℝ) : val (swap P) x y=val P y x :=
  aevalAeval_swap x y P

theorem val_vert (P : Plane) (x y : ℝ) : val P x y=(vertical P x).eval y := by
  unfold val vertical
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [map_add,h,k,Polynomial.map_add,eval_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aevalAeval_C,aevalAeval_Y,
      Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,eval_mul,eval_C,eval_pow,eval_X]
    rfl

theorem val_cont (P : Plane) : Continuous (fun z : ℝ × ℝ => val P z.1 z.2) := by
  unfold val
  induction P using Polynomial.induction_on' with
  | add P Q h k =>
    simp only [map_add]
    exact h.add k
  | monomial n a =>
    simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aevalAeval_C,aevalAeval_Y]
    exact ((a.continuous_aeval).comp continuous_fst).mul (continuous_snd.pow n)

theorem val_y (P : Plane) (x y : ℝ) :
    HasDerivAt (val P x) (val (derivative P) x y) y := by
  rw [show val P x=(fun t => (vertical P x).eval t) from funext (val_vert _ _),val_vert,
    vertical,vertical,←derivative_map]
  exact Polynomial.hasDerivAt _ _

theorem val_x (P : Plane) (x y : ℝ) :
    HasDerivAt (fun t => val P t y) (val (dx P) x y) x := by
  simpa only [dx,val_swap,show val (swap P) y=(fun t => val P t y) by
    funext t;exact val_swap ..] using val_y (swap P) y x

theorem rat_tail {p : ℚ[X]} (nz : p ≠ 0) :
    ∀ᶠ x : ℝ in atTop,aeval x p ≠ 0 := by
  let f := algebraMap ℚ ℝ
  have live : p.map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff f.injective).mpr nz
  filter_upwards [eventually_gt_atTop ((p.map f).cauchyBound:ℝ)] with x gt root
  have h : (p.map f).IsRoot x := by rwa [IsRoot.def,eval_map,←aeval_def]
  have le : ‖x‖ < ((p.map f).cauchyBound:ℝ) := h.norm_lt_cauchyBound live
  rw [Real.norm_eq_abs] at le
  exact gt.not_ge ((le_abs_self x).trans le.le)

theorem away (irr : Irreducible P) (pos : 0 < P.natDegree) (nd : ¬P ∣ Q) :
    ∀ᶠ x : ℝ in atTop,∀ y : ℝ,val P x y=0 → val Q x y ≠ 0 := by
  obtain ⟨A,B,_,_,eq⟩ :=
    exists_mul_add_mul_eq_C_resultant P Q le_rfl le_rfl (Or.inl pos.ne')
  filter_upwards [rat_tail (resultant_nonzero irr pos nd)] with x live y hp hq
  have e := congrArg (aevalAeval x y) eq
  rw [map_add,map_mul,map_mul,aevalAeval_C] at e
  unfold val at hp hq
  rw [hp,hq,zero_mul,zero_mul,add_zero] at e
  exact live e.symm

def RegularAt (P : Plane) (x : ℝ) :=
  ∀ y : ℝ,val P x y=0 → val (dx P) x y ≠ 0 ∧
    ∀ k,0 < k → k ≤ P.natDegree → val (dy P k) x y ≠ 0

theorem regular_tail (irr : Irreducible P) (px : 0 < (swap P).natDegree)
    (py : 0 < P.natDegree) : ∀ᶠ x : ℝ in atTop,RegularAt P x := by
  have each (i : ℕ) (hi : i ∈ Finset.Icc 1 P.natDegree) :=
    away irr py (dy_not_dvd irr.ne_zero (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  filter_upwards [away irr py (dx_not_dvd irr.ne_zero px),
    (Finset.Icc 1 P.natDegree).finite_toSet.eventually_all.mpr each] with x a b y h
  exact ⟨a y h,fun i hi le => b i (mem_Icc.mpr ⟨hi,le⟩) y h⟩

/-! ## Bounds in horizontal strips -/

open scoped NNReal

def coeffMax (P : Plane) (x : ℝ) :=
  (range P.natDegree).sup (fun i => ‖aeval x (P.coeff i)‖₊)

theorem coeffMax_cont (P : Plane) : Continuous (coeffMax P) := by
  have h := Continuous.finset_sup (s:=range P.natDegree)
    (f:=fun i (t : ℝ) => ‖aeval t (P.coeff i)‖₊)
    (fun i _ => (P.coeff i).continuous_aeval.nnNorm)
  simpa only [show coeffMax P=(range P.natDegree).sup
    (fun i (t : ℝ) => ‖aeval t (P.coeff i)‖₊) by ext;simp [coeffMax,Finset.sup_apply]] using h

theorem bound_vert (live : aeval x P.leadingCoeff ≠ 0) (root : val P x y=0) :
    y < (coeffMax P x:ℝ)/‖aeval x P.leadingCoeff‖+1 := by
  have lc : (vertical P x).leadingCoeff=aeval x P.leadingCoeff :=
    leadingCoeff_map_of_leadingCoeff_ne_zero (aeval x).toRingHom live
  have nz := leadingCoeff_ne_zero.mp (show (vertical P x).leadingCoeff ≠ 0 by rw [lc];exact live)
  have rt : (vertical P x).IsRoot y := by rwa [IsRoot.def,←val_vert]
  have h := rt.norm_lt_cauchyBound nz
  have le : (range (vertical P x).natDegree).sup (fun i => ‖(vertical P x).coeff i‖₊)
      ≤ coeffMax P x := by
    refine Finset.sup_le fun i hi => ?_
    rw [vertical,coeff_map]
    exact le_sup (f:=fun i => ‖aeval x (P.coeff i)‖₊)
      (mem_range.mpr ((mem_range.mp hi).trans_le natDegree_map_le))
  have a : ‖y‖ < ((vertical P x).cauchyBound:ℝ) := h
  rw [Real.norm_eq_abs,cauchyBound,lc,NNReal.coe_add,NNReal.coe_one,
    NNReal.coe_div,coe_nnNorm] at a
  exact (le_abs_self _).trans_lt (a.trans_le
    (add_le_add (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr le) (norm_nonneg _)) le_rfl))

theorem strip_bound (P : Plane) {l t : ℝ} (nz : ∀ y,l ≤ y → aeval y (swap P).leadingCoeff ≠ 0) :
    ∃ B : ℝ,∀ x y : ℝ,l ≤ y → y ≤ t → val P x y=0 → x < B := by
  have cont : ContinuousOn (fun y : ℝ => (coeffMax (swap P) y:ℝ)/
      ‖aeval y (swap P).leadingCoeff‖+1) (Set.Icc l t) :=
    (((continuous_subtype_val.comp (coeffMax_cont (swap P))).continuousOn.div
      (swap P).leadingCoeff.continuous_aeval.norm.continuousOn (fun y (hy : y ∈ Set.Icc l t) => norm_ne_zero_iff.mpr (nz y hy.1))).add
        continuousOn_const)
  obtain ⟨B,cap⟩ := isCompact_Icc.bddAbove_image cont
  exact ⟨B,fun x y ly yt h => (bound_vert (nz y ly) ((val_swap _ _ _).trans h)).trans_le
    (cap ⟨y,⟨ly,yt⟩,rfl⟩)⟩

/-! ## Sign tests and uniqueness on each vertical line -/

def tests (P : Plane) := insert (dx P) ((Icc 1 P.natDegree).image (dy P))

def Aligned (P : Plane) (F : Plane → ℝ) (x y : ℝ) :=
  ∀ Q ∈ tests P,0 < F Q * val Q x y

def Cell (P : Plane) (F : Plane → ℝ) (x y : ℝ) :=
  val P x y=0 ∧ Aligned P F x y

theorem RegularAt.free (reg : RegularAt P x) (root : val P x y=0) :
    ∀ Q ∈ tests P,val Q x y ≠ 0 := by
  intro Q h
  rcases mem_insert.mp h with rfl|mem
  · exact (reg y root).1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  exact (reg y root).2 _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

theorem Aligned.around (h : Aligned P F x y) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y),Aligned P F z.1 z.2 := by
  refine (tests P).finite_toSet.eventually_all.mpr fun Q hQ => ?_
  exact ((continuous_const.mul (val_cont Q)).continuousAt).eventually
    (lt_mem_nhds (h Q hQ))

theorem Aligned.testY (h : Aligned P F x y) (pos : 0 < k) (le : k ≤ P.natDegree) :
    0 < F (dy P k)*val (dy P k) x y :=
  h _ (mem_insert_of_mem (mem_image.mpr ⟨k,mem_Icc.mpr ⟨pos,le⟩,rfl⟩))

theorem Aligned.testX (h : Aligned P F x y) : 0 < F (dx P)*val (dx P) x y :=
  h _ (mem_insert_self ..)

theorem Aligned.nonzero (h : Aligned P F x y) : ∀ Q ∈ tests P,F Q ≠ 0 :=
  fun Q mem => left_ne_zero_of_mul (h Q mem).ne'

def ClosedCell (P : Plane) (F : Plane → ℝ) : Set (ℝ × ℝ) :=
  {z | val P z.1 z.2=0} ∩ ⋂ Q ∈ tests P,{z | 0 ≤ F Q*val Q z.1 z.2}

theorem closed_cell (P : Plane) (F : Plane → ℝ) : IsClosed (ClosedCell P F) :=
  (isClosed_eq (val_cont P) continuous_const).inter (isClosed_iInter fun Q =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_const.mul (val_cont Q)))

theorem Cell.closes (h : Cell P F x y) : (x,y) ∈ ClosedCell P F :=
  ⟨h.1,Set.mem_iInter₂.mpr fun Q mem => (h.2 Q mem).le⟩

theorem opens (reg : RegularAt P x) (nz : ∀ Q ∈ tests P,F Q ≠ 0)
    (h : (x,y) ∈ ClosedCell P F) : Cell P F x y :=
  ⟨h.1,fun Q mem => lt_of_le_of_ne (Set.mem_iInter₂.mp h.2 Q mem)
    (mul_ne_zero (nz Q mem) (reg.free h.1 Q mem)).symm⟩

theorem between_pos {f g : ℝ → ℝ} (dif : ∀ x,HasDerivAt f (g x) x)
    (fa : 0 < f a) (fb : 0 < f b)
    (sign : ∀ r ∈ Set.Ioo a b,∀ t ∈ Set.Ioo a b,0 ≤ g r*g t)
    (ht : t ∈ Set.Ioo a b) : 0 < f t := by
  by_contra! bad
  have cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (dif x).continuousAt
  obtain ⟨p,hp,e⟩ := exists_hasDerivAt_eq_slope f g ht.1 cont.continuousOn (fun x _ => dif x)
  obtain ⟨q,hq,d⟩ := exists_hasDerivAt_eq_slope f g ht.2 cont.continuousOn (fun x _ => dif x)
  have h := sign p ⟨hp.1,hp.2.trans ht.2⟩ q ⟨ht.1.trans hq.1,hq.2⟩
  rw [e,d] at h
  exact h.not_gt (mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht.1))
    (div_pos (by linarith) (sub_pos.mpr ht.2)))

theorem paired {d r t : ℝ} (h : 0 < d*r) (k : 0 < d*t) : 0 < r*t := by
  have e : 0 < d^2*(r*t) := by
    rw [show d^2*(r*t)=d*r*(d*t) by ring]
    exact mul_pos h k
  exact pos_of_mul_pos_right e (sq_nonneg d)

theorem next_y (P : Plane) (k : ℕ) (x y : ℝ) :
    HasDerivAt (val (dy P k) x) (val (dy P (k+1)) x y) y := by
  rw [show dy P (k+1)=derivative (dy P k) from Function.iterate_succ_apply' ..]
  exact val_y ..

theorem strong_vertical (left : Aligned P F x a) (right : Aligned P F x b)
    (pos : 0 < k) (le : k ≤ P.natDegree) :
    ∀ t ∈ Set.Ioo a b,0 < F (dy P k)*val (dy P k) x t := by
  induction le using Nat.decreasingInduction with
  | self =>
    refine fun t ht => between_pos
      (f:=fun z => F (dy P P.natDegree)*val (dy P P.natDegree) x z)
      (g:=fun z => F (dy P P.natDegree)*
      val (dy P (P.natDegree+1)) x z)
      (fun z => (next_y P P.natDegree x z).const_mul _)
      (left.testY pos le_rfl) (right.testY pos le_rfl) ?_ ht
    intro r _ t _
    have e : dy P (P.natDegree+1)=0 := (dy_zero_iff ..).mpr (Or.inr (by omega))
    simp [e,val]
  | of_succ i hi ih =>
    refine fun t ht => between_pos
      (f:=fun z => F (dy P i)*val (dy P i) x z)
      (g:=fun z => F (dy P i)*val (dy P (i+1)) x z)
      (fun z => (next_y P i x z).const_mul _)
      (left.testY pos hi.le) (right.testY pos hi.le) ?_ ht
    intro r hr t ht
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (paired (ih (by omega) r hr)
      (ih (by omega) t ht)).le

theorem Cell.not_lt (left : Cell P F x a) (right : Cell P F x b) (deg : 0 < P.natDegree) :
    ¬a < b := by
  intro lt
  have cont : Continuous (val P x) :=
    continuous_iff_continuousAt.mpr fun t => (val_y P x t).continuousAt
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope (val P x) (val (derivative P) x)
    lt cont.continuousOn (fun z _ => val_y ..)
  have h := strong_vertical left.2 right.2 Nat.one_pos deg c hc
  rw [left.1,right.1,sub_zero,zero_div] at e
  have z : val (dy P 1) x c=0 := e
  rw [z,mul_zero] at h
  exact lt_irrefl _ h

theorem Cell.unique (left : Cell P F x a) (right : Cell P F x b) (deg : 0 < P.natDegree) :
    a=b :=
  le_antisymm (le_of_not_gt (right.not_lt left deg)) (le_of_not_gt (left.not_lt right deg))

theorem Cell.ypos (h : Cell P F x y) (deg : 0 < P.natDegree) :
    0 < F (dy P 1)*val (derivative P) x y :=
  h.2.testY Nat.one_pos deg

/-! ## Local continuation below a root -/

variable {f : ℝ → ℝ} {c : ℝ}

theorem less_left (h : HasDerivAt f c x) (pos : 0 < c) :
    ∀ᶠ t in 𝓝[<] x,f t < f x := by
  have hi := ((hasDerivAt_iff_tendsto_slope.mp h).eventually
    (lt_mem_nhds pos)).filter_mono (nhdsLT_le_nhdsNE x)
  filter_upwards [hi,self_mem_nhdsWithin] with t e lt
  have lt' : t < x := lt
  rw [slope_def_field] at e
  exact sub_neg.mp ((div_pos_iff.mp e).resolve_left
    (fun a => (sub_neg.mpr lt').not_ge a.2.le)).1

theorem more_right (h : HasDerivAt f c x) (pos : 0 < c) :
    ∀ᶠ t in 𝓝[>] x,f x < f t := by
  have hi := ((hasDerivAt_iff_tendsto_slope.mp h).eventually
    (lt_mem_nhds pos)).filter_mono (nhdsGT_le_nhdsNE x)
  filter_upwards [hi,self_mem_nhdsWithin] with t e lt
  have lt' : x < t := lt
  rw [slope_def_field] at e
  exact sub_pos.mp ((div_pos_iff.mp e).resolve_right
    (fun a => (sub_pos.mpr lt').not_ge a.2.le)).1

theorem more_left (h : HasDerivAt f c x) (neg : c < 0) :
    ∀ᶠ t in 𝓝[<] x,f x < f t := by
  filter_upwards [less_left h.neg (neg_pos.mpr neg)] with t e
  exact neg_lt_neg_iff.mp e

theorem rectangle {R : ℝ → ℝ → Prop}
    (h : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y),R z.1 z.2) {l : ℝ} (ly : l < y) :
    ∃ b < y,l < b ∧ ∀ᶠ r in 𝓝 x,∀ t ∈ Set.Icc b y,R r t := by
  have mem : {z : ℝ × ℝ | R z.1 z.2} ∈ 𝓝 (x,y) := h
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp mem
  obtain ⟨s,t,⟨sy,yt⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨b,lo,hi⟩ := _root_.exists_between (max_lt sy ly)
  refine ⟨b,hi,(max_lt_iff.mp lo).2,?_⟩
  filter_upwards [hU] with r hr u hu
  exact sub (show (r,u) ∈ U ×ˢ V from ⟨hr,inside
    ⟨(max_lt_iff.mp lo).1.trans_le hu.1,hu.2.trans_lt yt⟩⟩)

theorem Cell.lower_value (h : Cell P F x y) (deg : 0 < P.natDegree) (ly : l < y) :
    ∃ t ∈ Set.Ioo l y,∀ᶠ r in 𝓝 x,F (dy P 1)*val P r t < 0 := by
  let s := F (dy P 1)
  have less : ∀ᶠ t in 𝓝[<] y,s*val P x t < s*val P x y :=
    less_left ((val_y P x y).const_mul s) (h.ypos deg)
  obtain ⟨t,neg,mem⟩ := (less.and (Ioo_mem_nhdsLT ly)).exists
  rw [h.1,mul_zero] at neg
  have ctx : ContinuousAt (fun r => s*val P r t) x :=
    ((val_x P x t).const_mul s).continuousAt
  exact ⟨t,mem,ctx.tendsto.eventually_lt_const neg⟩

theorem cross_below (P : Plane) (lt : t < y) {s : ℝ}
    (neg : s*val P r t < 0) (pos : 0 < s*val P r y) :
    ∃ u ∈ Set.Icc t y,val P r u=0 := by
  have cont : Continuous (fun u => s*val P r u) :=
    continuous_iff_continuousAt.mpr fun u => ((val_y P r u).const_mul s).continuousAt
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc lt.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (s*val P r t) (s*val P r y) from ⟨neg.le,pos.le⟩)
  exact ⟨u,hu,(mul_eq_zero.mp e).resolve_left (left_ne_zero_of_mul pos.ne')⟩

theorem Cell.below (h : Cell P F x y) (deg : 0 < P.natDegree) (ly : l < y) :
    ∀ᶠ r in 𝓝 x,0 < F (dy P 1)*val P r y →
      ∃ t,l < t ∧ t ≤ y ∧ Cell P F r t := by
  obtain ⟨b,hi,lo,st⟩ := rectangle (R:=Aligned P F) h.2.around ly
  obtain ⟨t,mem,low⟩ := h.lower_value deg hi
  filter_upwards [st,low] with r stable neg pos
  obtain ⟨u,hu,e⟩ := cross_below P mem.2 neg pos
  exact ⟨u,(lo.trans mem.1).trans_le hu.1,hu.2,e,
    stable u ⟨mem.1.le.trans hu.1,hu.2⟩⟩

def moves (P : Plane) (F : Plane → ℝ) (x y : ℝ) := F (dy P 1)*val (dx P) x y

theorem Cell.go_right (h : Cell P F x y) (deg : 0 < P.natDegree) (ly : l < y)
    (pos : 0 < moves P F x y) (xt : x < t) :
    ∃ r ∈ Set.Ioo x t,∃ z,l < z ∧ z ≤ y ∧ Cell P F r z := by
  have m := more_right ((val_x P x y).const_mul (F (dy P 1))) pos
  have low := (h.below deg ly).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi x))
  obtain ⟨r,mem,a,b⟩ := ((show ∀ᶠ r in 𝓝[>] x,r ∈ Set.Ioo x t from Ioo_mem_nhdsGT xt).and
    (m.and low)).exists
  rw [h.1,mul_zero] at a
  exact ⟨r,mem,b a⟩

theorem Cell.go_left (h : Cell P F x y) (deg : 0 < P.natDegree) (ly : l < y)
    (neg : moves P F x y < 0) (tx : t < x) :
    ∃ r ∈ Set.Ioo t x,∃ z,l < z ∧ z ≤ y ∧ Cell P F r z := by
  have m := more_left ((val_x P x y).const_mul (F (dy P 1))) neg
  have low := (h.below deg ly).filter_mono (nhdsWithin_le_nhds (s:=Set.Iio x))
  obtain ⟨r,mem,a,b⟩ := ((show ∀ᶠ r in 𝓝[<] x,r ∈ Set.Ioo t x from Ioo_mem_nhdsLT tx).and
    (m.and low)).exists
  rw [h.1,mul_zero] at a
  exact ⟨r,mem,b a⟩

theorem Cell.same_way (h : Cell P F x y) (g : Cell P F a b)
    (deg : 0 < P.natDegree) : 0 < moves P F x y*moves P F a b := by
  have v := left_ne_zero_of_mul (h.ypos deg).ne'
  unfold moves
  rw [mul_mul_mul_comm]
  exact mul_pos (mul_self_pos.mpr v) (paired h.2.testX g.2.testX)

/-! ## Compactness and order in a quadrant -/

/-- On this quadrant the derivative tests are nonzero at all roots,
there are no roots on the lower edge, and each horizontal strip is bounded. -/
structure Tail (P : Plane) (a l : ℝ) : Prop where
  deg : 0 < P.natDegree
  regular : ∀ x,a ≤ x → RegularAt P x
  edge : ∀ x,a ≤ x → val P x l ≠ 0
  bounded : ∀ t,∃ B : ℝ,∀ x y : ℝ,l ≤ y → y ≤ t → val P x y=0 → x < B

theorem quadrant (irr : Irreducible P) (px : 0 < (swap P).natDegree)
    (py : 0 < P.natDegree) : ∃ a l,Tail P a l := by
  have ne : swap P ≠ 0 := by simpa using irr.ne_zero
  obtain ⟨l,nz⟩ := eventually_atTop.mp (rat_tail (leadingCoeff_ne_zero.mpr ne))
  have bound (t : ℝ) := strip_bound (t:=t) P nz
  obtain ⟨a,reg⟩ := eventually_atTop.mp (regular_tail irr px py)
  obtain ⟨b,h⟩ := bound l
  exact ⟨max a b,l,py,fun x hx => reg x (max_le_iff.mp hx).1,
    fun x hx e => (h x l le_rfl le_rfl e).not_ge (max_le_iff.mp hx).2,bound⟩

def patch (P : Plane) (F : Plane → ℝ) (b l t : ℝ) : Set (ℝ × ℝ) :=
  {z | b ≤ z.1 ∧ l < z.2 ∧ z.2 ≤ t ∧ Cell P F z.1 z.2}

theorem Tail.compact (h : Tail P a l) (ab : a ≤ b)
    (nz : ∀ Q ∈ tests P,F Q ≠ 0) (t : ℝ) : IsCompact (patch P F b l t) := by
  obtain ⟨B,bound⟩ := h.bounded t
  have eq : patch P F b l t=(Set.Icc b B ×ˢ Set.Icc l t) ∩ ClosedCell P F := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨bx,ly,yt,cell⟩
      exact ⟨⟨⟨bx,(bound _ _ ly.le yt cell.1).le⟩,ly.le,yt⟩,cell.closes⟩
    rintro ⟨⟨⟨bx,_⟩,ly,yt⟩,closed⟩
    have ax := ab.trans bx
    have cell := opens (h.regular x ax) nz closed
    have ne : l ≠ y := fun e => h.edge x ax (by rw [e];exact cell.1)
    exact ⟨bx,lt_of_le_of_ne ly ne,yt,cell⟩
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (closed_cell ..)

theorem Tail.descend (h : Tail P a l) (ab : a ≤ b) (bx : b ≤ x)
    (ly : l < y) (cell : Cell P F x y) : ∃ z,l < z ∧ z ≤ y ∧ Cell P F b z := by
  have non : (patch P F b l y).Nonempty := ⟨(x,y),bx,ly,le_rfl,cell⟩
  have compact := h.compact ab cell.2.nonzero y
  obtain ⟨⟨u,v⟩,⟨bu,lv,vy,c⟩,hi⟩ := compact.exists_isMaxOn non continuous_fst.continuousOn
  obtain ⟨⟨r,s⟩,⟨br,ls,sy,d⟩,lo⟩ := compact.exists_isMinOn non continuous_fst.continuousOn
  have sign : moves P F u v ≤ 0 := by
    by_contra! pos
    obtain ⟨p,⟨up,_⟩,q,lq,qv,e⟩ := c.go_right h.deg lv pos (lt_add_one u)
    exact up.not_ge (hi (show (p,q) ∈ patch P F b l y from
      ⟨bu.trans up.le,lq,qv.trans vy,e⟩))
  have neg : moves P F r s < 0 := by
    by_contra! ge
    exact (c.same_way d h.deg).not_ge (mul_nonpos_of_nonpos_of_nonneg sign ge)
  have eq : b=r := by
    by_contra ne
    obtain ⟨p,⟨bp,pr⟩,q,lq,qs,e⟩ := d.go_left h.deg ls neg (lt_of_le_of_ne br ne)
    exact pr.not_ge (lo (show (p,q) ∈ patch P F b l y from
      ⟨bp.le,lq,qs.trans sy,e⟩))
  rw [eq]
  exact ⟨s,ls,sy,d⟩

theorem Tail.ordered (h : Tail P a l) (ab : a ≤ b) (bx : b ≤ x)
    (ly : l < y) (left : Cell P F b t) (right : Cell P F x y) : t ≤ y := by
  obtain ⟨z,_,zy,c⟩ := h.descend ab bx ly right
  exact (left.unique c h.deg).le.trans zy

/-! ## Finite covers in the natural lattice -/

abbrev Net := ℕ → ℕ → Prop
variable {R S : Net}


def Ordered (R : Net) := ∀ ⦃i j k m⦄,R i j → R k m → i < k → j ≤ m

def Split (R : Net) :=
  ∃ A : Finset Net,(∀ S ∈ A,Ordered S) ∧ ∀ i j,R i j → ∃ S ∈ A,S i j

theorem Ordered.split (h : Ordered R) : Split R :=
  ⟨{R},fun _ hS => (mem_singleton.mp hS).symm ▸ h,fun _ _ e => ⟨R,mem_singleton_self _,e⟩⟩

theorem Split.mono (h : Split S) (sub : ∀ i j,R i j → S i j) : Split R := by
  obtain ⟨A,ord,cover⟩ := h
  exact ⟨A,ord,fun i j e => cover i j (sub i j e)⟩

theorem Split.union (h : Split R) (k : Split S) : Split (fun i j => R i j ∨ S i j) := by
  obtain ⟨A,ord,cover⟩ := h
  obtain ⟨B,srt,hit⟩ := k
  refine ⟨A ∪ B,fun f hf => (mem_union.mp hf).elim (ord f) (srt f),fun i j e => ?_⟩
  rcases e with e|e
  · obtain ⟨f,hf,yes⟩ := cover i j e
    exact ⟨f,mem_union_left _ hf,yes⟩
  obtain ⟨f,hf,yes⟩ := hit i j e
  exact ⟨f,mem_union_right _ hf,yes⟩

theorem split_empty : Split (fun _ _ => False) := ⟨∅,by simp⟩

theorem split_exists {α : Type} (A : Finset α) (r : α → Net) (h : ∀ a ∈ A,Split (r a)) :
    Split (fun i j => ∃ a ∈ A,r a i j) := by
  induction A using Finset.induction_on with
  | empty => simpa using split_empty
  | @insert a A out ih =>
    have u := (h a (mem_insert_self ..)).union (ih (fun b hb => h _ (mem_insert_of_mem hb)))
    apply u.mono
    intro i j e
    simpa only [exists_mem_insert] using e

theorem split_prefix (N : ℕ) : Split (fun i j => i < N ∨ j < N) := by
  have a := split_exists (range N) (fun k i _ => i=k)
    (fun k _ => Ordered.split (by intro i j n m e f lt;omega))
  have b := split_exists (range N) (fun k _ j => j=k)
    (fun k _ => Ordered.split (by intro i j n m e f lt;omega))
  apply (a.union b).mono
  intro i j e
  simpa using e

def zeros (P : Plane) : Net := fun i j => val P i j=0
def marks (A : Finset Plane) (Q : Plane) : ℝ := if Q ∈ A then 1 else -1

theorem choose_marks (reg : RegularAt P x) (root : val P x y=0) :
    ∃ A ∈ (tests P).powerset,Cell P (marks A) x y := by
  let A := (tests P).filter (fun Q => 0 < val Q x y)
  refine ⟨A,mem_powerset.mpr (filter_subset _ _),root,fun Q mem => ?_⟩
  rcases lt_or_gt_of_ne (reg.free root Q mem) with neg|pos
  · have out : Q ∉ A := fun h => neg.not_ge (mem_filter.mp h).2.le
    simpa [marks,out] using neg
  have hit : Q ∈ A := mem_filter.mpr ⟨mem,pos⟩
  simpa [marks,hit] using pos

theorem Tail.split (h : Tail P a l) : Split (zeros P) := by
  obtain ⟨N,high⟩ := exists_nat_gt (max a l)
  have late (i : ℕ) (hi : N ≤ i) : a ≤ (i:ℝ) ∧ l < i := by
    have e := max_lt_iff.mp (high.trans_le (Nat.cast_le.mpr hi))
    exact ⟨e.1.le,e.2⟩
  let R (A : Finset Plane) : Net := fun i j => N ≤ i ∧ N ≤ j ∧ Cell P (marks A) i j
  have ord (A : Finset Plane) : Ordered (R A) := by
    rintro i j k m ⟨ni,_,e⟩ ⟨_,nm,f⟩ lt
    exact Nat.cast_le (α:=ℝ) |>.mp
      (h.ordered (late _ ni).1 (Nat.cast_le.mpr lt.le) (late _ nm).2 e f)
  have part := split_exists (tests P).powerset R (fun A _ => (ord A).split)
  apply ((split_prefix N).union part).mono
  intro i j e
  by_cases early : i < N ∨ j < N
  · exact Or.inl early
  push Not at early
  obtain ⟨A,mem,cell⟩ := choose_marks (h.regular _ (late _ early.1).1) (y:=j) e
  exact Or.inr ⟨A,mem,early.1,early.2,cell⟩

theorem fixed_axis (nz : P ≠ 0) (e : P.natDegree=0) :
    ∃ N : ℕ,∀ i j : ℕ,zeros P i j → i < N := by
  obtain ⟨p,rfl⟩ := natDegree_eq_zero.mp e
  have np : p ≠ 0 := fun h => nz (by rw [h,map_zero])
  obtain ⟨a,ha⟩ := eventually_atTop.mp (rat_tail np)
  obtain ⟨N,hN⟩ := exists_nat_gt a
  refine ⟨N,fun i j h => lt_of_not_ge fun le => ha i (hN.le.trans (Nat.cast_le.mpr le)) ?_⟩
  rwa [zeros,val,aevalAeval_C] at h

theorem split_factor (irr : Irreducible P) : Split (zeros P) := by
  rcases Nat.eq_zero_or_pos P.natDegree with e|py
  · obtain ⟨N,h⟩ := fixed_axis irr.ne_zero e
    exact (split_prefix N).mono (fun i j r => Or.inl (h i j r))
  rcases Nat.eq_zero_or_pos (swap P).natDegree with e|px
  · obtain ⟨N,h⟩ := fixed_axis (show swap P ≠ 0 by simpa using irr.ne_zero) e
    exact (split_prefix N).mono (fun i j r => Or.inr (h j i ((val_swap _ _ _).trans r)))
  obtain ⟨_,_,q⟩ := quadrant irr px py
  exact q.split

theorem zeros_split (nz : P ≠ 0) : Split (zeros P) := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (nz rfl).elim
  | unit p u =>
    exact split_empty.mono fun i j r => (u.map (aevalAeval (R:=ℚ) (i:ℝ) (j:ℝ))).ne_zero r
  | mul A B na irr ih =>
    apply ((split_factor irr).union (ih na)).mono
    intro i j e
    simpa only [zeros,val,map_mul,mul_eq_zero] using e

/-! ## Reflection in the second coordinate -/

def reflect : Plane ≃ₐ[ℚ] Plane := by
  let f : Plane →ₐ[ℚ] Plane := aevalAeval (C X) (C X-X)
  have idf : f.comp f = AlgHom.id ℚ Plane := by ext <;> simp [f]
  exact AlgEquiv.ofAlgHom f f idf idf

theorem val_reflect (P : Plane) (x y : ℝ) : val (reflect P) x y=val P x (x-y) := by
  have comp : (aevalAeval (R:=ℚ) x y).comp reflect.toAlgHom=aevalAeval x (x-y) := by
    ext <;> simp [reflect]
  exact DFunLike.congr_fun comp P

theorem gap_split (nz : P ≠ 0) : Split (fun i k => ∃ j,j ≤ i ∧ k=i-j ∧ zeros P i j) := by
  apply (zeros_split (show reflect P ≠ 0 by simpa using nz)).mono
  rintro i k ⟨j,ji,rfl,h⟩
  rwa [zeros,val_reflect,Nat.cast_sub ji,sub_sub_cancel]

end GoldbachCircleToolkit.MonotoneCurve
