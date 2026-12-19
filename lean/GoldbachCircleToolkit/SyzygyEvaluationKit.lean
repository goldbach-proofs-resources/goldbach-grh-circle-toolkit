import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds for relations between polynomial values

Let a finite family of integer polynomials have no nonzero syzygy
with multipliers of degree at most D, where D is positive.
For sufficiently large natural x, every nonzero integer relation
between the values at x has some coefficient of absolute value at
least x^D. A nonzero rational relation has logarithmic projective
height at least D log x.

Write the coefficients of a short relation in signed base x.
The resulting polynomial combination is a multiple of X - x, with
a quotient whose coefficients lie in a fixed finite box. A quotient
used at two different bases would give a forbidden syzygy.
The bound is uniform in the relation, including its support.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.SyzygyEvaluation

open Finset

open Polynomial Filter
open scoped Classical

variable {α : Type} [Fintype α] {x L D M : ℕ} {a : ℤ} {P Q R : ℤ[X]}
variable {f A B : α → ℤ[X]} {p : α → ℤ}

/-- Degree and coefficient bounds, both inclusive. -/
def Box (L M : ℕ) (P : ℤ[X]) :=
  P.natDegree ≤ L ∧ ∀ j,(P.coeff j).natAbs ≤ M

theorem digits (hx : 0 < x) (size : a.natAbs < x^(L+1)) :
    ∃ P : ℤ[X],Box L x P ∧ P.eval (x:ℤ)=a := by
  induction L generalizing a with
  | zero =>
    rw [zero_add,pow_one] at size
    refine ⟨C a,⟨by simp,fun j => ?_⟩,eval_C⟩
    rw [coeff_C]
    split
    · exact size.le
    simp
  | succ n ih =>
    have less : (a.tdiv x).natAbs < x^(n+1) := by
      rw [Int.natAbs_tdiv,Int.natAbs_natCast]
      exact (Nat.div_lt_iff_lt_mul hx).mpr (by rwa [←pow_succ])
    obtain ⟨P,⟨deg,small⟩,ev⟩ := ih less
    refine ⟨C (a.tmod x)+X*P,⟨?_,?_⟩,?_⟩
    · refine (natDegree_add_le ..).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      rw [natDegree_X]
      omega
    · rintro (_|j)
      · rw [coeff_add,coeff_X_mul_zero,add_zero,coeff_C_zero,Int.natAbs_tmod,Int.natAbs_natCast]
        exact (Nat.mod_lt _ hx).le
      rw [coeff_add,coeff_X_mul,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add]
      exact small j
    rw [eval_add,eval_C,eval_mul,eval_X,ev,Int.tmod_add_mul_tdiv]

theorem finite_box (L M : ℕ) : {P | Box L M P}.Finite := by
  let r (P : ℤ[X]) (i : Fin (L+1)) := P.coeff i.val
  have inc : r '' {P | Box L M P} ⊆ {u | ∀ i,u i ∈ Set.Icc (-(M:ℤ)) M} := by
    rintro _ ⟨P,⟨_,h⟩,rfl⟩ i
    have s := h i.val
    change -(M:ℤ) ≤ P.coeff i.val ∧ P.coeff i.val ≤ M
    omega
  have fin := Set.Finite.pi' (fun _ : Fin (L+1) => Set.finite_Icc (-(M:ℤ)) M)
  refine (fin.subset inc).of_finite_image ?_
  intro P hp Q hq eq
  ext n
  by_cases le : n ≤ L
  · exact congrFun eq ⟨n,Nat.lt_succ_of_le le⟩
  rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (lt_of_not_ge le)),
    coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (lt_of_not_ge le))]

def weight (P : ℤ[X]) := ∑ j ∈ P.support,(P.coeff j).natAbs
def width (f : α → ℤ[X]) := ∑ i,weight (f i)
def order (f : α → ℤ[X]) := ∑ i,(f i).natDegree

theorem Box.product (box : Box L x P) (Q : ℤ[X]) (j : ℕ) :
    ((P*Q).coeff j).natAbs ≤ x*weight Q := by
  conv_lhs => rw [as_sum_support_C_mul_X_pow Q,mul_sum,finsetSum_coeff]
  rw [weight,mul_sum]
  apply (Int.natAbs_sum_le ..).trans
  refine sum_le_sum fun n _ => ?_
  rw [←mul_assoc,coeff_mul_X_pow']
  split
  · rw [mul_comm P,coeff_C_mul,Int.natAbs_mul,mul_comm]
    exact Nat.mul_le_mul_right _ (box.2 _)
  simp

theorem combination (box : ∀ i,Box L x (A i)) (f : α → ℤ[X]) :
    Box (L+order f) (x*width f) (∑ i,A i*f i) := by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (Nat.add_le_add (box i).1
      (single_le_sum (f:=fun j => (f j).natDegree) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  intro j
  rw [finsetSum_coeff,width,mul_sum]
  exact (Int.natAbs_sum_le ..).trans (sum_le_sum fun i _ => (box i).product (f i) j)

theorem carry_step {z w : ℤ} (hx : 2 ≤ x) (lo : w.natAbs ≤ 2*M)
    (bound : (w-x*z).natAbs ≤ x*M) : z.natAbs ≤ 2*M := by
  have p := Int.natAbs_sub_le w (w-x*z)
  rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_natCast] at p
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x by omega)
  nlinarith [Nat.mul_le_mul_right M hx]

theorem carry_box (hx : 2 ≤ x) (h : Box D (x*M) ((X-C (x:ℤ))*Q)) : Box D (2*M) Q := by
  constructor
  · by_cases nz : Q=0
    · simp [nz]
    have le := h.1
    rw [natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C] at le
    omega
  intro j
  induction j with
  | zero =>
    have b := h.2 0
    rw [sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul] at b
    exact carry_step hx (w:=0) (by simp) b
  | succ j ih =>
    have b := h.2 (j+1)
    rw [sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul] at b
    exact carry_step hx ih b

def AtCarry (f : α → ℤ[X]) (L : ℕ) (Q : ℤ[X]) (x : ℕ) :=
  ∃ A : α → ℤ[X],(∀ i,(A i).natDegree ≤ L) ∧
    (∑ i,A i*f i)=(X-C (x:ℤ))*Q ∧ ∃ i,(A i).eval (x:ℤ) ≠ 0

/-- An integer relation of sup norm strictly below the indicated power of the base. -/
def IsShort (f : α → ℤ[X]) (D x : ℕ) :=
  ∃ p : α → ℤ,(∀ i,(p i).natAbs < x^D) ∧ (∑ i,p i*(f i).eval (x:ℤ))=0 ∧
    ∃ i,p i ≠ 0

theorem carry_exists (hx : 2 ≤ x) (h : IsShort f (L+1) x) :
    ∃ Q,Box (L+order f) (2*width f) Q ∧ AtCarry f L Q x := by
  obtain ⟨p,size,eq,i,live⟩ := h
  choose A box ev using fun j => digits (by omega : 0 < x) (size j)
  have root : (X-C (x:ℤ)) ∣ ∑ j,A j*f j := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_finsetSum]
    simpa only [eval_mul,ev] using eq
  obtain ⟨Q,hQ⟩ := root
  have b := combination box f
  rw [hQ] at b
  exact ⟨Q,carry_box hx b,A,fun j => (box j).1,hQ,i,by rwa [ev]⟩

/-- No nonzero polynomial combination vanishes with all multipliers of degree ≤ D. -/
def NoSyzygy (f : α → ℤ[X]) (D : ℕ) :=
  ∀ B : α → ℤ[X],(∀ i,(B i).natDegree ≤ D) → (∑ i,B i*f i)=0 → ∀ i,B i=0

theorem NoSyzygy.unique {y : ℕ} (h : NoSyzygy f (L+1)) (u : AtCarry f L Q x)
    (v : AtCarry f L Q y) : x=y := by
  obtain ⟨A,da,a,i,live⟩ := u
  obtain ⟨B,db,b,_⟩ := v
  let T (j) := (X-C (y:ℤ))*A j-(X-C (x:ℤ))*B j
  have deg (j) : (T j).natDegree ≤ L+1 := by
    refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_))
    · rw [natDegree_X_sub_C];have := da j;omega
    rw [natDegree_X_sub_C];have := db j;omega
  have eq : ∑ j,T j*f j=0 := by
    calc
      _ = (X-C (y:ℤ))*(∑ j,A j*f j)-(X-C (x:ℤ))*(∑ j,B j*f j) := by
        simp only [T,sub_mul,sum_sub_distrib,mul_sum,mul_assoc]
      _ = _ := by rw [a,b];ring
  have z := congrArg (eval (x:ℤ)) (h T deg eq i)
  simp only [T,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,sub_zero,eval_zero] at z
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right live)

/-- From symbolic independence to a uniform lower bound for all integral relations. -/
theorem NoSyzygy.excludes (h : NoSyzygy f (L+1)) :
    ∀ᶠ x in atTop,¬ IsShort f (L+1) x := by
  have single (Q : ℤ[X]) : ∀ᶠ x in atTop,¬ AtCarry f L Q x := by
    by_cases hit : ∃ x,AtCarry f L Q x
    · obtain ⟨x,hx⟩ := hit
      filter_upwards [eventually_gt_atTop x] with y hy bad
      exact hy.ne (h.unique hx bad)
    exact .of_forall fun x hx => hit ⟨x,hx⟩
  have all := (eventually_all_finite (finite_box (L+order f) (2*width f))).mpr
    (fun Q _ => single Q)
  filter_upwards [all,eventually_ge_atTop 2] with x banned large bad
  obtain ⟨Q,box,use⟩ := carry_exists large bad
  exact banned Q box use

open Real Height
variable {q : α → ℚ}

def scale (q : α → ℚ) := ∏ i,(q i).den
def maxSize (q : ℚ) := max q.num.natAbs q.den
def cleared (q : α → ℚ) (i : α) : ℤ :=
  (q i).num*↑(∏ j ∈ univ.erase i,(q j).den)

theorem scale_pos (q : α → ℚ) : 0 < scale q :=
  prod_pos fun i _ => (q i).den_pos

theorem scale_mul (q : α → ℚ) (i : α) : (scale q:ℚ)*q i=(cleared q i:ℚ) := by
  rw [cleared,scale,←mul_prod_erase _ _ (mem_univ i),Nat.cast_mul,
    mul_right_comm,Rat.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]

theorem cleared_size (q : α → ℚ) (i : α) :
    (cleared q i).natAbs ≤ ∏ j,maxSize (q j) := by
  rw [cleared,Int.natAbs_mul,Int.natAbs_natCast,←mul_prod_erase _ _ (mem_univ i)]
  exact Nat.mul_le_mul (le_max_left ..) (prod_le_prod fun _ _ => le_max_right ..)

theorem short_of_rational (hx : 0 < x) (q : α → ℚ)
    (small : ∑ i,logHeight₁ (q i) < D*log (x:ℝ))
    (eq : ∑ i,q i*(↑((f i).eval (x:ℤ)):ℚ)=0) (live : ∃ i,q i ≠ 0) :
    IsShort f D x := by
  have bound : ∏ i,maxSize (q i) < x^D := by
    have h (z : ℚ) : logHeight₁ z=log (maxSize z:ℝ) := by
      exact Rat.logHeight₁_eq_log_max z
    have pos (z : ℚ) : 0 < maxSize z := lt_of_lt_of_le z.den_pos (le_max_right ..)
    have e : log (↑(∏ i,maxSize (q i)):ℝ)=∑ i,logHeight₁ (q i) := by
      simp only [h,Nat.cast_prod]
      exact log_prod fun i _ => (Nat.cast_pos.mpr (pos (q i))).ne'
    have high : (↑(∏ i,maxSize (q i)):ℝ) < ↑(x^D) := by
      apply (log_lt_log_iff (by exact_mod_cast prod_pos (fun i _ => pos (q i))) (by positivity)).mp
      rw [e,Nat.cast_pow,Real.log_pow]
      exact small
    exact_mod_cast high
  refine ⟨cleared q,fun i => (cleared_size q i).trans_lt bound,?_,?_⟩
  · have t := congrArg ((scale q:ℚ)*·) eq
    simp only [mul_sum,←mul_assoc,scale_mul,mul_zero] at t
    exact_mod_cast t
  obtain ⟨i,ne⟩ := live
  refine ⟨i,fun z => ?_⟩
  have h := scale_mul q i
  rw [z,Int.cast_zero] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (scale_pos q).ne') ne h

theorem primitive (q : α → ℚ) (live : ∃ i,q i ≠ 0) :
    ∃ (p : α → ℤ) (s : ℚ),s ≠ 0 ∧ univ.gcd p=1 ∧ ∀ i,s*q i=(p i:ℚ) := by
  obtain ⟨j,nz⟩ := live
  obtain ⟨p,fac,gcd⟩ := Finset.extract_gcd (cleared q) ⟨j,mem_univ _⟩
  let d := univ.gcd (cleared q)
  have e (i) : (scale q:ℚ)*q i=(d:ℚ)*↑(p i) := by
    rw [scale_mul,fac i (mem_univ i),Int.cast_mul]
  have ns : (scale q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (scale_pos q).ne'
  have nd : (d:ℚ) ≠ 0 := left_ne_zero_of_mul (show (d:ℚ)*↑(p j) ≠ 0 by
    rw [←e];exact mul_ne_zero ns nz)
  refine ⟨p,(scale q:ℚ)/d,div_ne_zero ns nd,gcd,fun i => ?_⟩
  rw [div_mul_eq_mul_div,e,mul_div_cancel_left₀ _ nd]

theorem primitive_size (hp : univ.gcd p=1) {s : ℚ} (ns : s ≠ 0)
    (mul : ∀ i,s*q i=(p i:ℚ)) (j : α) :
    ((p j).natAbs:ℝ) ≤ exp (logHeight q) := by
  have : Nonempty α := ⟨j⟩
  have eq : logHeight q=log (↑(⨆ i,|p i|):ℝ) := by
    rw [←logHeight_smul_eq_logHeight q ns,
      show s • q=Int.cast ∘ p from funext mul,
      Rat.logHeight_eq_max_abs_of_gcd_eq_one hp]
  by_cases h : p j=0
  · rw [h];simp [le_of_lt (exp_pos _)]
  have le : |p j| ≤ ⨆ i,|p i| := Finite.le_ciSup_of_le j le_rfl
  have pos : 0 < (↑(⨆ i,|p i|):ℝ) := Int.cast_pos.mpr ((abs_pos.mpr h).trans_le le)
  rw [eq,exp_log pos]
  rw [←Int.cast_natCast,Int.natCast_natAbs]
  exact Int.cast_le.mpr le

theorem from_projective (hx : 0 < x) (q : α → ℚ)
    (small : logHeight q < D*log (x:ℝ))
    (eq : ∑ i,q i*(↑((f i).eval (x:ℤ)):ℚ)=0) (live : ∃ i,q i ≠ 0) :
    IsShort f D x := by
  obtain ⟨p,s,ns,gcd,mul⟩ := primitive q live
  have bound : exp (logHeight q) < (x:ℝ)^D := by
    rw [←exp_log (show 0 < (x:ℝ)^D by positivity),log_pow,exp_lt_exp]
    exact small
  refine ⟨p,fun i => ?_,?_,?_⟩
  · exact_mod_cast (primitive_size gcd ns mul i).trans_lt bound
  · have t := congrArg (s*·) eq
    simp only [mul_sum,←mul_assoc,mul,mul_zero] at t
    exact_mod_cast t
  obtain ⟨i,ne⟩ := live
  exact ⟨i,fun z => mul_ne_zero ns ne ((mul i).trans (by rw [z,Int.cast_zero]))⟩

/-- Eventually every nonzero rational dependence has large projective height. -/
theorem NoSyzygy.projective (h : NoSyzygy f (L+1)) :
    ∀ᶠ x : ℕ in atTop,∀ q : α → ℚ,(∃ i,q i ≠ 0) →
      (∑ i,q i*(↑((f i).eval (x:ℤ)):ℚ)=0) →
      ((L+1:ℕ):ℝ)*log (x:ℝ) ≤ logHeight q := by
  filter_upwards [h.excludes,eventually_gt_atTop 0] with x ban pos q live eq
  exact le_of_not_gt fun bad => ban (from_projective pos q bad eq live)

end GoldbachCircleToolkit.SyzygyEvaluation
