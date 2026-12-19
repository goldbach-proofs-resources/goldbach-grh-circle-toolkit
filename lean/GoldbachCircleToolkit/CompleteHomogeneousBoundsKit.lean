import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete homogeneous polynomials on lists of signed entries

For even n and each entry x of L, the complete homogeneous polynomial
h_n(L) satisfies

    |x|^n ≤ 2^(L.length − 1) h_n(L).

The estimate works in a linearly ordered commutative ring. It uses
deletion of one entry of a pair with opposite signs. The factor does
not grow with n. No distinctness or restriction on the signs of the
entries is needed. There is also an elementary upper estimate in
all degrees.
-/

namespace GoldbachCircleToolkit.CompleteHomogeneousBounds

open scoped Classical
variable {R : Type*} [CommRing R] {a b x : R} {L S T : List R} {n : ℕ}

/-- Complete homogeneous symmetric polynomial of degree n, evaluated
on a list. Each occurrence of a repeated entry remains a separate
variable. -/
def hom : List R → ℕ → R
  | [] => fun n => if n=0 then 1 else 0
  | a::L => Nat.rec 1 (fun n val => hom L (n+1)+a*val)

theorem zero (L : List R) : hom L 0=1 := by
  cases L <;> rfl

theorem nil (n : ℕ) : hom ([] : List R) (n+1)=0 := rfl

theorem step (a : R) (L : List R) (n : ℕ) :
    hom (a::L) (n+1) = hom L (n+1)+a*hom (a::L) n := by
  rw [hom]

theorem one_var (x : R) (n : ℕ) : hom [x] n=x^n := by
  induction n with
  | zero => rw [zero,pow_zero]
  | succ n ih => rw [step,nil,zero_add,ih,pow_succ']

theorem extra (a b : R) (L : List R) (n : ℕ) :
    hom (b::L) (n+1)-hom (a::L) (n+1)=(b-a)*hom (a::b::L) n := by
  induction n with
  | zero => rw [step,step a L,zero,zero,zero];ring
  | succ n ih =>
    rw [step b L,step a L,step a (b::L) n]
    linear_combination a*ih

theorem swap (a b : R) (L : List R) (n : ℕ) : hom (a::b::L) n=hom (b::a::L) n := by
  induction n with
  | zero => rw [zero,zero]
  | succ n ih =>
    rw [step,step b (a::L),←ih]
    linear_combination extra a b L n

theorem perm (p : L.Perm S) (n : ℕ) : hom L n=hom S n := by
  induction p generalizing n with
  | nil => rfl
  | cons x _ ih =>
    induction n with
    | zero => rw [zero,zero]
    | succ n h => rw [step,step,ih,h]
  | swap => exact swap ..
  | trans _ _ ih jh => exact (ih n).trans (jh n)

theorem remove (p : L.Perm (x::T)) (n : ℕ) :
    hom L (n+1) = hom T (n+1)+x*hom L n := by
  rw [perm p,perm p n,step]

theorem negate (L : List R) (n : ℕ) :
    hom (L.map Neg.neg) n=(-1)^n*hom L n := by
  induction L generalizing n with
  | nil =>
    cases n with
    | zero => simp [zero]
    | succ n => simp [nil]
  | cons x L ih =>
    rw [List.map_cons]
    induction n with
    | zero => simp [zero]
    | succ n h =>
      rw [step,step x L,ih,h,pow_succ]
      ring

variable [LinearOrder R] [IsStrictOrderedRing R]

def Lower (L : List R) (n : ℕ) : Prop :=
  0 ≤ hom L n ∧ ∀ x ∈ L,x^n ≤ (2:R)^(L.length-1)*hom L n

theorem nonnegative (sign : ∀ x ∈ L,0 ≤ x) (n : ℕ) : 0 ≤ hom L n := by
  induction L generalizing n with
  | nil =>
    cases n with
    | zero => rw [zero];exact zero_le_one
    | succ n => rw [nil]
  | cons a L ih =>
    have pos := sign a (by simp)
    have rest : ∀ x ∈ L,0 ≤ x := fun x hx => sign x (List.mem_cons_of_mem _ hx)
    induction n with
    | zero => rw [zero];exact zero_le_one
    | succ n h => rw [step];exact add_nonneg (ih rest _) (mul_nonneg pos h)

theorem one_sign (sign : ∀ x ∈ L,0 ≤ x) (n : ℕ) : Lower L n := by
  refine ⟨nonnegative sign n,?_⟩
  intro x hx
  have pos := sign x hx
  have p := List.perm_cons_erase hx
  have rest : ∀ y ∈ L.erase x,0 ≤ y := fun y hy =>
    sign y (p.mem_iff.mpr (List.mem_cons_of_mem _ hy))
  apply le_trans _ (le_mul_of_one_le_left (nonnegative sign n) (one_le_pow₀ (by norm_num)))
  induction n with
  | zero => rw [pow_zero,zero]
  | succ n ih =>
    rw [pow_succ',remove p n]
    exact le_add_of_nonneg_of_le (nonnegative rest _) (mul_le_mul_of_nonneg_left ih pos)

theorem other_sign (en : Even n) (sign : ∀ x ∈ L,x ≤ 0) : Lower L n := by
  have ok : ∀ x ∈ L.map Neg.neg,0 ≤ x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact neg_nonneg.mpr (sign a ha)
  obtain ⟨pos,all⟩ := one_sign ok n
  rw [negate,en.neg_pow,one_pow,one_mul] at pos all
  refine ⟨pos,fun x hx => ?_⟩
  have h := all (-x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rwa [en.neg_pow,List.length_map] at h

/-- If two entries have opposite signs, deleting the one of smaller
absolute value can increase the even coefficient by at most a factor
of two. -/
theorem deletion (p : L.Perm (a::S)) (q : L.Perm (b::T)) (opp : a*b ≤ 0)
    (ab : |b| ≤ |a|) (h : 0 ≤ hom S n) (g : 0 ≤ hom T n) :
    hom T n ≤ 2*hom L n := by
  cases n with
  | zero => rw [zero,zero];norm_num
  | succ n =>
    have x := remove p n
    have y := remove q n
    rcases le_or_gt 0 (b*hom L n) with good|bad
    · linarith only [y,g,good]
    have ok : 0 ≤ a*hom L n := by
      by_contra! ne
      have v := mul_pos_of_neg_of_neg ne bad
      rw [mul_mul_mul_comm] at v
      exact v.not_ge (mul_nonpos_of_nonpos_of_nonneg opp (mul_self_nonneg _))
    have size : |b*hom L n| ≤ |a*hom L n| := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right ab (abs_nonneg _)
    rw [abs_of_neg bad,abs_of_nonneg ok] at size
    linarith only [x,y,h,size]

theorem retain (en : Even n) (p : L.Perm (a::S)) (q : L.Perm (b::T))
    (opp : a*b ≤ 0) (ne : a ≠ b) (ab : |b| ≤ |a|)
    (h : Lower S n) (g : Lower T n) : Lower L n := by
  have step' := deletion p q opp ab h.1 g.1
  have mem : a ∈ T := by
    have t : a ∈ b::T := q.mem_iff.mp (p.mem_iff.mpr (by simp))
    exact (List.mem_cons.mp t).resolve_left ne
  have sz : 1 ≤ T.length := List.length_pos_of_mem mem
  have len : L.length-1=T.length-1+1 := by
    have e := q.length_eq
    rw [List.length_cons] at e
    omega
  refine ⟨by linarith only [step',g.1],?_⟩
  intro x hx
  have le : x^n ≤ (2:R)^(T.length-1)*hom T n := by
    rcases List.mem_cons.mp (q.mem_iff.mp hx) with rfl|inT
    · apply le_trans _ (g.2 _ mem)
      rw [←en.pow_abs x,←en.pow_abs a]
      exact pow_le_pow_left₀ (abs_nonneg _) ab _
    exact g.2 _ inT
  apply le.trans
  rw [len,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left step' (by positivity)

/-- Nonnegativity and a uniform lower bound for each entry. -/
theorem even_lower (en : Even n) (L : List R) : Lower L n := by
  suffices h : ∀ m : ℕ,∀ T : List R,T.length=m → Lower T n from h _ L rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L size
    by_cases pos : ∀ x ∈ L,0 ≤ x
    · exact one_sign pos n
    by_cases neg : ∀ x ∈ L,x ≤ 0
    · exact other_sign en neg
    push Not at pos neg
    obtain ⟨a,ha,an⟩ := pos
    obtain ⟨b,hb,bp⟩ := neg
    have p := List.perm_cons_erase ha
    have q := List.perm_cons_erase hb
    have rec_lower {x : R} {T : List R} (r : L.Perm (x::T)) : Lower T n := by
      have h := r.length_eq
      rw [List.length_cons] at h
      exact ih T.length (by omega) T rfl
    have ne := an.trans bp
    rcases le_total |b| |a| with ab|ba
    · exact retain en p q (mul_nonpos_of_nonpos_of_nonneg an.le bp.le) ne.ne ab
        (rec_lower p) (rec_lower q)
    exact retain en q p (mul_nonpos_of_nonneg_of_nonpos bp.le an.le) ne.ne' ba
      (rec_lower q) (rec_lower p)

/-- The constant depends only on the number of variables. -/
theorem even_bound (en : Even n) (hx : x ∈ L) :
    |x|^n ≤ (2:R)^(L.length-1)*hom L n := by
  rw [en.pow_abs]
  exact (even_lower en L).2 _ hx

theorem even_pos (en : Even n) (hx : x ∈ L) (nz : x ≠ 0) : 0 < hom L n :=
  pos_of_mul_pos_right ((pow_pos (abs_pos.mpr nz) _).trans_le (even_bound en hx))
    (by positivity)

/-- A bound in terms of any common bound M for the absolute entries. -/
theorem upper {M : R} (mp : 0 ≤ M) (h : ∀ x ∈ L,|x| ≤ M) (n : ℕ) :
    |hom L n| ≤ ((L.length:R)*M)^n := by
  induction n generalizing L with
  | zero => rw [zero,abs_one,pow_zero]
  | succ n ih =>
    induction L with
    | nil => rw [nil,abs_zero];positivity
    | cons a L sub =>
      have ah := h a (by simp)
      have rest : ∀ x ∈ L,|x| ≤ M := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have bound := ih h
      rw [List.length_cons,Nat.cast_add,Nat.cast_one] at bound
      rw [step,List.length_cons,Nat.cast_add,Nat.cast_one]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      apply (add_le_add (sub rest) (mul_le_mul ah bound (abs_nonneg _) mp)).trans
      have le : (L.length:R)*M ≤ (L.length+1:R)*M :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) mp
      rw [pow_succ',pow_succ' _ n]
      have raised := pow_le_pow_left₀ (by positivity) le n
      exact (add_le_add_left (mul_le_mul_of_nonneg_left raised
        (show 0 ≤ (L.length:R)*M by positivity)) _).trans_eq (by ring)

end GoldbachCircleToolkit.CompleteHomogeneousBounds
