import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A multiplicative height bound for a monomial congruence

Consider nonzero integers x, a with

    a u ≡ xⁿ f (mod e),     |x|ᵐ |a| ≤ H,     n ≤ m.

Assume that the only integer l with |l| ≤ 2 H² and e dividing l f is
zero. No unit assumption is made on u or f. If any solutions exist,
`classify` finds one solution (g, c) generating all of them as
(g t, c tⁿ). The only restriction on the nonzero integer t is the
height inequality. The bound in `image_count` also applies to the
image of any statistic of the two variables.

For n < m and a general order threshold L, `order_bound` counts the
solutions by splitting the abscissas into dyadic intervals and using
integer spacing on the intervals where proportionality may fail.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

open Finset

namespace GoldbachCircleToolkit.MonomialCongruence

open scoped Classical
variable {x y u a b c e f : ℤ} {n m H : ℕ}

theorem decompose (nx : x ≠ 0) (y : ℤ) :
    ∃ g r s : ℤ,g ≠ 0 ∧ x=g*r ∧ y=g*s ∧ IsCoprime r s := by
  have pos := Int.gcd_pos_of_ne_zero_left y nx
  refine ⟨(x.gcd y : ℤ),x/(x.gcd y : ℤ),y/(x.gcd y : ℤ),by positivity,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)).symm,
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)).symm,?_⟩
  exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd pos)

/-- Integers in a multiplicative window solving the same modular
power equation. The multiplier of the second variable can be a
zero divisor modulo the modulus. -/
def admissible (e f u : ℤ) (n m H : ℕ) (x a : ℤ) :=
  x ≠ 0 ∧ a ≠ 0 ∧ x.natAbs^m*a.natAbs ≤ H ∧ a*u ≡ x^n*f [ZMOD e]

theorem size (nm : n ≤ m) (h : admissible e f u n m H x a) :
    x.natAbs^n ≤ H ∧ a.natAbs ≤ H := by
  have xp : 1 ≤ x.natAbs := Int.natAbs_pos.mpr h.1
  have ap : 1 ≤ a.natAbs := Int.natAbs_pos.mpr h.2.1
  exact ⟨((pow_le_pow_right₀ xp nm).trans (le_mul_of_one_le_right (Nat.zero_le _) ap)).trans h.2.2.1,
    (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ xp)).trans h.2.2.1⟩

theorem determinant (nm : n ≤ m) (order : ∀ l : ℤ,l.natAbs ≤ 2*H^2 → e ∣ l*f → l=0)
    (h : admissible e f u n m H x a) (k : admissible e f u n m H y b) :
    x^n*b=y^n*a := by
  obtain ⟨sx,sa⟩ := size nm h
  obtain ⟨sy,sb⟩ := size nm k
  apply sub_eq_zero.mp
  apply order
  · apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,two_mul,sq]
    exact Nat.add_le_add (Nat.mul_le_mul sx sb) (Nat.mul_le_mul sy sa)
  have eq := (h.2.2.2.mul_left b).sub (k.2.2.2.mul_left a)
  rw [Int.modEq_iff_dvd,show b*(a*u)-a*(b*u)=0 by ring,sub_zero] at eq
  exact eq.trans (dvd_of_eq (by ring))

theorem split_solution (nm : n ≤ m)
    (order : ∀ l : ℤ,l.natAbs ≤ 2*H^2 → e ∣ l*f → l=0)
    (left : admissible e f u n m H x a) (right : admissible e f u n m H y b) :
    ∃ g c r s : ℤ,g ≠ 0 ∧ c ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ IsCoprime r s ∧
      x=g*r ∧ y=g*s ∧ a=r^n*c ∧ b=s^n*c := by
  obtain ⟨g,r,s,ng,xr,ys,cop⟩ := decompose left.1 y
  have nr : r ≠ 0 := right_ne_zero_of_mul (xr ▸ left.1)
  have ns : s ≠ 0 := right_ne_zero_of_mul (ys ▸ right.1)
  have det := determinant nm order left right
  rw [xr,ys,mul_pow,mul_pow,mul_assoc,mul_assoc] at det
  have eq := mul_left_cancel₀ (pow_ne_zero n ng) det
  obtain ⟨c,ac⟩ := (cop.pow : IsCoprime (r^n) (s^n)).dvd_of_dvd_mul_left
    (show r^n ∣ s^n*a from ⟨b,eq.symm⟩)
  have nc := right_ne_zero_of_mul (ac ▸ left.2.1 : r^n*c ≠ 0)
  refine ⟨g,c,r,s,ng,nc,nr,ns,cop,xr,ys,ac,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n nr)
  rw [eq,ac]
  ring

theorem stretch_condition {g r : ℤ} (xr : x=g*r) (ac : a=r^n*c) :
    a*u ≡ x^n*f [ZMOD e] ↔ e ∣ r^n*(g^n*f-c*u) := by
  rw [Int.modEq_iff_dvd,xr,ac,mul_pow]
  rw [show g^n*r^n*f-r^n*c*u=r^n*(g^n*f-c*u) by ring]

theorem strip_both {r s : ℤ} (cop : IsCoprime r s)
    (l : e ∣ r^n*x) (h : e ∣ s^n*x) : e ∣ x := by
  obtain ⟨i,j,eq⟩ := (cop.pow : IsCoprime (r^n) (s^n))
  have join := dvd_add (dvd_mul_of_dvd_right l i) (dvd_mul_of_dvd_right h j)
  refine join.trans (dvd_of_eq ?_)
  linear_combination x*eq

theorem product_height (g r c : ℤ) (m n : ℕ) :
    (g*r).natAbs^m*(r^n*c).natAbs =
      r.natAbs^(m+n)*(g.natAbs^m*c.natAbs) := by
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,mul_pow,pow_add]
  ring

theorem primitive_pair (nm : n ≤ m)
    (order : ∀ l : ℤ,l.natAbs ≤ 2*H^2 → e ∣ l*f → l=0)
    (left : admissible e f u n m H x a) (right : admissible e f u n m H y b) :
    ∃ g c : ℤ,admissible e f u n m H g c ∧ g ∣ x ∧ g ∣ y := by
  obtain ⟨g,c,r,s,ng,nc,nr,_,cop,xr,ys,ac,bc⟩ := split_solution nm order left right
  refine ⟨g,c,⟨ng,nc,?_,?_⟩,⟨r,xr⟩,⟨s,ys⟩⟩
  · have h := left.2.2.1
    rw [xr,ac,product_height] at h
    exact (le_mul_of_one_le_left (Nat.zero_le _)
      (one_le_pow₀ (Int.natAbs_pos.mpr nr))).trans h
  exact Int.modEq_iff_dvd.mpr (strip_both cop
    ((stretch_condition xr ac).mp left.2.2.2) ((stretch_condition ys bc).mp right.2.2.2))

/-- Without invertibility assumptions, every nonempty solution set is
a single family of the form (g t, c tⁿ) cut off by the height bound. -/
theorem classify (nm : n ≤ m)
    (order : ∀ l : ℤ,l.natAbs ≤ 2*H^2 → e ∣ l*f → l=0)
    (nonempty : ∃ x a,admissible e f u n m H x a) :
    ∃ g c,admissible e f u n m H g c ∧ ∀ x a : ℤ,
      admissible e f u n m H x a ↔ ∃ t : ℤ,t ≠ 0 ∧ x=g*t ∧ a=t^n*c ∧
        t.natAbs^(m+n)*(g.natAbs^m*c.natAbs) ≤ H := by
  have init : ∃ d : ℕ,∃ x a,admissible e f u n m H x a ∧ x.natAbs=d := by
    obtain ⟨x,a,h⟩ := nonempty
    exact ⟨_,x,a,h,rfl⟩
  obtain ⟨g,c,hg,hmin⟩ := Nat.find_spec init
  refine ⟨g,c,hg,?_⟩
  intro x a
  constructor
  · intro ok
    obtain ⟨b,w,hit,bg,bx⟩ := primitive_pair nm order hg ok
    have le : g.natAbs ≤ b.natAbs := hmin.le.trans (Nat.find_min' init ⟨b,w,hit,rfl⟩)
    have div : g ∣ x := by
      have eq := le.antisymm (Nat.le_of_dvd (Int.natAbs_pos.mpr hg.1) (Int.natAbs_dvd_natAbs.mpr bg))
      rw [←Int.natAbs_dvd_natAbs,eq]
      exact Int.natAbs_dvd_natAbs.mpr bx
    obtain ⟨t,xt⟩ := div
    have ac : a=t^n*c := by
      apply mul_left_cancel₀ (pow_ne_zero n hg.1)
      rw [determinant nm order hg ok,xt,mul_pow,mul_assoc]
    refine ⟨t,right_ne_zero_of_mul (xt ▸ ok.1),xt,ac,?_⟩
    rw [←product_height,←xt,←ac]
    exact ok.2.2.1
  rintro ⟨t,nt,rfl,rfl,small⟩
  refine ⟨mul_ne_zero hg.1 nt,mul_ne_zero (pow_ne_zero n nt) hg.2.1,?_,?_⟩
  · rwa [product_height]
  exact (stretch_condition (g:=g) (r:=t) (c:=c) rfl rfl).mpr
    (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hg.2.2.2) _)

/-- Any statistic evaluated on the solutions takes at most 2R values
when R is an upper bound for the (m+n)-th root of H. -/
theorem image_count {R : ℕ} (nm : n ≤ m)
    (order : ∀ l : ℤ,l.natAbs ≤ 2*H^2 → e ∣ l*f → l=0)
    (root : ∀ t : ℕ,t^(m+n) ≤ H → t ≤ R)
    {α : Type*} {T : Finset α} (F : ℤ → ℤ → α)
    (cert : ∀ z ∈ T,∃ x a,admissible e f u n m H x a ∧ z=F x a) :
    T.card ≤ 2*R := by
  classical
  rcases T.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp
  obtain ⟨x,a,ok,_⟩ := cert z hz
  obtain ⟨g,c,good,all⟩ := classify nm order ⟨x,a,ok⟩
  let B := (Icc (-(R:ℤ)) (R:ℤ)).erase 0
  have size : B.card=2*R := by
    have mem : (0:ℤ) ∈ Icc (-(R:ℤ)) (R:ℤ) := mem_Icc.mpr (by omega)
    unfold B
    rw [card_erase_of_mem mem,Int.card_Icc]
    omega
  have inc : T ⊆ B.image (fun t => F (g*t) (t^n*c)) := by
    intro w hw
    obtain ⟨x,a,h,rfl⟩ := cert w hw
    obtain ⟨t,nt,rfl,rfl,lim⟩ := (all x a).mp h
    have pos : 1 ≤ g.natAbs^m*c.natAbs := Nat.mul_pos
      (pow_pos (Int.natAbs_pos.mpr good.1) _) (Int.natAbs_pos.mpr good.2.1)
    have le := root _ ((le_mul_of_one_le_right (Nat.zero_le _) pos).trans lim)
    exact mem_image.mpr ⟨t,mem_erase.mpr ⟨nt,mem_Icc.mpr (by omega)⟩,rfl⟩
  exact ((card_le_card inc).trans card_image_le).trans_eq size

variable {S : Finset ℤ} {M L R : ℕ} {α : Type*} {I : Finset α} {X A : α → ℤ}

/-- Take a common divisor before taking powers. This gives a Bézout
certificate simultaneously for every divisibility test on the powers. -/
theorem common (ne : S.Nonempty) (nz : ∀ x ∈ S,x ≠ 0) (n : ℕ) :
    ∃ g : ℤ,g ≠ 0 ∧ (∀ x ∈ S,g ∣ x) ∧
      ∀ a b : ℤ,(∀ x ∈ S,a ∣ x^n*b) → a ∣ g^n*b := by
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert x S hx ih =>
    have nx := nz x (mem_insert_self ..)
    rcases S.eq_empty_or_nonempty with h|more
    · subst S
      refine ⟨x,nx,by simp,?_⟩
      exact fun a b div => div x (mem_insert_self ..)
    obtain ⟨y,_,dy,rule⟩ := ih more (fun z hz => nz z (mem_insert_of_mem hz))
    obtain ⟨g,r,s,gn,xr,ys,cop⟩ := decompose nx y
    refine ⟨g,gn,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|old
      · exact ⟨r,xr⟩
      exact dvd_trans (show g ∣ y from ⟨s,ys⟩) (dy z old)
    intro a b div
    have l := div x (mem_insert_self ..)
    have h := rule a b (fun z hz => div z (mem_insert_of_mem hz))
    obtain ⟨i,j,eq⟩ := (cop.pow : IsCoprime (r^n) (s^n))
    have join := dvd_add (dvd_mul_of_dvd_right l i) (dvd_mul_of_dvd_right h j)
    refine join.trans (dvd_of_eq ?_)
    rw [xr,ys,mul_pow,mul_pow]
    linear_combination g^n*b*eq

/-- Bound the primitive abscissa on a line of constant slope. -/
theorem compressed (ng : e ≠ 0) (nc : c ≠ 0) (hx : e ∣ x)
    (l : x.natAbs^m*c.natAbs ≤ H) (d : x^n ∣ e^n*c) :
    (x/e).natAbs^(m+n) ≤ H := by
  let t := x/e
  have eq : x=e*t := (Int.mul_ediv_cancel' hx).symm
  rw [eq,mul_pow,Int.mul_dvd_mul_iff_left (pow_ne_zero n ng)] at d
  have h : t.natAbs^n ≤ c.natAbs := by
    rw [←Int.natAbs_pow]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr nc) (Int.natAbs_dvd_natAbs.mpr d)
  have le : t.natAbs ≤ x.natAbs := by
    rw [eq,Int.natAbs_mul]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Int.natAbs_pos.mpr ng)
  rw [pow_add]
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left le m) h).trans l

/-- Distinct abscissas on a line of constant a / xⁿ. -/
theorem line_count {R : ℕ} (root : ∀ t : ℕ,t^(m+n) ≤ H → t ≤ R)
    (nz : ∀ x ∈ S,x ≠ 0)
    (good : ∀ x ∈ S,∃ c : ℤ,c ≠ 0 ∧ x.natAbs^m*c.natAbs ≤ H ∧
      ∀ y ∈ S,x^n ∣ y^n*c) : S.card ≤ 2*R := by
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨g,ng,d,rule⟩ := common ne nz n
  let T := (Icc (-(R:ℤ)) (R:ℤ)).erase 0
  have size : T.card=2*R := by
    have mem : (0:ℤ) ∈ Icc (-(R:ℤ)) (R:ℤ) := mem_Icc.mpr (by omega)
    unfold T
    rw [card_erase_of_mem mem,Int.card_Icc]
    omega
  rw [←size]
  apply card_le_card_of_injOn (fun x : ℤ => x/g)
  · intro x hx
    obtain ⟨c,nc,h,b⟩ := good x hx
    have le := root _ (compressed ng nc (d x hx) h (rule _ _ b))
    change x/g ∈ T
    refine mem_erase.mpr ⟨?_,mem_Icc.mpr (by omega)⟩
    intro zero
    have eq := Int.mul_ediv_cancel' (d x hx)
    rw [zero,mul_zero] at eq
    exact nz x hx eq.symm
  intro x hx y hy eq
  exact (Int.mul_ediv_cancel' (d x hx)).symm.trans
    ((congrArg (g*·) eq).trans (Int.mul_ediv_cancel' (d y hy)))

theorem interval_packing (Z : Finset ℤ) (R L : ℕ)
    (size : ∀ a ∈ Z,a.natAbs ≤ R)
    (gap : ∀ a ∈ Z,∀ b ∈ Z,(a-b).natAbs ≤ L → a = b) :
    Z.card*L ≤ 2*R+L := by
  let A := Z ×ˢ (Icc 1 L)
  let W := Icc (1-(R:ℤ)) ((R:ℤ)+L)
  have into : ∀ x ∈ A,x.1+(x.2:ℤ) ∈ W := by
    rintro ⟨a,i⟩ h
    obtain ⟨ha,hi⟩ := mem_product.mp h
    have lim := size a ha
    obtain ⟨il,iu⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    change 1-(R:ℤ) ≤ a+i ∧ a+(i:ℤ) ≤ (R:ℤ)+L
    omega
  have count : A.card ≤ W.card := by
    refine card_le_card_of_injOn (fun x : ℤ × ℕ => x.1+(x.2:ℤ)) (fun x hx => into x hx) ?_
    rintro ⟨a,i⟩ ha ⟨b,j⟩ hb eq
    obtain ⟨aa,ai⟩ := mem_product.mp ha
    obtain ⟨bb,bj⟩ := mem_product.mp hb
    obtain ⟨il,iu⟩ := mem_Icc.mp ai
    obtain ⟨jl,ju⟩ := mem_Icc.mp bj
    change a+(i:ℤ) = b+(j:ℤ) at eq
    have same := gap a aa b bb (by omega)
    exact Prod.ext same (show i=j by omega)
  rw [show A.card = Z.card*L by simp [A],show W.card = 2*R+L by
    unfold W;rw [Int.card_Icc];omega] at count
  exact count

/-- The determinant can be nonzero, but its size must then exceed L. -/
theorem separated_det (order : ∀ l : ℤ,l.natAbs ≤ L → e ∣ l*f → l=0)
    (h : admissible e f u n m H x a) (k : admissible e f u n m H y b)
    (small : (x^n*b-y^n*a).natAbs ≤ L) : x^n*b=y^n*a := by
  apply sub_eq_zero.mp
  apply order _ small
  have eq := (h.2.2.2.mul_left b).sub (k.2.2.2.mul_left a)
  rw [Int.modEq_iff_dvd,show b*(a*u)-a*(b*u)=0 by ring,sub_zero] at eq
  exact eq.trans (dvd_of_eq (by ring))

theorem band_product (nm : n < m) (mp : 0 < M)
    (h : admissible e f u n m H x a) (lo : M ≤ x.natAbs) (hi : y.natAbs ≤ 2*M) :
    M*(y^n*a).natAbs ≤ 2^n*H := by
  rw [Int.natAbs_mul,Int.natAbs_pow]
  have part : M^n*M ≤ x.natAbs^m := by
    rw [←pow_succ]
    exact (Nat.pow_le_pow_left lo _).trans (Nat.pow_le_pow_right (mp.trans_le lo) nm)
  calc
    _ ≤ M*((2*M)^n*a.natAbs) := by gcongr
    _ = 2^n*(M^n*M*a.natAbs) := by rw [mul_pow];ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ part).trans h.2.2.1)

theorem band_equal (nm : n < m) (mp : 0 < M) (wide : 2*(2^n*H) ≤ M*L)
    (order : ∀ l : ℤ,l.natAbs ≤ L → e ∣ l*f → l=0)
    (h : admissible e f u n m H x a) (k : admissible e f u n m H y b)
    (hx : M ≤ x.natAbs ∧ x.natAbs ≤ 2*M) (hy : M ≤ y.natAbs ∧ y.natAbs ≤ 2*M) :
    x^n*b=y^n*a := by
  apply separated_det order h k
  apply le_of_mul_le_mul_left _ mp
  apply (Nat.mul_le_mul_left M (Int.natAbs_sub_le ..)).trans
  rw [mul_add]
  exact (Nat.add_le_add (band_product nm mp k hy.1 hx.2)
    (band_product nm mp h hx.1 hy.2)).trans ((two_mul _).symm.le.trans wide)

/-- Spacing at one fixed abscissa in a band. -/
theorem fixed_column (nm : n < m) (mp : 0 < M)
    (order : ∀ l : ℤ,l.natAbs ≤ L → e ∣ l*f → l=0)
    (test : ∀ i ∈ I,admissible e f u n m H x (A i))
    (inj : Set.InjOn A ↑I) (hx : M ≤ x.natAbs ∧ x.natAbs ≤ 2*M) :
    I.card*L*M ≤ 2*(2^n*H)+L*M := by
  let Z := I.image fun i => x^n*A i
  have xn : x ≠ 0 := Int.natAbs_pos.mp (mp.trans_le hx.1)
  have eq : Z.card=I.card := card_image_of_injOn (by
    intro i hi j hj same
    exact inj hi hj (mul_left_cancel₀ (pow_ne_zero n xn) same))
  let D := 2^n*H/M
  have bound : ∀ z ∈ Z,z.natAbs ≤ D := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [show D=2^n*H/M by rfl,Nat.le_div_iff_mul_le mp,mul_comm]
    exact band_product nm mp (test i hi) hx.1 hx.2
  have diff : ∀ z ∈ Z,∀ w ∈ Z,(z-w).natAbs ≤ L → z=w := by
    intro z hz w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    exact separated_det order (test j hj) (test i hi)
  have pack := interval_packing Z D L bound diff
  rw [eq] at pack
  apply (Nat.mul_le_mul_right M pack).trans
  rw [add_mul,mul_assoc 2]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)) le_rfl

theorem narrow_columns (nm : n < m) (mp : 0 < M) (narrow : M*L ≤ 2*(2^n*H))
    (order : ∀ l : ℤ,l.natAbs ≤ L → e ∣ l*f → l=0)
    (test : ∀ i ∈ I,admissible e f u n m H (X i) (A i))
    (band : ∀ i ∈ I,M ≤ (X i).natAbs ∧ (X i).natAbs ≤ 2*M)
    (inj : ∀ i ∈ I,∀ j ∈ I,X i=X j → A i=A j → i=j) :
    I.card*L ≤ 20*(2^n*H) := by
  let U := I.image X
  have size : U.card ≤ 5*M := by
    have inc : U ⊆ Icc (-((2*M:ℕ):ℤ)) ((2*M:ℕ):ℤ) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have z := (band i hi).2
      exact mem_Icc.mpr (by omega)
    apply (card_le_card inc).trans
    rw [Int.card_Icc]
    omega
  have per (x) (hx : x ∈ U) : (I.filter fun i => X i=x).card*L*M ≤ 4*(2^n*H) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply (fixed_column (u:=u) (A:=A) nm mp order ?_ ?_ (band i hi)).trans
    · linarith only [narrow]
    · intro j hj
      rw [←(mem_filter.mp hj).2]
      exact test j (mem_filter.mp hj).1
    intro j hj k hk same
    obtain ⟨mj,eqj⟩ := mem_filter.mp hj
    obtain ⟨mk,eqk⟩ := mem_filter.mp hk
    exact inj j mj k mk (eqj.trans eqk.symm) same
  have price := sum_le_sum per
  rw [←sum_mul,←sum_mul,sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun i hi => mem_image_of_mem X hi),sum_const,smul_eq_mul] at price
  apply le_of_mul_le_mul_right _ mp
  exact price.trans ((Nat.mul_le_mul_right _ size).trans_eq (by ring))

theorem band_count (nm : n < m) (mp : 0 < M)
    (order : ∀ l : ℤ,l.natAbs ≤ L → e ∣ l*f → l=0)
    (root : ∀ t : ℕ,t^(m+n) ≤ H → t ≤ R)
    (test : ∀ i ∈ I,admissible e f u n m H (X i) (A i))
    (band : ∀ i ∈ I,M ≤ (X i).natAbs ∧ (X i).natAbs ≤ 2*M)
    (inj : ∀ i ∈ I,∀ j ∈ I,X i=X j → A i=A j → i=j) :
    I.card*L ≤ 2*R*L+20*(2^n*H) := by
  rcases le_total (M*L) (2*(2^n*H)) with narrow|wide
  · exact (narrow_columns nm mp narrow order test band inj).trans (Nat.le_add_left ..)
  have line (i) (hi : i ∈ I) (j) (hj : j ∈ I) :=
    band_equal nm mp wide order (test i hi) (test j hj) (band i hi) (band j hj)
  have unique : Set.InjOn X ↑I := by
    intro i hi j hj eq
    have both := line i hi j hj
    rw [←eq] at both
    exact inj i hi j hj eq (mul_left_cancel₀ (pow_ne_zero n (test i hi).1) both.symm)
  rw [←card_image_of_injOn unique]
  apply le_trans _ (Nat.le_add_right ..)
  apply Nat.mul_le_mul_right L
  apply line_count root
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (test i hi).1
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨A i,(test i hi).2.1,(test i hi).2.2.1,?_⟩
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [←line i hi j hj]
  exact dvd_mul_right ..

theorem log_cover {K : ℕ} {g : α → ℕ} (pos : ∀ i ∈ I,0 < g i)
    (cap : ∀ i ∈ I,g i ≤ H)
    (local' : ∀ M : ℕ,0 < M → ∀ T ⊆ I,(∀ i ∈ T,M ≤ g i ∧ g i ≤ 2*M) → T.card*L ≤ K) :
    I.card*L ≤ (Nat.log 2 H+1)*K := by
  let Z := range (Nat.log 2 H+1)
  let f (i : α) := Nat.log 2 (g i)
  have inc (i) (hi : i ∈ I) : f i ∈ Z :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (cap i hi)))
  have per (k) (_ : k ∈ Z) : (I.filter fun i => f i=k).card*L ≤ K := by
    apply local' (2^k) (by positivity) _ (filter_subset ..)
    intro i hi
    obtain ⟨mem,rfl⟩ := mem_filter.mp hi
    refine ⟨Nat.pow_log_le_self 2 (pos i mem).ne',?_⟩
    have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g i)
    rw [pow_succ,mul_comm] at up
    exact up.le
  have total := sum_le_sum per
  rw [←sum_mul,sum_card_fiberwise_eq_card_filter,filter_true_of_mem inc,
    sum_const,smul_eq_mul,show Z.card=Nat.log 2 H+1 from card_range _] at total
  exact total

/-- A quantitative form of image_count. It applies at every positive
order threshold, with two terms for the line and the separated columns. -/
theorem order_bound (nm : n < m) (order : ∀ l : ℤ,l.natAbs ≤ L → e ∣ l*f → l=0)
    (root : ∀ t : ℕ,t^(m+n) ≤ H → t ≤ R)
    (F : ℤ → ℤ → α)
    (test : ∀ i ∈ I,∃ x a,admissible e f u n m H x a ∧ i=F x a) :
    I.card*L ≤ (Nat.log 2 H+1)*(2*R*L+20*(2^n*H)) := by
  choose! X A ok val using test
  have pos (i) (hi : i ∈ I) := Int.natAbs_pos.mpr (ok i hi).1
  have cap (i) (hi : i ∈ I) : (X i).natAbs ≤ H := by
    have bound : 0 < m := Nat.zero_lt_of_lt nm
    have h := ok i hi
    exact (Nat.le_self_pow bound.ne' _).trans
      ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h.2.1)).trans h.2.2.1)
  apply log_cover (g:=fun i => (X i).natAbs) pos cap
  intro M mp T inc band
  apply band_count nm mp order root (fun i hi => ok i (inc hi)) band
  intro i hi j hj x a
  rw [val i (inc hi),val j (inc hj),x,a]

end GoldbachCircleToolkit.MonomialCongruence
