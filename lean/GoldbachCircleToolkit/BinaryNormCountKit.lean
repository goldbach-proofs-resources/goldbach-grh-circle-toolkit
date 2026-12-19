import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for integral binary quadratic equations

Count finite sets of solutions of x² − c y² = n by congruence classes
and the size of a coordinate. No primality or squarefreeness assumption
on either coefficient is required. The final theorems also allow mixed
and affine terms.

Original contribution by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.BinaryNormCount

open Finset
open scoped Classical

abbrev Point := ℤ × ℤ

variable {a b c d e f x y m n r : ℤ} {k H : ℕ} {p q s : Point} {I : Finset Point}

def form (c : ℤ) (p : Point) := p.1 ^ 2 - c * p.2 ^ 2

def wedge (p q : Point) := p.1 * q.2 - p.2 * q.1

def dot (c : ℤ) (p q : Point) := p.1 * q.1 - c * p.2 * q.2

def magnitude (p : Point) := max p.1.natAbs p.2.natAbs

/-! ## A single divisor for each solution -/

private theorem combine_roots {a b : ℤ} (cop : IsCoprime a b)
    (l : a ∣ x ^ 2 - c) (h : b ∣ y ^ 2 - c) : ∃ r : ℤ, a * b ∣ r ^ 2 - c := by
  obtain ⟨u,v,w⟩ := cop
  let z := (y - x) * u * a + x
  have hx : a ∣ z - x := ⟨(y-x)*u, by unfold z; ring⟩
  have hy : b ∣ z - y := ⟨(x-y)*v, by unfold z; linear_combination (y-x)*w⟩
  refine ⟨z,IsCoprime.mul_dvd ⟨u,v,w⟩ ?_ ?_⟩
  · convert dvd_add (dvd_mul_of_dvd_left hx (z+x)) l using 1
    ring
  convert dvd_add (dvd_mul_of_dvd_left hy (z+y)) h using 1
  ring

private theorem root_from_point (eq : form c p = n) (dv : m ∣ n)
    (cop : IsCoprime m p.2) : ∃ r : ℤ, m ∣ r ^ 2 - c := by
  obtain ⟨u,v,w⟩ := cop
  refine ⟨v*p.1,?_⟩
  have h := dvd_mul_of_dvd_left (eq.symm ▸ dv : m ∣ form c p) (v^2)
  convert dvd_sub h (dvd_mul_right m (u*c*(v*p.2+1))) using 1
  unfold form
  linear_combination c*(v*p.2+1)*w

private theorem local_roots (ok : ∀ p ∈ I, form c p = n)
    (free : ∀ l : ℕ, l.Prime → (l:ℤ) ∣ n → ∃ p ∈ I, ¬(l:ℤ) ∣ p.2)
    (nz : n ≠ 0) (a : ℕ) (dv : (a:ℤ) ∣ n) : ∃ r : ℤ, (a:ℤ) ∣ r ^ 2 - c := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | zero => exact (nz (zero_dvd_iff.mp (by simpa using dv))).elim
  | one => exact ⟨0, by simp⟩
  | prime_pow l k prime pos =>
    have divides : (l:ℤ) ∣ n :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self l pos.ne')) dv
    obtain ⟨p,hp,h⟩ := free l prime divides
    have cop := (prime.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr h)).pow_left k
    apply root_from_point (ok p hp) dv
    rw [Int.isCoprime_iff_gcd_eq_one]
    change (l^k:ℕ).gcd p.2.natAbs = 1
    exact cop
  | coprime a b _ _ cop ha hb =>
    rw [Nat.cast_mul] at dv ⊢
    obtain ⟨x,hx⟩ := ha (dvd_trans (dvd_mul_right ..) dv)
    obtain ⟨y,hy⟩ := hb (dvd_trans (dvd_mul_left ..) dv)
    exact combine_roots cop.isCoprime hx hy

private theorem replace_factor (h : n ∣ x*y) (e : n.gcd x = n.gcd a) : n ∣ a*y := by
  have d : n ∣ (n.gcd x:ℤ)*y := by
    rw [Int.gcd_eq_gcd_ab,add_mul,mul_right_comm x]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_of_dvd_left h _)
  rw [e] at d
  exact dvd_trans d (mul_dvd_mul_right (Int.gcd_dvd_right n a) y)

private theorem split_mod (hp : form c p = n) (hr : n ∣ r ^ 2 - c) :
    n ∣ (p.1-r*p.2)*(p.1+r*p.2) := by
  convert dvd_sub (dvd_refl n) (dvd_mul_of_dvd_left hr (p.2^2)) using 1
  rw [←hp]
  unfold form
  ring

private theorem same_divisor (hr : n ∣ r ^ 2 - c)
    (hp : form c p = n) (hq : form c q = n)
    (eq : n.gcd (p.1-r*p.2) = n.gcd (q.1-r*q.2)) :
    n ∣ 2 * dot c p q := by
  have a := replace_factor (split_mod hp hr) eq
  have b := replace_factor (split_mod hq hr) eq.symm
  convert dvd_add (dvd_add a b) (dvd_mul_of_dvd_left hr (2*p.2*q.2)) using 1
  unfold dot
  ring

private def scaleDown (l : ℤ) (p : Point) : Point := (p.1/l,p.2/l)

private theorem both_dvd (hp : form c p = n) {l : ℕ} (prime : l.Prime)
    (dv : (l:ℤ) ∣ n) (dy : (l:ℤ) ∣ p.2) :
    (l:ℤ) * (scaleDown l p).1 = p.1 ∧ (l:ℤ) * (scaleDown l p).2 = p.2 := by
  have power : (l:ℤ) ∣ p.1 ^ 2 := by
    have d := dvd_add dv (dvd_mul_of_dvd_right (dvd_pow dy (by decide : 2 ≠ 0)) c)
    rw [←hp,form,sub_add_cancel] at d
    exact d
  rw [Int.natCast_dvd,Int.natAbs_pow] at power
  exact ⟨Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (prime.dvd_of_dvd_pow power)),
    Int.mul_ediv_cancel' dy⟩

private theorem scale_dot (p q : Point) (l c : ℤ)
    (a : l * (scaleDown l p).1 = p.1 ∧ l * (scaleDown l p).2 = p.2)
    (b : l * (scaleDown l q).1 = q.1 ∧ l * (scaleDown l q).2 = q.2) :
    l^2 * dot c (scaleDown l p) (scaleDown l q) = dot c p q := by
  unfold dot
  conv => rhs; rw [←a.1,←a.2,←b.1,←b.2]
  ring

/-- Within each class, twice the polar form is divisible by n.
The classes are indexed by positive divisors of |n|. -/
theorem divisor_classes {n : ℤ} {I : Finset Point} (nz : n ≠ 0) (ok : ∀ p ∈ I, form c p = n) :
    ∃ f : Point → ℕ, (∀ p ∈ I, f p ∈ n.natAbs.divisors) ∧
      ∀ p ∈ I, ∀ q ∈ I, f p = f q → n ∣ 2 * dot c p q := by
  by_cases free : ∀ l : ℕ, l.Prime → (l:ℤ) ∣ n → ∃ p ∈ I, ¬(l:ℤ) ∣ p.2
  · obtain ⟨r,hr⟩ := local_roots ok free nz n.natAbs (Int.natAbs_dvd.mpr (dvd_refl _))
    refine ⟨fun p => n.gcd (p.1-r*p.2),?_,?_⟩
    · intro p _
      exact Nat.mem_divisors.mpr
        ⟨Int.natCast_dvd.mp (Int.gcd_dvd_left ..),Int.natAbs_ne_zero.mpr nz⟩
    exact fun p hp q hq => same_divisor (Int.natAbs_dvd.mp hr) (ok p hp) (ok q hq)
  push Not at free
  obtain ⟨l,prime,dv,all⟩ := free
  rcases I.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact ⟨fun _ => 1,by simp,by simp⟩
  let m := form c (scaleDown l a)
  have scale (p) (hp : p ∈ I) := both_dvd (ok p hp) prime dv (all p hp)
  have eq (p) (hp : p ∈ I) : (l:ℤ)^2 * form c (scaleDown l p) = n := by
    have h := scale_dot p p l c (scale p hp) (scale p hp)
    rw [←ok p hp]
    simpa only [form,sq,dot,←mul_assoc] using h
  have value : (l:ℤ)^2 * m = n := eq a ha
  have lp : 1 < (l:ℤ) := by exact_mod_cast prime.one_lt
  have mn : m ≠ 0 := right_ne_zero_of_mul (value.symm ▸ nz : (l:ℤ)^2*m ≠ 0)
  have good : ∀ q ∈ I.image (scaleDown l),form c q = m := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mul_left_cancel₀ (by positivity : (l:ℤ)^2 ≠ 0) ((eq _ hp).trans value.symm)
  obtain ⟨f,mem,price⟩ := divisor_classes mn good
  have sub := Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr nz)
    (Int.natAbs_dvd_natAbs.mpr (show m ∣ n from ⟨_,value.symm.trans (mul_comm ..)⟩))
  refine ⟨f ∘ scaleDown l,fun p hp => sub (mem _ (mem_image_of_mem _ hp)),?_⟩
  intro p hp q hq same
  have a := price _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ hq) same
  have b := mul_dvd_mul_left ((l:ℤ)^2) a
  rw [value,mul_left_comm,scale_dot p q _ _ (scale p hp) (scale q hq)] at b
  exact b
termination_by n.natAbs
decreasing_by
  have big := congrArg Int.natAbs value
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at big
  rw [←big]
  exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr mn) (one_lt_pow₀ prime.one_lt (by decide))

theorem norm_identity (hp : form c p=n) (hq : form c q=n) :
    dot c p q ^ 2=n^2+c*wedge p q ^ 2 := by
  have eq : dot c p q ^ 2-c*wedge p q ^ 2=form c p*form c q := by
    unfold dot wedge form
    ring
  rw [hp,hq] at eq
  linarith only [eq]

theorem recover (nz : n ≠ 0) (hp : form c p=n)
    (w : wedge p q=wedge p s) (h : dot c p q=dot c p s) : q=s := by
  have z : form c p ≠ 0 := hp.symm ▸ nz
  unfold wedge at w
  unfold dot at h
  apply Prod.ext
  · apply mul_left_cancel₀ z
    unfold form
    linear_combination p.1*h+c*p.2*w
  apply mul_left_cancel₀ z
  unfold form
  linear_combination p.2*h+p.1*w


def reverse (q : Point) : Point := (-q.1,-q.2)

private theorem collinear (cn : c ≠ 0) (nz : n ≠ 0)
    (hp : form c p = n) (hq : form c q = n) (same : dot c p q ^ 2 = n^2) :
    q = p ∨ q = reverse p := by
  have w : wedge p q = 0 := by
    have z : c * wedge p q ^ 2 = 0 := by linarith only [norm_identity hp hq,same]
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp z).resolve_left cn)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with h|h
  · refine Or.inl (recover nz hp ?_ ?_)
    · rw [w,wedge]; ring
    rw [h,←hp,dot,form]
    ring
  refine Or.inr (recover nz hp ?_ ?_)
  · rw [w,wedge,reverse]
    dsimp
    ring
  rw [h,←hp,dot,form,reverse]
  dsimp
  ring

/-! ## Positive definite forms -/

private theorem bounded_pair (neg : c < 0) (nz : n ≠ 0)
    (hp : form c p = n) (hq : form c q = n)
    (out : ¬(q = p ∨ q = reverse p)) {k₀ : ℤ} (mult : 2 * dot c p q = n * k₀) :
    -1 ≤ k₀ ∧ k₀ ≤ 1 := by
  have lt : dot c p q ^ 2 < n^2 := by
    apply lt_of_le_of_ne
    · rw [norm_identity hp hq]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg _))
    exact fun h => out (collinear neg.ne nz hp hq h)
  have h : (n:ℤ)^2*k₀^2 < n^2*4 := by
    rw [←mul_pow,←mult]
    linarith
  have u : k₀^2 < 4 := lt_of_mul_lt_mul_left h (sq_nonneg _)
  by_contra! bad
  rcases show k₀ ≤ -2 ∨ 2 ≤ k₀ by omega with l|r <;> nlinarith

private theorem orthogonal (nz : n ≠ 0) (hp : form c p = n) (hq : form c q = n)
    (hs : form c s = n) (orth : dot c p q = 0) :
    dot c p s ^ 2 + dot c q s ^ 2 = n^2 := by
  have gram : form c p * form c q * form c s + 2*dot c p q*dot c p s*dot c q s =
      form c s * dot c p q ^ 2 + form c p * dot c q s ^ 2 + form c q * dot c p s ^ 2 := by
    unfold form dot
    ring
  rw [hp,hq,hs,orth] at gram
  apply mul_left_cancel₀ nz
  linarith only [gram]

private theorem ortho_bound (neg : c < 0) (nz : n ≠ 0)
    (ok : ∀ p ∈ I, form c p = n)
    (cls : ∀ p ∈ I, ∀ q ∈ I, n ∣ 2 * dot c p q)
    (hp : p ∈ I) (hq : q ∈ I) (orth : dot c p q = 0) :
    I.card ≤ 4 := by
  have sub : I ⊆ {p,reverse p} ∪ {q,reverse q} := by
    intro s hs
    simp only [mem_union,mem_insert,mem_singleton]
    by_contra no
    obtain ⟨u,a⟩ := cls _ hp _ hs
    obtain ⟨v,b⟩ := cls _ hq _ hs
    have i := bounded_pair neg nz (ok p hp) (ok s hs) (fun h => no (.inl h)) a
    have j := bounded_pair neg nz (ok q hq) (ok s hs) (fun h => no (.inr h)) b
    have sum : u^2 + v^2 = 4 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      rw [mul_add,←mul_pow,←mul_pow,←a,←b]
      linarith only [orthogonal nz (ok p hp) (ok q hq) (ok s hs) orth]
    nlinarith [mul_nonneg (by linarith : 0 ≤ u+1) (by linarith : 0 ≤ 1-u),
      mul_nonneg (by linarith : 0 ≤ v+1) (by linarith : 0 ≤ 1-v)]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_le_two card_le_two))

private theorem determine_sign (e : x^2 = y^2) (s : decide (x<0) = decide (y<0)) :
    x = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  have l : x < 0 ↔ y < 0 := by simpa only [decide_eq_decide] using s
  omega

private theorem one_angle (neg : c < 0) (nz : n ≠ 0)
    (hp : form c p = n) (hq : form c q = n)
    (out : ¬(q = p ∨ q = reverse p)) (ne : dot c p q ≠ 0)
    (m : n ∣ 2 * dot c p q) : 4 * dot c p q ^ 2 = n^2 := by
  obtain ⟨k,m⟩ := m
  have b := bounded_pair neg nz hp hq out m
  have kn : k ≠ 0 := fun h => ne (by rw [h,mul_zero] at m; omega)
  rcases show k = -1 ∨ k = 1 by omega with h|h <;>
    rw [h] at m <;> nlinarith only [congrArg (fun i : ℤ => i^2) m]

private theorem no_right_angle (neg : c < 0) (nz : n ≠ 0)
    (ok : ∀ p ∈ I, form c p = n)
    (cls : ∀ p ∈ I, ∀ q ∈ I, n ∣ 2 * dot c p q)
    (nonorth : ∀ p ∈ I, ∀ q ∈ I, dot c p q ≠ 0) : I.card ≤ 6 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp
  let S := I \ {p,reverse p}
  have read (q) (h : q ∈ S) : form c q = n ∧ 4 * dot c p q ^ 2 = n^2 := by
    obtain ⟨m,o⟩ := mem_sdiff.mp h
    simp only [mem_insert,mem_singleton] at o
    exact ⟨ok q m,one_angle neg nz (ok p hp) (ok q m) o (nonorth p hp q m) (cls p hp q m)⟩
  let key (q : Point) := (decide (dot c p q < 0),decide (wedge p q < 0))
  have inj : Set.InjOn key (↑S : Set Point) := by
    intro q hq s hs same
    obtain ⟨eq,a⟩ := read q hq
    obtain ⟨es,b⟩ := read s hs
    have sq : dot c p q ^ 2 = dot c p s ^ 2 := by omega
    obtain ⟨d,w⟩ := Prod.mk.inj same
    refine recover nz (ok p hp) (determine_sign ?_ w) (determine_sign sq d)
    rw [norm_identity (ok p hp) eq,norm_identity (ok p hp) es] at sq
    exact mul_left_cancel₀ neg.ne (add_left_cancel sq)
  have count : S.card ≤ 4 := by
    rw [←card_image_of_injOn inj]
    apply le_trans (b:=((univ : Finset Bool) ×ˢ (univ : Finset Bool)).card)
    · exact card_le_card (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩)
    rw [card_product,card_univ,Fintype.card_bool]
  have partition := card_sdiff_add_card_inter I {p,reverse p}
  have small : (I ∩ {p,reverse p}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans card_le_two
  change (I \ {p,reverse p}).card ≤ 4 at count
  omega

/-- Six is sharp for a family with pairwise integral normalized polar form. -/
theorem six_per_class (neg : c < 0) (nz : n ≠ 0)
    (ok : ∀ p ∈ I, form c p = n)
    (cls : ∀ p ∈ I, ∀ q ∈ I, n ∣ 2 * dot c p q) : I.card ≤ 6 := by
  by_cases has : ∃ p ∈ I, ∃ q ∈ I, dot c p q = 0
  · obtain ⟨p,hp,q,hq,orth⟩ := has
    exact (ortho_bound neg nz ok cls hp hq orth).trans (by decide)
  push Not at has
  exact no_right_angle neg nz ok cls has

/-- A positive definite norm has at most six points per divisor.
There is no height restriction. -/
theorem definite (neg : c < 0) (nz : n ≠ 0) (ok : ∀ p ∈ I, form c p = n) :
    I.card ≤ 6 * n.natAbs.divisors.card := by
  obtain ⟨label,mem,pair⟩ := divisor_classes nz ok
  apply card_le_mul_card_image_of_maps_to mem
  intro d _
  let S := I.filter fun p => label p = d
  have points (p) (hp : p ∈ S) := ok _ (mem_filter.mp hp).1
  have cls (p) (hp : p ∈ S) (q) (hq : q ∈ S) : n ∣ 2 * dot c p q :=
    pair p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact six_per_class neg nz points cls

/-! ## Indefinite forms -/

/-- Use the second coordinate for positive levels, the first for
negative levels. Adding one keeps axis points in the bottom band. -/
def band (n : ℤ) (p : Point) : ℕ :=
  Nat.log 2 ((if 0 < n then p.2.natAbs else p.1.natAbs) + 1)

def quadrant (p : Point) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2

private theorem dyadic {x y : ℕ} (same : Nat.log 2 (x+1) = Nat.log 2 (y+1)) :
    x ≤ 2*y := by
  have lo := Nat.pow_log_le_self 2 (show y+1 ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x+1)
  rw [pow_succ,same] at hi
  omega

private theorem compare_coordinates (cp : 0 < c)
    (hp : form c p = n) (hq : form c q = n)
    (a : quadrant p) (b : quadrant q) (same : band n p = band n q) :
    p.1 ≤ 2*q.1 ∧ p.2 ≤ 2*q.2 := by
  obtain ⟨xp,yp⟩ := a
  obtain ⟨xq,yq⟩ := b
  unfold form at hp hq
  unfold band at same
  by_cases positive : 0 < n
  · simp only [ite_eq_left positive] at same
    have yy : p.2 ≤ 2*q.2 := by have h := dyadic same; omega
    refine ⟨?_,yy⟩
    have y2 : p.2^2 ≤ 4*q.2^2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left y2 cp.le
    nlinarith
  simp only [ite_eq_right positive] at same
  have xx : p.1 ≤ 2*q.1 := by have h := dyadic same; omega
  refine ⟨xx,?_⟩
  have x2 : p.1^2 ≤ 4*q.1^2 := by nlinarith
  have y2 : p.2^2 ≤ 4*q.2^2 := by
    apply le_of_mul_le_mul_left _ cp
    linarith only [x2,hp,hq,positive]
  nlinarith

private theorem cross_identity (hp : form c p = n) (hq : form c q = n) :
    dot c p q * (p.1*q.2+p.2*q.1) = n*(p.1*p.2+q.1*q.2) := by
  unfold form at hp hq
  unfold dot
  linear_combination q.1*q.2*hp + p.1*p.2*hq

/-- A single quadrant and a single band contain at most one point of
any divisor class. -/
theorem band_unique (cp : 0 < c) (nz : n ≠ 0)
    (hp : form c p = n) (hq : form c q = n)
    (a : quadrant p) (b : quadrant q) (same : band n p = band n q)
    (dv : n ∣ 2 * dot c p q) : p = q := by
  obtain ⟨x,y⟩ := compare_coordinates cp hp hq a b same
  obtain ⟨u,v⟩ := compare_coordinates cp hq hp b a same.symm
  have xx := mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr v)
  have yy := mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr y)
  obtain ⟨xp,yp⟩ := a
  obtain ⟨xq,yq⟩ := b
  let w := p.1*q.2+p.2*q.1
  have wp : 0 ≤ w := by unfold w; positivity
  have bound : dot c p q ^ 2 = n^2 := by
    rcases wp.eq_or_lt with zero|pos
    · have left := mul_nonneg xp yq
      have right := mul_nonneg yp xq
      have h : wedge p q = 0 := by unfold wedge;unfold w at zero;omega
      rw [norm_identity hp hq,h]
      ring
    obtain ⟨j,eq⟩ := dv
    have h : j*w = 2*(p.1*p.2+q.1*q.2) := by
      apply mul_left_cancel₀ nz
      unfold w
      rw [←mul_assoc,←eq]
      linear_combination 2 * cross_identity hp hq
    have j0 : 0 ≤ j := nonneg_of_mul_nonneg_left (h.symm ▸ (by positivity :
      0 ≤ 2*(p.1*p.2+q.1*q.2))) pos
    have lt : j < 3 := by
      apply lt_of_mul_lt_mul_right _ pos.le
      unfold w at h pos ⊢
      linarith only [xx,yy,h,pos]
    have top : j^2 ≤ 4 := by nlinarith
    have le : dot c p q ^ 2 ≤ n^2 := by
      have l := mul_le_mul_of_nonneg_left top (sq_nonneg n)
      rw [←mul_pow,←eq] at l
      linarith only [l]
    exact le_antisymm le (by rw [norm_identity hp hq]; exact le_add_of_nonneg_right (by positivity))
  rcases collinear cp.ne' nz hp hq bound with eq|eq
  · exact eq.symm
  have x := (Prod.mk.inj (show (q.1,q.2) = (-p.1,-p.2) from eq))
  exact Prod.ext (by omega) (by omega)

theorem quadrant_count (cp : 0 < c) (nz : n ≠ 0) (ok : ∀ p ∈ I, form c p = n)
    (signs : ∀ p ∈ I, quadrant p) (size : ∀ p ∈ I, magnitude p ≤ H) :
    I.card ≤ (Nat.log 2 (H+1) + 1) * n.natAbs.divisors.card := by
  obtain ⟨f,mem,pair⟩ := divisor_classes nz ok
  let S := range (Nat.log 2 (H+1)+1) ×ˢ n.natAbs.divisors
  suffices I.card ≤ S.card by simpa only [S,card_product,card_range] using this
  apply card_le_card_of_injOn (fun p => (band n p,f p))
  · intro p hp
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),mem p hp⟩
    change band n p ≤ Nat.log 2 (H+1)
    unfold band
    apply Nat.log_mono_right
    obtain ⟨x,y⟩ := max_le_iff.mp (size p hp)
    exact Nat.add_le_add_right (by split <;> assumption) _
  intro p hp q hq e
  obtain ⟨i,j⟩ := Prod.mk.inj e
  exact band_unique cp nz (ok p hp) (ok q hq) (signs p hp) (signs q hq) i (pair p hp q hq j)

private def bothAbs (p : Point) : Point := (|p.1|,|p.2|)

private theorem sign_count (I : Finset Point) : I.card ≤ 4 * (I.image bothAbs).card := by
  apply card_le_mul_card_image
  intro q _
  let S := (univ : Finset Bool) ×ˢ (univ : Finset Bool)
  have four : S.card = 4 := by unfold S; rw [card_product,card_univ,Fintype.card_bool]
  rw [←four]
  apply card_le_card_of_injOn (fun p => (decide (p.1<0),decide (p.2<0)))
  · exact fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩
  intro p hp s hs e
  obtain ⟨x,y⟩ := Prod.mk.inj ((mem_filter.mp hp).2.trans (mem_filter.mp hs).2.symm)
  obtain ⟨a,b⟩ := Prod.mk.inj e
  apply Prod.ext
  · exact determine_sign (by rw [←sq_abs p.1,x,sq_abs]) a
  exact determine_sign (by rw [←sq_abs p.2,y,sq_abs]) b

/-- Signed points of bounded height on an indefinite norm surface. -/
theorem indefinite (cp : 0 < c) (nz : n ≠ 0) (ok : ∀ p ∈ I, form c p = n)
    (size : ∀ p ∈ I, magnitude p ≤ H) :
    I.card ≤ 4 * ((Nat.log 2 (H+1) + 1) * n.natAbs.divisors.card) := by
  apply (sign_count I).trans
  apply Nat.mul_le_mul_left
  apply quadrant_count cp nz
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    simpa only [form,bothAbs,sq_abs] using ok p hp
  · intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact ⟨abs_nonneg _,abs_nonneg _⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  simpa only [bothAbs,magnitude,← Int.natCast_natAbs,Int.natAbs_natCast] using size p hp

/-! ## Eliminate the size of the coefficients in a box -/

def diagonal (a b : ℤ) (p : Point) := a*p.1^2-b*p.2^2

def compress (d : ℤ) (p : Point) : Point := (|d| * p.1,p.2)

private theorem compress_inj (dn : d ≠ 0) : Function.Injective (compress d) := by
  intro p q eq
  obtain ⟨x,y⟩ := Prod.mk.inj eq
  exact Prod.ext (mul_left_cancel₀ (abs_ne_zero.mpr dn) x) y

private theorem compress_eq (h : a*c=b*d) (p : Point) :
    a*form (c*d) (compress d p) = d^2*diagonal a b p := by
  simp only [form,compress,diagonal,mul_pow,sq_abs]
  linear_combination -d*p.2^2*h

private theorem coordinates (an : a ≠ 0) (bn : b ≠ 0)
    (l : diagonal a b p = n) (r : diagonal a b q = n)
    (xp : quadrant p) (xq : quadrant q) (ne : p ≠ q) :
    let c := p.1^2-q.1^2
    let d := p.2^2-q.2^2
    a*c=b*d ∧ c ≠ 0 ∧ d ≠ 0 := by
  intro c d
  have eq : a*c=b*d := by
    unfold diagonal at l r
    unfold c d
    linear_combination l-r
  have diff : ¬(c=0 ∧ d=0) := by
    rintro ⟨u,v⟩
    obtain ⟨x,y⟩ := xp
    obtain ⟨z,w⟩ := xq
    apply ne
    exact Prod.ext ((sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp u)).elim id (by omega))
      ((sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp v)).elim id (by omega))
  refine ⟨eq,?_,?_⟩
  · intro zero
    rw [zero,mul_zero] at eq
    exact diff ⟨zero,(mul_eq_zero.mp eq.symm).resolve_left bn⟩
  intro zero
  rw [zero,mul_zero] at eq
  exact diff ⟨(mul_eq_zero.mp eq).resolve_left an,zero⟩

private theorem square_gap (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    (x^2-y^2).natAbs ≤ H^2 := by
  have a : (x^2).natAbs ≤ H^2 := by rw [Int.natAbs_pow];exact Nat.pow_le_pow_left hx _
  have b : (y^2).natAbs ≤ H^2 := by rw [Int.natAbs_pow];exact Nat.pow_le_pow_left hy _
  have xp := sq_nonneg x
  have yp := sq_nonneg y
  omega

private theorem compress_size (hp : magnitude p ≤ H) (dp : d.natAbs ≤ H^2) :
    magnitude (compress d p) ≤ H^3 := by
  obtain ⟨x,y⟩ := max_le_iff.mp hp
  apply max_le_iff.mpr
  simp only [compress,Int.natAbs_mul,←Int.natCast_natAbs,Int.natAbs_natCast]
  exact ⟨(Nat.mul_le_mul dp x).trans_eq (pow_succ _ _).symm,
    y.trans (Nat.le_self_pow (by decide) H)⟩

private theorem compress_height (hp : magnitude p ≤ H) (cp : c.natAbs ≤ H^2)
    (dp : d.natAbs ≤ H^2) :
    (form (c*d) (compress d p)).natAbs ≤ 2*H^6 := by
  obtain ⟨x,y⟩ := max_le_iff.mp hp
  have left := (max_le_iff.mp (compress_size hp dp)).1
  unfold form
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,two_mul]
  apply Nat.add_le_add
  · exact (Nat.pow_le_pow_left left 2).trans_eq (by ring)
  exact (Nat.mul_le_mul (Nat.mul_le_mul cp dp) (Nat.pow_le_pow_left y 2)).trans_eq (by ring)

/-- Two distinct points in the first quadrant recover the ratio of the
coefficients. This produces a level of size at most 2H⁶, even if the
original level and both coefficients are arbitrarily large. -/
theorem equivalent_norm (an : a ≠ 0) (bn : b ≠ 0) (nz : n ≠ 0)
    (ok : ∀ p ∈ I,diagonal a b p = n) (pos : ∀ p ∈ I,quadrant p)
    (size : ∀ p ∈ I,magnitude p ≤ H) (large : 1 < I.card) :
    ∃ c m : ℤ,c ≠ 0 ∧ m ≠ 0 ∧ m.natAbs ≤ 2*H^6 ∧
      ∃ S : Finset Point,S.card = I.card ∧ (∀ p ∈ S,form c p = m) ∧
        (∀ p ∈ S,quadrant p) ∧ (∀ p ∈ S,magnitude p ≤ H^3) := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp large
  let c := p.1^2-q.1^2
  let d := p.2^2-q.2^2
  obtain ⟨eq,cn,dn⟩ := coordinates an bn (ok p hp) (ok q hq) (pos p hp) (pos q hq) ne
  obtain ⟨x,y⟩ := max_le_iff.mp (size p hp)
  obtain ⟨u,v⟩ := max_le_iff.mp (size q hq)
  have cp : c.natAbs ≤ H^2 := square_gap x u
  have dp : d.natAbs ≤ H^2 := square_gap y v
  let m := form (c*d) (compress d p)
  have scale (r) (h : r ∈ I) : a*form (c*d) (compress d r)=d^2*n := by
    rw [compress_eq eq,ok r h]
  have mn : m ≠ 0 := right_ne_zero_of_mul
    ((scale p hp).symm ▸ (mul_ne_zero (pow_ne_zero 2 dn) nz) : a*m ≠ 0)
  refine ⟨c*d,m,mul_ne_zero cn dn,mn,compress_height (size p hp) cp dp,
    I.image (compress d),card_image_of_injective _ (compress_inj dn),?_,?_,?_⟩
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact mul_left_cancel₀ an ((scale s hs).trans (scale p hp).symm)
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    exact ⟨mul_nonneg (abs_nonneg _) (pos _ hs).1,(pos _ hs).2⟩
  intro r hr
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
  exact compress_size (size s hs) dp

/-- The bound uses a divisor count at a positive integer ≤ 2H⁶.
There are no height hypotheses on a, b or n. -/
theorem coefficient_free (an : a ≠ 0) (bn : b ≠ 0) (nz : n ≠ 0) (hp : 1 ≤ H)
    (ok : ∀ p ∈ I, diagonal a b p = n) (size : ∀ p ∈ I, magnitude p ≤ H) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 2*H^6 ∧
      I.card ≤ 4 * (max 6 (Nat.log 2 (H^3+1)+1) * j.divisors.card) := by
  let A := I.image bothAbs
  have pos (p) (h : p ∈ A) : quadrant p := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact ⟨abs_nonneg _,abs_nonneg _⟩
  have eq (p) (h : p ∈ A) : diagonal a b p = n := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simpa only [diagonal,bothAbs,sq_abs] using ok q hq
  have inside (p) (h : p ∈ A) : magnitude p ≤ H := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simpa only [bothAbs,magnitude,←Int.natCast_natAbs,Int.natAbs_natCast] using size q hq
  rcases le_or_gt A.card 1 with small|large
  · refine ⟨1,by decide,Nat.succ_le_of_lt (by positivity),?_⟩
    apply (sign_count I).trans
    apply Nat.mul_le_mul_left
    simpa only [Nat.divisors_one,card_singleton,mul_one] using
      (small.trans ((show 1 ≤ 6 by decide).trans (le_max_left 6 (Nat.log 2 (H^3+1)+1))))
  obtain ⟨c,m,cn,mn,top,S,card,on,signs,limit⟩ :=
    equivalent_norm an bn nz eq pos inside large
  refine ⟨m.natAbs,Int.natAbs_pos.mpr mn,top,(sign_count I).trans ?_⟩
  apply Nat.mul_le_mul_left
  change A.card ≤ _
  rw [←card]
  rcases lt_or_gt_of_ne cn with neg|positive
  · exact (definite neg mn on).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  exact (quadrant_count positive mn on signs limit).trans (Nat.mul_le_mul_right _ (le_max_right ..))

/-! ## General affine equations -/

structure Equation where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

namespace Equation

variable (Q : Equation)

def eval (p : Point) :=
  Q.a*p.1^2 + Q.b*p.1*p.2 + Q.c*p.2^2 + Q.d*p.1 + Q.e*p.2 + Q.f

def discr := Q.b^2 - 4*Q.a*Q.c

def lead (w : ℤ) := Q.a + Q.b*w + Q.c*w^2

def level (n : ℤ) :=
  Q.c*Q.d^2 + Q.a*Q.e^2 - Q.b*Q.d*Q.e - Q.discr*(n-Q.f)

def offset (w : ℤ) :=
  2*Q.a*Q.e - Q.b*Q.d + w*(Q.b*Q.e - 2*Q.c*Q.d)

def transform (w : ℤ) (p : Point) : Point :=
  (Q.discr*(p.2-w*p.1) - Q.offset w,
   (2*Q.a+Q.b*w)*p.1 + (Q.b+2*Q.c*w)*p.2 + (Q.d+w*Q.e))

def rhs (w n : ℤ) := 4 * Q.lead w * Q.level n

/-- A direction with nonzero leading coefficient always exists
when the discriminant is nonzero, even for a bilinear equation. -/
theorem direction (h : Q.discr ≠ 0) :
    ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ Q.lead w ≠ 0 := by
  by_cases first : Q.lead 0 = 0
  · by_cases next : Q.lead 1 = 0
    · refine ⟨-1,.inr (.inr rfl),?_⟩
      intro last
      simp [lead] at first next last
      apply h
      have z : Q.b = 0 := by omega
      simp [discr,first,z]
    exact ⟨1,.inr (.inl rfl),next⟩
  exact ⟨0,.inl rfl,first⟩

theorem identity (w : ℤ) (p : Point) :
    form Q.discr (Q.transform w p) = Q.rhs w (Q.eval p) := by
  unfold form transform rhs level lead offset eval
  dsimp only [discr]
  ring

theorem injective {w : ℤ} (nd : Q.discr ≠ 0) (hw : Q.lead w ≠ 0) :
    Function.Injective (Q.transform w) := by
  intro p q eq
  obtain ⟨left,right⟩ := Prod.mk.inj eq
  have l := mul_left_cancel₀ nd (sub_left_injective left)
  have x : p.1 = q.1 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hw)
    unfold lead
    linear_combination right - (Q.b+2*Q.c*w)*l
  rw [x] at l
  exact Prod.ext x (sub_left_injective l)

/-- For negative discriminant there is no height parameter. -/
theorem definite_count {w : ℤ} (neg : Q.discr < 0) (hw : Q.lead w ≠ 0)
    (nz : Q.level n ≠ 0) (ok : ∀ p ∈ I, Q.eval p = n) :
    I.card ≤ 6 * (Q.rhs w n).natAbs.divisors.card := by
  rw [←card_image_of_injective _ (Q.injective neg.ne hw)]
  have n0 : Q.rhs w n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hw) nz
  apply definite neg n0
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  rw [identity,ok p hp]

def transformedHeight (w : ℤ) (H : ℕ) :=
  max (Q.discr.natAbs * (H + w.natAbs*H) + (Q.offset w).natAbs)
    ((2*Q.a+Q.b*w).natAbs*H + (Q.b+2*Q.c*w).natAbs*H + (Q.d+w*Q.e).natAbs)

theorem height_le (w : ℤ) (hp : magnitude p ≤ H) :
    magnitude (Q.transform w p) ≤ Q.transformedHeight w H := by
  obtain ⟨x,y⟩ := max_le_iff.mp hp
  apply max_le_max
  · apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_left
    apply (Int.natAbs_sub_le ..).trans
    rw [Int.natAbs_mul]
    exact Nat.add_le_add y (Nat.mul_le_mul_left _ x)
  apply (Int.natAbs_add_le ..).trans
  apply Nat.add_le_add_right
  apply (Int.natAbs_add_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ x) (Nat.mul_le_mul_left _ y)

/-- For positive discriminant the logarithmic factor is computed
at the height of the transformed box. -/
theorem indefinite_count {w : ℤ} (pos : 0 < Q.discr) (hw : Q.lead w ≠ 0)
    (nz : Q.level n ≠ 0) (ok : ∀ p ∈ I, Q.eval p = n)
    (size : ∀ p ∈ I, magnitude p ≤ H) :
    I.card ≤ 4 * ((Nat.log 2 (Q.transformedHeight w H + 1) + 1) *
      (Q.rhs w n).natAbs.divisors.card) := by
  rw [←card_image_of_injective _ (Q.injective pos.ne' hw)]
  have n0 : Q.rhs w n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) hw) nz
  apply indefinite pos n0
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    rw [identity,ok p hp]
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact Q.height_le w (size p hp)

end Equation

end GoldbachCircleToolkit.BinaryNormCount
