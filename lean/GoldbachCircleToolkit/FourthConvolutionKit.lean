import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fourth moment estimate for finite sums of translates

For real coefficients p indexed by a finite set A, write
r(t) = ∑ a ∈ A, p(a) g(t + f(a)). The fourth moment of r on any
finite test set is at most the weighted additive energy of f
times the square of the sum of g² on the relevant translates.
The proof works in an arbitrary additive commutative group.

The counting application `triple_fourth` bounds the fourth moment
of h(b) + k(c) - f(a) by the product of the three additive energies.
All three maps are allowed to have repeated values.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.FourthConvolution

open Finset
open scoped Classical

variable {G ι : Type*} [AddCommGroup G]
  {T U D : Finset G} {w g : G → ℝ} {d : G} {A : Finset ι} {f : ι → G} {p : ι → ℝ}

def restrict (T : Finset G) (w : G → ℝ) (x : G) := if x ∈ T then w x else 0

def powerSum (T : Finset G) (w : G → ℝ) := ∑ x ∈ T,w x ^ 4

def joint (T : Finset G) (w : G → ℝ) (d : G) :=
  ∑ t ∈ T,w t ^ 3 * restrict T w (t+d) ^ 3

omit [AddCommGroup G] in
theorem powerSum_nonneg (T : Finset G) (w : G → ℝ) : 0 ≤ powerSum T w :=
  sum_nonneg fun _ _ => by positivity

theorem shift_four (U T : Finset G) (w : G → ℝ) (d : G) :
    ∑ t ∈ U,restrict T w (t+d) ^ 4 ≤ powerSum T w := by
  rw [←sum_image (f:=fun t => restrict T w t ^ 4)
    (g:=fun t => t+d) (show Set.InjOn (fun t => t+d) (U : Set G) from
      fun _ _ _ _ h => add_right_cancel h)]
  simp only [restrict,ite_pow,zero_pow (by decide : 4 ≠ 0),←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun _ _ _ => by positivity)

theorem shift_product (T : Finset G) (w : G → ℝ) (d : G) :
    ∑ t ∈ T,(w t * restrict T w (t+d))^2 ≤ powerSum T w := by
  have h := sum_le_sum (s:=T) (fun t _ =>
    show 2*(w t * restrict T w (t+d))^2 ≤ w t^4+restrict T w (t+d)^4 from
      by nlinarith only [sq_nonneg (w t ^ 2 - restrict T w (t+d) ^ 2)])
  rw [←mul_sum,sum_add_distrib] at h
  have k := shift_four T T w d
  unfold powerSum at *
  linarith only [h,k]

theorem joint_square (T : Finset G) (w : G → ℝ) (d : G) :
    joint T w d ^ 2 ≤ powerSum T w * ∑ t ∈ T,(w t ^ 4 * restrict T w (t+d) ^ 4) := by
  let r t := w t * restrict T w (t+d)
  have eq : joint T w d = ∑ t ∈ T,r t * (r t)^2 := by
    apply sum_congr rfl
    intro t _
    unfold r
    ring
  rw [eq]
  apply (sum_mul_sq_le_sq_mul_sq T r (fun t => r t ^ 2)).trans
  refine mul_le_mul (shift_product T w d) ?_ (by positivity) (powerSum_nonneg ..)
  exact (sum_congr rfl fun t _ => by unfold r;ring).le

theorem joint_energy (D T : Finset G) (w : G → ℝ) :
    ∑ d ∈ D,joint T w d ^ 2 ≤ powerSum T w ^ 3 := by
  apply (sum_le_sum fun d _ => joint_square T w d).trans
  rw [←mul_sum,sum_comm,show powerSum T w ^ 3 = powerSum T w * (powerSum T w * powerSum T w) by ring]
  apply mul_le_mul_of_nonneg_left _ (powerSum_nonneg ..)
  rw [show powerSum T w * powerSum T w = ∑ t ∈ T,w t ^ 4 * powerSum T w from sum_mul ..]
  apply sum_le_sum
  intro t _
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [add_comm t] using shift_four D T w t

theorem translate (t : G) (cover : ∀ a ∈ T,a+t ∈ U) (w g : G → ℝ) :
    ∑ x ∈ U,restrict T w (x-t)^3*g x = ∑ a ∈ T,w a ^ 3*g (a+t) := by
  simp only [restrict,ite_pow,zero_pow (by decide : 3 ≠ 0),ite_mul,zero_mul,←sum_filter]
  refine sum_bij' (fun x _ => x-t) (fun a _ => a+t) (fun x hx => (mem_filter.mp hx).2)
    (fun a ha => mem_filter.mpr ⟨cover a ha,by simpa⟩) (fun _ _ => sub_add_cancel ..)
    (fun _ _ => add_sub_cancel_right ..) ?_
  intro x _
  rw [sub_add_cancel]

theorem joint_translate (a b : G) (cover : ∀ t ∈ T,t+a ∈ U) (w : G → ℝ) :
    ∑ x ∈ U,restrict T w (x-a)^3*restrict T w (x-b)^3 = joint T w (a-b) := by
  rw [translate a cover w (fun x => restrict T w (x-b)^3)]
  simp only [joint,add_sub_assoc]

def convolution (A : Finset ι) (f : ι → G) (p : ι → ℝ) (g : G → ℝ) (t : G) :=
  ∑ a ∈ A,p a * g (t+f a)

def dual (A : Finset ι) (f : ι → G) (p : ι → ℝ) (T : Finset G) (w : G → ℝ) (x : G) :=
  ∑ a ∈ A,p a * restrict T w (x-f a)^3

def weightedEnergy (A : Finset ι) (f : ι → G) (p : ι → ℝ) :=
  let I := A ×ˢ A
  let Δ (v : ι × ι) := f v.1 - f v.2
  ∑ d ∈ I.image Δ,(∑ v ∈ I with Δ v = d,p v.1 * p v.2)^2

theorem energy_nonneg (A : Finset ι) (f : ι → G) (p : ι → ℝ) :
    0 ≤ weightedEnergy A f p := sum_nonneg fun _ _ => sq_nonneg _

theorem duality (cover : ∀ a ∈ A,∀ t ∈ T,t+f a ∈ U) (p : ι → ℝ) (w g : G → ℝ) :
    ∑ x ∈ U,dual A f p T w x*g x = ∑ t ∈ T,w t ^ 3 * convolution A f p g t := by
  simp only [dual,convolution,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s:=T)]
  apply sum_congr rfl
  intro a ha
  simp only [mul_assoc]
  rw [←mul_sum,translate (f a) (cover a ha) w g,mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem dual_square (cover : ∀ a ∈ A,∀ t ∈ T,t+f a ∈ U) (p : ι → ℝ) (w : G → ℝ) :
    ∑ x ∈ U,dual A f p T w x ^ 2 =
      ∑ v ∈ A ×ˢ A,(p v.1 * p v.2) * joint T w (f v.1 - f v.2) := by
  simp only [dual,sq,sum_mul,mul_sum]
  rw [sum_product,sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [←joint_translate (f a) (f b) (cover a ha) w,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem dual_energy (cover : ∀ a ∈ A,∀ t ∈ T,t+f a ∈ U) (p : ι → ℝ) (w : G → ℝ) :
    (∑ x ∈ U,dual A f p T w x ^ 2) ^ 2 ≤ weightedEnergy A f p * powerSum T w ^ 3 := by
  let I := A ×ˢ A
  let Δ (v : ι × ι) := f v.1 - f v.2
  let m (d : G) := ∑ v ∈ I with Δ v = d,p v.1 * p v.2
  have eq : ∑ x ∈ U,dual A f p T w x ^ 2 = ∑ d ∈ I.image Δ,m d * joint T w d := by
    rw [dual_square cover]
    rw [←sum_fiberwise_of_maps_to (g:=Δ) (s:=I) (t:=I.image Δ) (fun v hv => mem_image_of_mem Δ hv)]
    apply sum_congr rfl
    intro d _
    unfold m
    rw [sum_mul]
    apply sum_congr rfl
    intro v hv
    rw [←(mem_filter.mp hv).2]
  rw [eq]
  apply (sum_mul_sq_le_sq_mul_sq _ m (joint T w)).trans
  exact mul_le_mul_of_nonneg_left (joint_energy ..) (energy_nonneg ..)

theorem dual_bound (cover : ∀ a ∈ A,∀ t ∈ T,t+f a ∈ U) (p : ι → ℝ) (w g : G → ℝ) :
    (∑ t ∈ T,w t ^ 3 * convolution A f p g t)^4 ≤
      weightedEnergy A f p * powerSum T w ^ 3 * (∑ x ∈ U,g x ^ 2) ^ 2 := by
  rw [←duality cover,show 4 = 2*2 by decide,pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) (sum_mul_sq_le_sq_mul_sq U (dual A f p T w) g) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (dual_energy cover p w) (sq_nonneg _)

/-- A finite translate operator has fourth-power norm from ℓ² to ℓ⁴
bounded by the additive energy of its signed weights. -/
theorem convolution_fourth (cover : ∀ a ∈ A,∀ t ∈ T,t+f a ∈ U) (p : ι → ℝ) (g : G → ℝ) :
    ∑ t ∈ T,convolution A f p g t ^ 4 ≤
      weightedEnergy A f p * (∑ x ∈ U,g x ^ 2) ^ 2 := by
  let r := convolution A f p g
  have h := dual_bound cover p r g
  change powerSum T r ≤ _
  have eq : (∑ t ∈ T,r t ^ 3 * convolution A f p g t) = powerSum T r :=
    sum_congr rfl fun t _ => (pow_succ (r t) 3).symm
  rw [eq] at h
  rcases (powerSum_nonneg T r).eq_or_lt with e|pos
  · rw [←e];exact mul_nonneg (energy_nonneg ..) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos pos 3)
  exact (le_of_eq (by ring)).trans (h.trans_eq (by ring))

def hits (A : Finset ι) (f : ι → G) (x : G) : ℝ :=
  (A.filter fun a => f a = x).card

def collisions (A : Finset ι) (f : ι → G) : ℝ :=
  ((A ×ˢ A).filter fun v => f v.1 = f v.2).card

def energy (A : Finset ι) (f : ι → G) : ℝ :=
  collisions (A ×ˢ A) (fun v => f v.1 - f v.2)

omit [AddCommGroup G] in
theorem hits_square (A : Finset ι) (f : ι → G) (D : Finset G) :
    ∑ d ∈ D,hits A f d ^ 2 = ∑ a ∈ A,if f a ∈ D then hits A f (f a) else 0 := by
  simp only [←sum_filter]
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=D) (fun a ha => (mem_filter.mp ha).2)]
  apply sum_congr rfl
  intro d hd
  have eq : (A.filter fun a => f a ∈ D).filter (fun a => f a=d) = A.filter fun a => f a=d := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hd⟩,h.2⟩⟩
  rw [eq]
  symm
  apply (sum_congr rfl (g:=fun _ => hits A f d) fun a ha =>
    congrArg (hits A f) (mem_filter.mp ha).2).trans
  rw [sum_const,nsmul_eq_mul,sq]
  rfl

omit [AddCommGroup G] in
theorem collisions_eq (A : Finset ι) (f : ι → G) :
    collisions A f = ∑ a ∈ A,hits A f (f a) := by
  simp only [collisions,hits,←sum_boole,sum_product,eq_comm]

omit [AddCommGroup G] in
theorem hits_bound (A : Finset ι) (f : ι → G) (D : Finset G) :
    ∑ d ∈ D,hits A f d ^ 2 ≤ collisions A f := by
  rw [hits_square,collisions_eq]
  apply sum_le_sum
  intro a _
  split
  · exact le_rfl
  exact Nat.cast_nonneg _

theorem unweighted (A : Finset ι) (f : ι → G) :
    weightedEnergy A f (fun _ => 1) = energy A f := by
  let F (v : ι × ι) := f v.1 - f v.2
  change (∑ d ∈ (A ×ˢ A).image F,(∑ _v ∈ (A ×ˢ A).filter (fun v => F v=d),(1:ℝ)*1)^2) =
    collisions (A ×ˢ A) F
  simp only [sum_const,nsmul_eq_mul,mul_one]
  change ∑ x ∈ (A ×ˢ A).image F,hits (A ×ˢ A) F x ^ 2 = _
  rw [hits_square,collisions_eq]
  exact sum_congr rfl fun _ h => ite_eq_left (mem_image_of_mem F h)

variable {κ : Type*}

theorem subtract_eq (A : Finset ι) (f : ι → G) (B : Finset κ) (h : κ → G) (t : G) :
    hits (A ×ˢ B) (fun v => h v.2 - f v.1) t = convolution A f (fun _ => 1) (hits B h) t := by
  simp only [hits,convolution,←sum_boole,sum_product,one_mul,sub_eq_iff_eq_add]

/-- The fibre counts for h(b) - f(a) have a uniform fourth moment
controlled by the difference energy of f and the collisions of h. -/
theorem fourth_hits (T : Finset G) (A : Finset ι) (f : ι → G) (B : Finset κ) (h : κ → G) :
    ∑ t ∈ T,hits (A ×ˢ B) (fun v => h v.2 - f v.1) t ^ 4 ≤
      energy A f * (collisions B h)^2 := by
  let U := A.biUnion fun a => T.image fun t => t+f a
  have cover : ∀ a ∈ A,∀ t ∈ T,t+f a ∈ U := fun a ha _ ht =>
    mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ ht⟩
  simp_rw [subtract_eq]
  have paid := convolution_fourth cover (fun _ => 1) (hits B h)
  rw [unweighted] at paid
  exact paid.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (hits_bound B h U) 2) (Nat.cast_nonneg _))

theorem restricted_hits (T : Finset G) (A : Finset ι) (f : ι → G) (B : Finset κ) (h : κ → G) :
    (∑ t ∈ T,hits (A ×ˢ B) (fun v => h v.2 - f v.1) t ^ 2)^2 ≤
      T.card * (energy A f * (collisions B h)^2) := by
  have q := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ))
    (fun t => hits (A ×ˢ B) (fun v => h v.2 - f v.1) t ^ 2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←pow_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_left (fourth_hits T A f B h) (Nat.cast_nonneg _))

variable {κ τ : Type*}

def cross (A : Finset ι) (f : ι → G) (B : Finset κ) (h : κ → G) : ℝ :=
  ((A ×ˢ B).filter fun v => f v.1 = h v.2).card

omit [AddCommGroup G] in
theorem cross_square (A : Finset ι) (f : ι → G) (B : Finset κ) (h : κ → G) :
    (cross A f B h)^2 ≤ collisions A f * collisions B h := by
  let D := A.image f
  have eq : cross A f B h = ∑ d ∈ D,hits A f d * hits B h d := by
    have base : cross A f B h = ∑ a ∈ A,hits B h (f a) := by
      simp only [cross,hits,←sum_boole,sum_product,eq_comm]
    rw [base,←sum_fiberwise_of_maps_to (g:=f) (t:=D) (fun _ ha => mem_image_of_mem f ha)]
    apply sum_congr rfl
    intro d _
    apply (sum_congr rfl (g:=fun _ => hits B h d) fun a ha =>
      congrArg (hits B h) (mem_filter.mp ha).2).trans
    rw [sum_const,nsmul_eq_mul]
    rfl
  rw [eq]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul (hits_bound ..) (hits_bound ..) (by positivity) (Nat.cast_nonneg _))

theorem pair_eq (A : Finset ι) (f : ι → G) (B : Finset κ) (h : κ → G) :
    collisions (A ×ˢ B) (fun v => f v.1 + h v.2) =
      cross (A ×ˢ A) (fun v => f v.1 - f v.2) (B ×ˢ B) (fun v => h v.1 - h v.2) := by
  unfold collisions cross
  congr 1
  refine card_bij' (fun v _ => ((v.1.1,v.2.1),(v.2.2,v.1.2)))
    (fun v _ => ((v.1.1,v.2.2),(v.1.2,v.2.1))) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro v hv
    simp only [mem_filter,mem_product] at *
    obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,eq⟩ := hv
    exact ⟨⟨⟨a,c⟩,⟨d,b⟩⟩,by rw [sub_eq_sub_iff_add_eq_add];simpa only [add_comm] using eq⟩
  intro v hv
  simp only [mem_filter,mem_product,sub_eq_sub_iff_add_eq_add] at *
  obtain ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,eq⟩ := hv
  exact ⟨⟨⟨a,d⟩,⟨b,c⟩⟩,by simpa only [add_comm] using eq⟩

theorem triple_fourth (T : Finset G) (A : Finset ι) (f : ι → G)
    (B : Finset κ) (h : κ → G) (C : Finset τ) (k : τ → G) :
    ∑ t ∈ T,hits (A ×ˢ B ×ˢ C) (fun v => h v.2.1 + k v.2.2 - f v.1) t ^ 4 ≤
      energy A f * (energy B h * energy C k) := by
  apply (fourth_hits T A f (B ×ˢ C) (fun v => h v.1 + k v.2)).trans
  rw [pair_eq]
  exact mul_le_mul_of_nonneg_left (cross_square ..) (Nat.cast_nonneg _)

end GoldbachCircleToolkit.FourthConvolution
