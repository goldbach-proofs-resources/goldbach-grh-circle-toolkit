import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments of weighted incidences

For a finite collection of columns with nonnegative weights and nonnegative
row masses, suppose any two distinct columns intersect in mass at most K.
For any positive integer n the nth moment of the row loads is bounded by
`K * (∑ i, w i)^n + ∑ i, (w i)^n * (columnMass i - K)`.

The estimate retains the exact contributions of constant tuples. The proof
conditions on one column and expands the other factors one at a time.

The transfer theorem `moment_of_defect` works for any row functions F
for which each difference `a*x^n - F(t,x)` vanishes at zero and is
superadditive on nonnegative inputs. In particular, `cut_moment` handles
the minimum of two powers under a different cap in each row.

Original Lean formalization by catouse with OpenAI Codex, Apache-2.0.
-/

noncomputable section

namespace GoldbachCircleToolkit.SectionMoment

open Finset

open scoped Classical
variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {C : ι → κ → Prop}
  {w : ι → ℝ} {v : κ → ℝ} {K B : ℝ} {i j : ι} {n : ℕ}

/-- Total weight of columns incident to a row. -/
def loadAt (S : Finset ι) (C : ι → κ → Prop) (w : ι → ℝ) (t : κ) : ℝ :=
  ∑ i ∈ S with C i t,w i

/-- Row mass of a predicate restricted to the ambient finite set. -/
def mass (T : Finset κ) (v : κ → ℝ) (p : κ → Prop) : ℝ :=
  ∑ t ∈ T with p t,v t

/-- Every two distinct columns meet in mass at most `K`. -/
def SmallIntersections (S : Finset ι) (T : Finset κ) (C : ι → κ → Prop)
    (v : κ → ℝ) (K : ℝ) : Prop :=
  ∀ i ∈ S,∀ j ∈ S,i ≠ j → mass T v (fun t => C i t ∧ C j t) ≤ K

theorem load_range (pw : ∀ i ∈ S,0 ≤ w i) (C : ι → κ → Prop) (t : κ) :
    0 ≤ loadAt S C w t ∧ loadAt S C w t ≤ ∑ i ∈ S,w i :=
  ⟨sum_nonneg fun i h => pw i (mem_filter.mp h).1,
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i h _ => pw i h⟩

/-- Distinguish one factor, then sum over its column first. -/
theorem disintegrate (S : Finset ι) (T : Finset κ) (C : ι → κ → Prop)
    (v : κ → ℝ) (w : ι → ℝ) (n : ℕ) :
    (∑ t ∈ T,v t*loadAt S C w t^(n+1)) =
      ∑ i ∈ S,w i*mass T (fun t => v t*loadAt S C w t^n) (C i) := by
  simp only [mass,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro t _
  rw [pow_succ,←mul_assoc]
  unfold loadAt
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  exact sum_congr rfl fun i _ => by split <;> ring

theorem other_section (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (n : ℕ) :
    mass (T.filter (C i)) (fun t => v t*loadAt S C w t^n) (C j) ≤
      K*(∑ a ∈ S,w a)^n := by
  have mp := sum_nonneg pw
  unfold mass
  rw [filter_filter]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i hi j hj ne) (pow_nonneg mp n))
  unfold mass
  rw [sum_mul]
  apply le_trans (sum_le_sum (s:=T.filter fun t => C i t ∧ C j t) fun t ht =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (load_range pw C t).1
      (load_range pw C t).2 n) (pv t (mem_filter.mp ht).1))
  apply le_of_eq
  apply sum_congr _ fun _ _ => rfl
  ext x
  simp

/-- Bound the moment restricted to one column, including the zeroth moment. -/
theorem inside_section (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (hi : i ∈ S) (n : ℕ) :
    mass T (fun t => v t*loadAt S C w t^n) (C i) ≤
      K*(∑ a ∈ S,w a)^n + w i^n*(mass T v (C i)-K) := by
  classical
  let M := ∑ a ∈ S,w a
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    let g := fun t => v t*loadAt S C w t^n
    have rest : (∑ j ∈ S.erase i,w j*mass (T.filter (C i)) g (C j)) ≤
        (M-w i)*(K*M^n) := by
      have e : M-w i=∑ j ∈ S.erase i,w j := by
        exact (eq_sub_iff_add_eq.mpr (sum_erase_add _ _ hi)).symm
      rw [e,sum_mul]
      apply sum_le_sum
      intro j hj
      obtain ⟨ne,on⟩ := mem_erase.mp hj
      exact mul_le_mul_of_nonneg_left (other_section pw pv h hi on ne.symm n) (pw j on)
    have eq : mass (T.filter (C i)) g (C i) = mass T g (C i) := by
      simp [mass,filter_filter]
    change (∑ t ∈ T with C i t,v t*loadAt S C w t^(n+1)) ≤ _
    rw [disintegrate,←sum_erase_add _ _ hi]
    change (∑ j ∈ S.erase i,w j*mass (T.filter (C i)) g (C j))+
        w i*mass (T.filter (C i)) g (C i) ≤ _
    rw [eq]
    exact (add_le_add rest (mul_le_mul_of_nonneg_left ih (pw i hi))).trans_eq
      (by unfold M;ring)

/-- Each column may have its own mass. Only intersections of distinct columns
are required to have uniformly bounded mass. -/
theorem moment (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (hn : 0 < n) :
    (∑ t ∈ T,v t*loadAt S C w t^n) ≤
      K*(∑ i ∈ S,w i)^n + ∑ i ∈ S,w i^n*(mass T v (C i)-K) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [disintegrate]
    apply (sum_le_sum (s:=S) (fun i hi =>
      mul_le_mul_of_nonneg_left (inside_section pw pv h hi n) (pw i hi))).trans_eq
    simp only [mul_add,sum_add_distrib]
    rw [←sum_mul]
    apply congrArg₂ (· + ·) (by ring)
    exact sum_congr rfl fun _ _ => by ring

/-- A common upper bound on column masses can replace the individual masses. -/
theorem moment_le (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (bound : ∀ i ∈ S,mass T v (C i) ≤ B)
    (hn : 0 < n) :
    (∑ t ∈ T,v t*loadAt S C w t^n) ≤
      K*(∑ i ∈ S,w i)^n + (B-K)*(∑ i ∈ S,w i^n) := by
  apply (moment pw pv h hn).trans
  rw [mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (sub_le_sub (bound i hi) le_rfl) (pow_nonneg (pw i hi) n)

variable {F : κ → ℝ → ℝ} {m d : ℕ} {a b x y : ℝ}

/-- Sufficient condition to charge all mixed terms at the price of the
n-th power, retaining the given function on each pure term. -/
def Defect (F : κ → ℝ → ℝ) (n : ℕ) (a : ℝ) :=
  ∀ t,F t 0 = 0 ∧ ∀ x y : ℝ,0 ≤ x → 0 ≤ y →
    (a*x^n-F t x)+(a*y^n-F t y) ≤ a*(x+y)^n-F t (x+y)

theorem Defect.sum (h : Defect F n a) (hn : 0 < n) (t : κ) (pw : ∀ i ∈ S,0 ≤ w i) :
    (∑ i ∈ S,(a*w i^n-F t (w i))) ≤ a*(∑ i ∈ S,w i)^n - F t (∑ i ∈ S,w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [(h t).1,zero_pow hn.ne']
  | @insert i S hi ih =>
    have a : 0 ≤ w i := pw i (mem_insert_self ..)
    have b : ∀ j ∈ S,0 ≤ w j := fun j hj => pw j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi]
    exact (add_le_add le_rfl (ih b)).trans ((h t).2 _ _ a (sum_nonneg b))

theorem Defect.rows (h : Defect F n a) (hn : 0 < n) (pw : ∀ i ∈ S,0 ≤ w i)
    (pv : ∀ t ∈ T,0 ≤ v t) (C : ι → κ → Prop) :
    (∑ i ∈ S,∑ t ∈ T with C i t,v t*(a*w i^n-F t (w i))) ≤
      ∑ t ∈ T,v t*(a*loadAt S C w t^n-F t (loadAt S C w t)) := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro t ht
  rw [←sum_filter,←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (h.sum hn t (fun i hi => pw i (mem_filter.mp hi).1)) (pv t ht)

/-- Charge the given function on pure terms and use the incidence bound on
the remaining mixed terms. -/
theorem moment_of_defect (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (hn : 0 < n) (hf : Defect F n a) (ha : 0 ≤ a) :
    (∑ t ∈ T,v t*F t (loadAt S C w t)) ≤
      a*K*((∑ i ∈ S,w i)^n-∑ i ∈ S,w i^n) +
        ∑ i ∈ S,∑ t ∈ T with C i t,v t*F t (w i) := by
  have r := hf.rows hn pw pv C
  simp only [mul_sub,sum_sub_distrib,show ∀ x y : ℝ,x*(a*y)=a*(x*y) from fun x y => mul_left_comm x a y,←mul_sum] at r
  have e : (∑ i ∈ S,w i^n*(mass T v (C i)-K)) =
      (∑ i ∈ S,∑ t ∈ T with C i t,v t*w i^n) - K*(∑ i ∈ S,w i^n) := by
    simp only [mul_sub,sum_sub_distrib,mass,←sum_mul]
    rw [mul_comm K]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_comm,sum_mul]
  have b := moment pw pv h hn
  rw [e] at b
  linarith only [r,mul_le_mul_of_nonneg_left b ha]

theorem pure_bound (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (hn : 0 < n) (hf : Defect F n a) (ha : 0 ≤ a) (kp : 0 ≤ K) :
    (∑ t ∈ T,v t*F t (loadAt S C w t)) ≤
      a*K*(∑ i ∈ S,w i)^n + ∑ i ∈ S,∑ t ∈ T with C i t,v t*F t (w i) :=
  (moment_of_defect pw pv h hn hf ha).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sum_nonneg fun _ hi => pow_nonneg (pw _ hi) n)) (mul_nonneg ha kp)) le_rfl)

/-- On nonnegative inputs this is the minimum of a power with exponent m
and a power with exponent m+d. -/
def cutPower (a b : ℝ) (m d : ℕ) (x : ℝ) := min b (a*x^d)*x^m

theorem difference (a b : ℝ) (m d : ℕ) (x : ℝ) :
    a*x^(m+d)-cutPower a b m d x = max 0 (a*x^d-b)*x^m := by
  unfold cutPower
  rw [pow_add]
  rcases le_total b (a*x^d) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
  ring

theorem power_defect (ha : 0 ≤ a) (hm : 0 < m) (d : ℕ) (r : κ → ℝ) :
    Defect (fun t => cutPower a (r t) m d) (m+d) a := by
  intro t
  refine ⟨by simp [cutPower,zero_pow hm.ne'],?_⟩
  intro x y px py
  rw [difference,difference,difference]
  let f := fun z : ℝ => max 0 (a*z^d-r t)
  have mono {u v : ℝ} (hu : 0 ≤ u) (le : u ≤ v) : f u ≤ f v :=
    max_le_max le_rfl (sub_le_sub (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu le _) ha) le_rfl)
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (mono px (le_add_of_nonneg_right py)) (pow_nonneg px m))
    (mul_le_mul_of_nonneg_right (mono py (le_add_of_nonneg_left px)) (pow_nonneg py m)))
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (pow_add_pow_le px py hm.ne') (le_max_left ..)

theorem cut_moment (pw : ∀ i ∈ S,0 ≤ w i) (pv : ∀ t ∈ T,0 ≤ v t)
    (h : SmallIntersections S T C v K) (ha : 0 ≤ a) (hm : 0 < m)
    (d : ℕ) (r : κ → ℝ) :
    (∑ t ∈ T,v t*cutPower a (r t) m d (loadAt S C w t)) ≤
      a*K*((∑ i ∈ S,w i)^(m+d)-∑ i ∈ S,w i^(m+d)) +
        ∑ i ∈ S,∑ t ∈ T with C i t,v t*cutPower a (r t) m d (w i) :=
  moment_of_defect pw pv h (hm.trans_le (Nat.le_add_right _ _)) (power_defect ha hm d r) ha

end GoldbachCircleToolkit.SectionMoment
