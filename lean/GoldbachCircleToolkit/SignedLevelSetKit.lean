/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

A finite layer decomposition turns counts in opposite tails into bounds
on a signed weighted sum. Both the scores and the heights can be real.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite level-set bounds for arbitrary signed data. Equal heights
   always enter together. No approximation of a continuous integral. -/
noncomputable section
open Finset
namespace GoldbachCircleToolkit.SignedLevelSetKit

variable {α : Type*} {I : Finset α} {x f u z : α → ℝ} {l h η c E : ℝ}

/-- Keep all observations with height at least r, including ties. -/
def upper (I : Finset α) (x : α → ℝ) (r : ℝ) := I.filter fun i => r ≤ x i

/-- Sample threshold given by an observed value or the upper bound. -/
def endpoint (I : Finset α) (x : α → ℝ) (h r : ℝ) : Prop :=
  r=h ∨ ∃ i ∈ I, r=x i

/-- Only the positive observed heights and the upper endpoint matter.
    Neither the charges f nor E must be nonnegative. -/
theorem layers (ph : 0 ≤ h) (bounds : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ h)
    (budget : ∀ r, 0 < r → r ≤ h → endpoint I x h r → (∑ i ∈ upper I x r, f i) ≤ E) :
    (∑ i ∈ I, x i * f i) ≤ h*E := by
  classical
  induction I using Finset.strongInductionOn generalizing x h with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e | ne
    · subst I
      rw [sum_empty]
      rcases ph.eq_or_lt with rfl | p
      · rw [zero_mul]
      have b := budget h p le_rfl (.inl rfl)
      simp only [upper,filter_empty,sum_empty] at b
      exact mul_nonneg ph b
    obtain ⟨i,hi,small⟩ := I.exists_min_image x ne
    obtain ⟨lo,hi'⟩ := bounds i hi
    have base : x i * (∑ j ∈ I, f j) ≤ x i * E := by
      rcases lo.eq_or_lt with zero | pos
      · rw [← zero,zero_mul,zero_mul]
      have b := budget (x i) pos hi' (.inr ⟨i,hi,rfl⟩)
      have eq : upper I x (x i) = I := filter_true_of_mem small
      rw [eq] at b
      exact mul_le_mul_of_nonneg_left b lo
    let y := fun j => x j - x i
    have rest : (∑ j ∈ I.erase i, y j * f j) ≤ (h-x i)*E := by
      apply ih (I.erase i) (erase_ssubset hi) (sub_nonneg.mpr hi')
      · intro j hj
        have jmem := (mem_erase.mp hj).2
        exact ⟨sub_nonneg.mpr (small j jmem),sub_le_sub (bounds j jmem).2 le_rfl⟩
      · intro r pr rh edge
        have endp : endpoint I x h (r + x i) := by
          rcases edge with eq|⟨j,hj,eq⟩
          · exact .inl (by linarith)
          · exact .inr ⟨j,(mem_erase.mp hj).2,by rw [eq]; exact sub_add_cancel _ _⟩
        have eq : upper (I.erase i) y r = upper I x (r+x i) := by
          ext j
          simp only [upper,mem_filter,mem_erase,y,le_sub_iff_add_le]
          constructor
          · exact fun hj => ⟨hj.1.2,hj.2⟩
          · intro hj
            exact ⟨⟨fun e => by have a := hj.2; rw [e] at a; linarith, hj.1⟩,hj.2⟩
        rw [eq]
        exact budget _ (by linarith) (by linarith) endp
    have add : (∑ j ∈ I.erase i, y j * f j) = ∑ j ∈ I, y j * f j := by
      rw [←sum_erase_add _ _ hi]
      simp only [y,sub_self,zero_mul,add_zero]
    rw [add] at rest
    simp only [y,sub_mul,sum_sub_distrib,←mul_sum] at rest
    linarith only [rest,base]

/-- Orient the negative tail positively. The score at zero is never used above a positive threshold. -/
def tailSign (v : ℝ) : ℝ := if v ≤ 0 then 1 else -1

/-- Count the negative tail and subtract the count in the opposite tail. -/
def excess (I : Finset α) (z : α → ℝ) (s : ℝ) : ℝ :=
  ((I.filter fun i => z i ≤ -s).card : ℝ) - ((I.filter fun i => s ≤ z i).card : ℝ)

/-- Tail count difference restricted to the upper level set. -/
def levelExcess (I : Finset α) (u z : α → ℝ) (r s : ℝ) := excess (upper I u r) z s

/-- Number of observations retained by the height threshold, cast to the reals. -/
def levelSize (I : Finset α) (u : α → ℝ) (r : ℝ) : ℝ := (upper I u r).card

theorem tailSign_eq {s v : ℝ} (ps : 0 < s) :
    (if s ≤ |v| then tailSign v else 0) =
      (if v ≤ -s then (1:ℝ) else 0) - (if s ≤ v then 1 else 0) := by
  by_cases h : v ≤ 0
  · rw [abs_of_nonpos h,tailSign,ite_eq_left h,ite_eq_right (show ¬ s ≤ v by linarith),
      sub_zero]
    simp only [show s ≤ -v ↔ v ≤ -s by constructor <;> intro r <;> linarith]
  · rw [abs_of_pos (lt_of_not_ge h),tailSign,ite_eq_right h,
      ite_eq_right (show ¬ v ≤ -s by linarith)]
    split <;> ring

theorem sum_tailSign (I : Finset α) (z : α → ℝ) {s : ℝ} (ps : 0 < s) :
    (∑ i ∈ upper I (fun i => |z i|) s, tailSign (z i)) = excess I z s := by
  rw [upper,sum_filter]
  simp only [tailSign_eq ps,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,excess]

theorem threshold_loss {v : ℝ} (pe : 0 ≤ η) :
    -v ≤ η + max (|v|-η) 0 * tailSign v := by
  by_cases h : v ≤ 0
  · rw [abs_of_nonpos h,tailSign,ite_eq_left h,mul_one]
    linarith only [le_max_left (-v-η) (0:ℝ)]
  · rw [abs_of_pos (lt_of_not_ge h),tailSign,ite_eq_right h]
    rcases le_total (v-η) 0 with lo|hi
    · rw [max_eq_right lo]; linarith
    · rw [max_eq_left hi]; linarith

theorem unweighted_bound (low : 0 ≤ η) (high : η ≤ 1) (hz : ∀ i ∈ I, |z i| ≤ 1)
    (budget : ∀ s, η < s → s ≤ 1 → endpoint I (fun i => |z i|) 1 s → excess I z s ≤ E) :
    (∑ i ∈ I, -z i) ≤ η * I.card + (1-η)*E := by
  let x := fun i => max (|z i|-η) 0
  have h : (∑ i ∈ I, x i * tailSign (z i)) ≤ (1-η)*E := by
    apply layers (sub_nonneg.mpr high)
    · intro i hi
      exact ⟨le_max_right _ _,max_le (sub_le_sub (hz i hi) le_rfl) (sub_nonneg.mpr high)⟩
    intro r pr rh edge
    have ps : 0 < r + η := by linarith
    have endp : endpoint I (fun i => |z i|) 1 (r+η) := by
      rcases edge with eq|⟨i,hi,eq⟩
      · exact .inl (by linarith)
      · have h1 : 0 < |z i| - η := by
          by_contra! h'
          rw [show x i = 0 from max_eq_right h'] at eq
          linarith
        rw [show x i = |z i| - η from max_eq_left h1.le] at eq
        exact .inr ⟨i,hi,by linarith⟩
    have eq : upper I x r = upper I (fun i => |z i|) (r+η) := by
      ext i
      simp only [upper,mem_filter,x,le_max_iff,le_sub_iff_add_le,not_le.mpr pr,or_false]
    rw [eq,sum_tailSign I z ps]
    exact budget _ (by linarith) (by linarith) endp
  have l : (∑ i ∈ I, -z i) ≤ ∑ i ∈ I, (η + x i * tailSign (z i)) :=
    sum_le_sum fun _ _ => threshold_loss low
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at l
  linarith only [l,h]

/-- A finite test set. The thresholds depend only on observed values
    and the two upper endpoints. -/
def Test (I : Finset α) (u z : α → ℝ) (l h η c E : ℝ) : Prop :=
  ∀ r, l ≤ r → r ≤ h → endpoint I u h r →
    ∀ s, η < s → s ≤ 1 → endpoint (upper I u r) (fun i => |z i|) 1 s →
      levelExcess I u z r s ≤ c * levelSize I u r + E

/-- Two finite families of threshold tests suffice to bound the signed weighted sum. -/
theorem weighted_bound (pl : 0 ≤ l) (lh : l ≤ h) (low : 0 ≤ η) (high : η ≤ 1)
    (hu : ∀ i ∈ I, l ≤ u i ∧ u i ≤ h) (hz : ∀ i ∈ I, |z i| ≤ 1)
    (test : Test I u z l h η c E) :
    (∑ i ∈ I, -(u i * z i)) ≤ η * (∑ i ∈ I, u i) +
      (1-η) * (c * (∑ i ∈ I, u i) + h*E) := by
  let f := fun i => -z i - (η + (1-η)*c)
  have b : (∑ i ∈ I, u i * f i) ≤ h*((1-η)*E) := by
    apply layers (pl.trans lh) (fun i hi => ⟨pl.trans (hu i hi).1,(hu i hi).2⟩)
    intro r _ rh edge
    have lo : l ≤ r := by
      rcases edge with rfl|⟨i,hi,rfl⟩
      · exact lh
      · exact (hu i hi).1
    have d := unweighted_bound (I:=upper I u r) (z:=z) low high
      (fun i hi => hz i (mem_filter.mp hi).1) (test r lo rh edge)
    unfold levelSize at d
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith only [d]
  simp only [f,mul_sub,mul_neg,sum_sub_distrib,←sum_mul] at b
  linarith only [b]

/-- A version accepting estimates at all thresholds throughout the given intervals. -/
theorem weighted_bound_of_all (pl : 0 ≤ l) (lh : l ≤ h) (low : 0 ≤ η) (high : η ≤ 1)
    (hu : ∀ i ∈ I, l ≤ u i ∧ u i ≤ h) (hz : ∀ i ∈ I, |z i| ≤ 1)
    (test : ∀ r, l ≤ r → r ≤ h → ∀ s, η ≤ s → s ≤ 1 →
       levelExcess I u z r s ≤ c * levelSize I u r + E) :
    (∑ i ∈ I, -(u i * z i)) ≤ η * (∑ i ∈ I, u i) +
      (1-η) * (c * (∑ i ∈ I, u i) + h*E) :=
  weighted_bound pl lh low high hu hz
    (fun r lr rh _ s es sh _ => test r lr rh s es.le sh)

end GoldbachCircleToolkit.SignedLevelSetKit
end
