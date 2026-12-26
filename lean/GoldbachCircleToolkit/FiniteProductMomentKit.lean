/-
Copyright (c) 2026 QianYitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QianYitai

Original Mathlib formalization with GPT-6 in Codex.
-/
import Mathlib

/-!
# First moments of finite product expansions

Expand a product of (1 + xᵢ) by subsets. For an additive cost z the
first moment is the full product times the sum of zᵢ xᵢ/(1+xᵢ).
The identity allows negative coefficients. The two truncation lemmas
give a retained-mass estimate for nonnegative weights and an absolute
tail estimate for signed weights.
-/

namespace GoldbachCircleToolkit.FiniteProductMoment
open Finset
noncomputable section
open scoped Classical

variable {ι : Type*} {s : Finset ι} {x z : ι → ℝ}

def weight (x : ι → ℝ) (s : Finset ι) := ∏ i ∈ s, x i
def full (x : ι → ℝ) (s : Finset ι) := ∏ i ∈ s, (1 + x i)
def location (z : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, z i
def moment (x z : ι → ℝ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, weight x t * location z t

lemma insert_sum {i : ι} (hi : i ∉ s) (f : Finset ι → ℝ) :
    (∑ t ∈ (insert i s).powerset, f t) =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert i t) := by
  have hn : ∀ t ∈ s.powerset, i ∉ t := fun t ht h => hi (mem_powerset.mp ht h)
  have hd : Disjoint s.powerset (s.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro t ht h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact hn _ ht (mem_insert_self _ _)
  have h₁ : Set.InjOn (insert i) (↑s.powerset : Set (Finset ι)) := by
    intro t ht u hu h
    have h' := congrArg (fun v : Finset ι => v.erase i) h
    simpa only [erase_insert (hn _ ht),erase_insert (hn _ hu)] using h'
  rw [powerset_insert,sum_union hd,sum_image h₁]

lemma total (x : ι → ℝ) (s : Finset ι) :
    ∑ t ∈ s.powerset, weight x t = full x s := (prod_one_add _).symm

lemma insert_moment {i : ι} (hi : i ∉ s) (x z : ι → ℝ) :
    moment x z (insert i s) = (1+x i)*moment x z s + x i*z i*full x s := by
  rw [moment,insert_sum hi]
  have h : ∀ t ∈ s.powerset, weight x (insert i t) * location z (insert i t) =
      x i * (weight x t * location z t) + x i*z i*weight x t := by
    intro t ht
    have hn : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    unfold weight location
    rw [prod_insert hn,sum_insert hn]
    ring
  rw [sum_congr rfl h,sum_add_distrib,← mul_sum,← mul_sum,total]
  unfold moment
  ring

theorem formula (z : ι → ℝ) (h : ∀ i ∈ s, 1+x i ≠ 0) :
    moment x z s = full x s * ∑ i ∈ s, x i/(1+x i) * z i := by
  induction s using Finset.induction_on with
  | empty => simp [moment,location]
  | @insert i s hi ih =>
    have h₁ := h i (mem_insert_self i s)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [insert_moment hi,h₂,full,full,prod_insert hi,sum_insert hi]
    field_simp
    ring

theorem left_mass {a T : ℝ} (hT : 0 < T)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (h : ∑ i ∈ s, x i/(1+x i) * z i ≤ a*T) :
    (1-a) * full x s ≤ ∑ t ∈ s.powerset with location z t ≤ T, weight x t := by
  have hp : 0 ≤ full x s := prod_nonneg (fun i hi => add_nonneg zero_le_one (hx i hi))
  have h₁ := mul_le_mul_of_nonneg_left h hp
  rw [← formula z (fun i hi => (add_pos_of_pos_of_nonneg zero_lt_one (hx i hi)).ne')] at h₁
  have h₂ : ∀ t ∈ s.powerset,
      T * weight x t - weight x t * location z t ≤
        T * (if location z t ≤ T then weight x t else 0) := by
    intro t ht
    have hsub := mem_powerset.mp ht
    have hw : 0 ≤ weight x t := prod_nonneg (fun i hi => hx i (hsub hi))
    have hl : 0 ≤ location z t := sum_nonneg (fun i hi => hz i (hsub hi))
    split
    · linarith only [mul_nonneg hw hl]
    · rename_i hn
      linarith only [mul_le_mul_of_nonneg_left (not_le.mp hn).le hw]
  have h₃ := sum_le_sum h₂
  rw [sum_sub_distrib,← mul_sum,← mul_sum,total,← sum_filter] at h₃
  unfold moment at h₁
  apply (mul_le_mul_iff_right₀ hT).mp
  linarith only [h₁,h₃]

/-- Truncate by an additive cost, allowing signs in the products. -/
def cutoff (x z : ι → ℝ) (s : Finset ι) (T : ℝ) :=
  ∑ t ∈ s.powerset with location z t ≤ T, weight x t

/-- With nonnegative individual costs the discarded signed mass is
controlled by the first moment for the absolute weights. -/
theorem absolute_tail (x : ι → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    T * |full x s - cutoff x z s T| ≤
      full (fun i => |x i|) s * ∑ i ∈ s, |x i|/(1+|x i|) * z i := by
  rw [← formula z (x:=fun i => |x i|) (fun i _ => by positivity), ← total,cutoff,
    sum_filter,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hT) ?_
  rw [mul_sum,moment]
  refine sum_le_sum (fun t ht => ?_)
  have hw : weight (fun i => |x i|) t = |weight x t| := by
    rw [weight,weight,Finset.abs_prod]
  rw [hw]
  split
  · rw [sub_self,abs_zero,mul_zero]
    exact mul_nonneg (abs_nonneg _) (sum_nonneg (fun i hi => hz i (mem_powerset.mp ht hi)))
  · rename_i hn
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (not_le.mp hn).le (abs_nonneg _)

end
end GoldbachCircleToolkit.FiniteProductMoment
