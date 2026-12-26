/-
Copyright (c) 2026 QianYitai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QianYitai

Original Mathlib formalization with GPT-6 in Codex.
Main results are SignedProducts.lower and SignedProducts.lower_of_empty_mem.
-/
import Mathlib

/-!
# Signed products on a finite downward-closed family

For real weights w indexed by a finite ground set U, let c be the sum of
their negative parts. The signed sum of the monomials indexed by a
downward-closed family is at least (1 - c) times the positive mass.
When the family contains the empty set and c ≤ 1 this gives the lower
bound 1 - c. A family consisting of the empty set and the singletons
attains this second bound for nonpositive weights.

Each negative product has a negative factor whose deletion leaves
a positive predecessor. For a fixed deleted index, the deletion map
is injective on sets containing that index.
-/

namespace GoldbachCircleToolkit.SignedProducts
open Finset
noncomputable section

variable {ι : Type*}

/-- Positive part of a monomial. -/
def gain (w : ι → ℝ) (s : Finset ι) : ℝ := max (∏ i ∈ s, w i) 0

/-- Negative part of a monomial, with positive sign. -/
def loss (w : ι → ℝ) (s : Finset ι) : ℝ := max (-(∏ i ∈ s, w i)) 0

/-- Negative part of a single weight. -/
def cost (w : ι → ℝ) (i : ι) : ℝ := max (-w i) 0

lemma gain_nonneg (w : ι → ℝ) (s : Finset ι) : 0 ≤ gain w s := le_max_right _ _
lemma cost_nonneg (w : ι → ℝ) (i : ι) : 0 ≤ cost w i := le_max_right _ _

lemma split (w : ι → ℝ) (s : Finset ι) :
    (∏ i ∈ s, w i) = gain w s - loss w s := by
  unfold gain loss
  rcases le_total 0 (∏ i ∈ s, w i) with h|h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

variable [DecidableEq ι]

/-- A negative monomial is covered by its one-element deletions. -/
lemma charge (w : ι → ℝ) {s U : Finset ι} (hs : s ⊆ U) :
    loss w s ≤ ∑ i ∈ U, if i ∈ s then cost w i * gain w (s.erase i) else 0 := by
  let f (i : ι) := if i ∈ s then cost w i * gain w (s.erase i) else 0
  have h₀ : ∀ i, 0 ≤ f i := by
    intro i
    unfold f
    split
    · exact mul_nonneg (cost_nonneg w i) (gain_nonneg w _)
    · exact le_rfl
  by_cases hp : 0 ≤ ∏ i ∈ s, w i
  · rw [loss, max_eq_right (neg_nonpos.mpr hp)]
    exact sum_nonneg (fun i _ => h₀ i)
  have hi : ∃ i ∈ s, w i < 0 := by
    by_contra! hn
    exact hp (prod_nonneg hn)
  obtain ⟨i,hi,hwi⟩ := hi
  refine le_trans ?_ (single_le_sum (f := f) (fun i _ => h₀ i) (hs hi))
  rw [loss,max_eq_left (neg_nonneg.mpr (le_of_not_ge hp)), ← mul_prod_erase s w hi,
    show f i = cost w i * gain w (s.erase i) by simp [f,hi], cost, max_eq_left (by linarith),
    ← neg_mul]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)

/-- At fixed index, erasure on the sets containing it has no collisions. -/
lemma erased_sum {F : Finset (Finset ι)} (hdown : ∀ s ∈ F, ∀ i ∈ s, s.erase i ∈ F)
    (w : ι → ℝ) (i : ι) :
    (∑ s ∈ F, if i ∈ s then cost w i * gain w (s.erase i) else 0) ≤
      cost w i * ∑ s ∈ F, gain w s := by
  rw [← sum_filter, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (cost_nonneg _ _)
  let T := F.filter (fun s => i ∈ s)
  have hinj : Set.InjOn (fun s : Finset ι => s.erase i) (T : Set (Finset ι)) := by
    intro s hs t ht he
    have hs' := (mem_filter.mp hs).2
    have ht' := (mem_filter.mp ht).2
    have h := congrArg (fun u : Finset ι => insert i u) he
    simpa only [insert_erase hs', insert_erase ht'] using h
  have hsub : T.image (fun s => s.erase i) ⊆ F := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact hdown t (mem_filter.mp ht).1 i (mem_filter.mp ht).2
  have h := sum_le_sum_of_subset_of_nonneg hsub
    (f := gain w) (fun s _ _ => gain_nonneg w s)
  rw [sum_image hinj] at h
  exact h

/-- Lower bound relative to the total positive mass. No sign condition on the weights. -/
theorem lower {F : Finset (Finset ι)} {U : Finset ι}
    (hU : ∀ s ∈ F, s ⊆ U) (hdown : ∀ s ∈ F, ∀ i ∈ s, s.erase i ∈ F)
    (w : ι → ℝ) :
    (1 - ∑ i ∈ U, cost w i) * (∑ s ∈ F, gain w s) ≤ ∑ s ∈ F, ∏ i ∈ s, w i := by
  have hl := sum_le_sum (fun s hs => charge w (hU s hs))
  rw [sum_comm (s := F)] at hl
  have h := hl.trans (sum_le_sum (fun i (_ : i ∈ U) => erased_sum hdown w i))
  rw [← sum_mul] at h
  have he : (∑ s ∈ F, ∏ i ∈ s, w i) = ∑ s ∈ F, (gain w s - loss w s) :=
    sum_congr rfl (fun s _ => split w s)
  rw [he, sum_sub_distrib]
  linarith

/-- The constant monomial supplies a unit of positive mass.
This applies in particular to any nonempty downward-closed family. -/
theorem lower_of_empty_mem {F : Finset (Finset ι)} {U : Finset ι}
    (hU : ∀ s ∈ F, s ⊆ U) (hdown : ∀ s ∈ F, ∀ i ∈ s, s.erase i ∈ F)
    (h0 : ∅ ∈ F) (w : ι → ℝ) (hc : ∑ i ∈ U, cost w i ≤ 1) :
    1 - ∑ i ∈ U, cost w i ≤ ∑ s ∈ F, ∏ i ∈ s, w i := by
  have hg : 1 ≤ ∑ s ∈ F, gain w s := by
    refine le_trans ?_ (single_le_sum (f := gain w) (fun s _ => gain_nonneg _ _) h0)
    simp [gain]
  exact (le_mul_of_one_le_right (sub_nonneg.mpr hc) hg).trans (lower hU hdown w)

end
end GoldbachCircleToolkit.SignedProducts
