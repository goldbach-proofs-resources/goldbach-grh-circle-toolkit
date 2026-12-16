/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

Pair subsequences by toggling the final position. The terms that survive
a product cutoff are indexed by the first crossing at that position.
Indices matter even if values repeat. No sorting hypothesis is needed.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.List.Sublists

noncomputable section
open Finset
namespace GoldbachCircleToolkit.FirstCrossKit

/-- Alternating sign by length, including sign one for the empty list. -/
def sign (l : List ℝ) := (-1 : ℝ) ^ l.length

def term (m D : ℝ) (l : List ℝ) :=
  if m * l.prod ≤ D then sign l else 0

/-- Sum over positions, including products that equal the cutoff. -/
def truncated (m D : ℝ) (l : List ℝ) :=
  (l.sublists.map (term m D)).sum

/-- Select the last position p, after the subsequence t of earlier positions. -/
def crossing (m D p : ℝ) (t : List ℝ) :=
  if m * t.prod ≤ D ∧ D < m * t.prod * p then sign (t ++ [p]) else 0

/-- Signed correction over subsequences ending at the last position. -/
def stopped (m D : ℝ) (l : List ℝ) :=
  match l.reverse with
  | [] => (0 : ℝ)
  | p :: rs => (rs.reverse.sublists.map (crossing m D p)).sum

/-- The real indicator of the empty list. -/
def empty (l : List ℝ) := if l = [] then (1 : ℝ) else 0

variable {m D p : ℝ} {t l : List ℝ}

theorem stopped_append (m D p : ℝ) (l : List ℝ) :
    stopped m D (l ++ [p]) = (l.sublists.map (crossing m D p)).sum := by
  simp [stopped]

theorem sign_append (t : List ℝ) (p : ℝ) : sign (t ++ [p]) = -sign t := by
  simp [sign, pow_succ]

/-- All earlier products stay within the cutoff, including ties. -/
theorem first_iff (hm : 0 ≤ m) (ht : ∀ x ∈ t, 1 ≤ x) :
    (m * t.prod ≤ D ∧ D < m * t.prod * p) ↔
    (∀ a b : List ℝ, t = a ++ b → m * a.prod ≤ D) ∧ D < m * (t ++ [p]).prod := by
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  refine and_congr_left fun _ => ⟨?_, fun h => h t [] (List.append_nil _).symm⟩
  intro h a b e
  subst t
  have ha := List.one_le_prod (s := a) fun x hx => ht x (List.mem_append.mpr (.inl hx))
  have hb := List.one_le_prod (s := b) fun x hx => ht x (List.mem_append.mpr (.inr hx))
  rw [List.prod_append, ← mul_assoc] at h
  exact (le_mul_of_one_le_right (mul_nonneg hm (zero_le_one.trans ha)) hb).trans h

theorem crossing_iff (hm : 0 ≤ m) (hl : ∀ x ∈ l, 1 ≤ x) (ht : t ∈ l.sublists) :
    crossing m D p t ≠ 0 ↔
    (∀ a b : List ℝ, t = a ++ b → m * a.prod ≤ D) ∧ D < m * (t ++ [p]).prod := by
  rw [← first_iff hm (fun x hx => hl x ((List.mem_sublists.mp ht).subset hx))]
  unfold crossing
  split
  · rename_i h
    exact iff_of_true (by simp [sign]) h
  · rename_i h
    exact iff_of_false (by simp) h

/-- A single last-position pair, including the crossing remainder. -/
theorem pair (hD : 0 ≤ D) (hp : 1 ≤ p) (t : List ℝ) :
    term m D t + term m D (t ++ [p]) + crossing m D p t = 0 := by
  simp only [term, crossing, sign_append, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one, ← mul_assoc]
  by_cases a : m * t.prod ≤ D
  · rcases le_or_gt (m * t.prod * p) D with b | b
    · simp [a, b, not_lt.mpr b]
    · simp [a, b, not_le.mpr b]
  · have b := (lt_of_not_ge a).trans_le
      (le_mul_of_one_le_right (hD.trans (lt_of_not_ge a).le) hp)
    simp [a, not_le.mpr b]

theorem nonempty (hD : 0 ≤ D) (hp : 1 ≤ p) (l : List ℝ) :
    truncated m D (l ++ [p]) + stopped m D (l ++ [p]) = 0 := by
  rw [truncated, List.sublists_concat, List.map_append, List.sum_append,
    List.map_map, stopped_append, ← List.sum_map_add, ← List.sum_map_add]
  have e : (fun t : List ℝ => term m D t +
      (term m D ∘ fun x => x ++ [p]) t + crossing m D p t) = fun _ => 0 :=
    funext (pair hD hp)
  rw [e]
  simp

/-- Exact finite decomposition for the empty-list indicator. -/
theorem expansion (hm : 0 ≤ m) (h : m ≤ D) (hl : ∀ x ∈ l, 1 ≤ x) :
    empty l = truncated m D l + stopped m D l := by
  induction l using List.reverseRecOn with
  | nil => simp [empty, truncated, stopped, term, sign, h]
  | append_singleton l p _ =>
    rw [nonempty (hm.trans h) (hl p (by simp))]
    simp [empty]

variable {ι : Type*} {s : Finset ι} {M D₀ : ι → ℝ} {L : ι → List ℝ}

/-- Row-specific initial products, thresholds and arbitrary signed row weights. -/
theorem weighted (w : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ M i) (h : ∀ i ∈ s, M i ≤ D₀ i)
    (hl : ∀ i ∈ s, ∀ x ∈ L i, 1 ≤ x) :
    (∑ i ∈ s, w i * empty (L i)) =
    (∑ i ∈ s, w i * truncated (M i) (D₀ i) (L i)) +
    (∑ i ∈ s, w i * stopped (M i) (D₀ i) (L i)) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [expansion (hm i hi) (h i hi) (hl i hi), mul_add]

end GoldbachCircleToolkit.FirstCrossKit
end
