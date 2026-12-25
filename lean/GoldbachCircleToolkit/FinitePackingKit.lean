/-
Finite packing with two capacities and a bound on the unused space.

Adapted from Compressed.greedy in TailBalance.lean and Compressed.Price.lengths
in Regular.lean by @vege114514 (Goldbach-Proofs, PR #11384).
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ea9979e591f37e44d600f4aecd85e29d1fb0379c

This version uses list sums directly, places the remainder last and allows
any linearly ordered type to index the intervals.

Copyright 2026 vege114514

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

namespace GoldbachCircleToolkit.FinitePacking

variable {α : Type*}

/-- Maximum of zero and the excess of a scaled weight over the total weight
strictly to its right. The order of the list matters. -/
noncomputable def tailExcess (v : α → ℝ) (c : ℝ) : List α → ℝ
  | [] => 0
  | i :: xs => max (c * v i - (xs.map v).sum) (tailExcess v c xs)

set_option maxHeartbeats 900000 in
/-- Read the list in order, trying capacity `A` first and then `B`.
If any item misses the first list, the unused space there is bounded by
`tailExcess v 1 xs`. If an item misses both lists, the combined unused
space is bounded by `tailExcess v 2 xs`. No sorting hypothesis is needed. -/
theorem exists_partition_with_tail_bounds (v : α → ℝ) (xs : List α)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    ∃ p q r : List α, xs.Perm (p ++ q ++ r) ∧
      (p.map v).sum ≤ A ∧ (q.map v).sum ≤ B ∧
      (q = [] ∧ r = [] ∨ A - (p.map v).sum ≤ tailExcess v 1 xs) ∧
      (r = [] ∨ A - (p.map v).sum + (B - (q.map v).sum) ≤ tailExcess v 2 xs) := by
  induction xs generalizing A B with
  | nil => exact ⟨[], [], [], List.Perm.nil, by simpa, by simpa, .inl ⟨rfl, rfl⟩, .inl rfl⟩
  | cons i xs ih =>
    by_cases h₁ : v i ≤ A
    · obtain ⟨p, q, r, perm, hp, hq, firstBound, bothBound⟩ :=
        ih (A := A - v i) (by linarith) hb
      refine ⟨i :: p, q, r, perm.cons _, ?_, hq, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons]
        linarith
      · exact firstBound.imp_right fun h => by
          rw [List.map_cons, List.sum_cons, tailExcess]
          exact le_max_of_le_right (by linarith)
      · exact bothBound.imp_right fun h => by
          rw [List.map_cons, List.sum_cons, tailExcess]
          exact le_max_of_le_right (by linarith)
    by_cases h₂ : v i ≤ B
    · obtain ⟨p, q, r, perm, hp, hq, firstBound, bothBound⟩ :=
        ih (B := B - v i) ha (by linarith)
      refine ⟨p, i :: q, r, (perm.cons _).trans ?_, hp, ?_, .inr ?_, ?_⟩
      · rw [List.append_assoc, List.append_assoc, List.cons_append]
        exact List.perm_middle.symm
      · rw [List.map_cons, List.sum_cons]
        linarith
      · rw [tailExcess]
        rcases firstBound with ⟨rfl, rfl⟩ | h
        · have he := (perm.map v).sum_eq
          simp only [List.append_nil] at he
          exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right h
      · exact bothBound.imp_right fun h => by
          rw [List.map_cons, List.sum_cons, tailExcess]
          exact le_max_of_le_right (by linarith)
    obtain ⟨p, q, r, perm, hp, hq, firstBound, bothBound⟩ := ih ha hb
    have he := (perm.map v).sum_eq
    simp only [List.map_append, List.sum_append] at he
    refine ⟨p, q, i :: r, (perm.cons _).trans List.perm_middle.symm, hp, hq, .inr ?_, .inr ?_⟩
    · rw [tailExcess]
      rcases firstBound with ⟨rfl, rfl⟩ | h
      · simp only [List.map_nil, List.sum_nil] at he
        exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right h
    · rw [tailExcess]
      rcases bothBound with rfl | h
      · simp only [List.map_nil, List.sum_nil] at he
        exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right h

open Finset

/-- The lengths of ordered intervals in `[a,b]` sum to at most `b - a`.
Adjacent intervals may share an endpoint and zero lengths are allowed. -/
theorem sum_lengths_le_of_ordered {ι : Type*} [LinearOrder ι] {S : Finset ι}
    (f g : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ i ∈ S, a ≤ f i ∧ f i ≤ g i ∧ g i ≤ b)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j → g i ≤ f j) :
    ∑ i ∈ S, (g i - f i) ≤ b - a := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => rw [sum_empty]; exact sub_nonneg.mpr hab
  | insert i S hi ih =>
    have hn : i ∉ S := fun he => (hi i he).false
    have hv := h i (mem_insert_self _ _)
    have hh (j) (hj : j ∈ S) : j ∈ insert i S := mem_insert_of_mem hj
    have hl := ih hv.1 (fun j hj =>
      ⟨(h _ (hh j hj)).1, (h _ (hh j hj)).2.1,
        hsep _ (hh j hj) i (mem_insert_self _ _) (hi j hj)⟩)
      (fun j hj k hk => hsep j (hh j hj) k (hh k hk))
    rw [sum_insert hn]
    linarith only [hl, hv.2.2]

end GoldbachCircleToolkit.FinitePacking
