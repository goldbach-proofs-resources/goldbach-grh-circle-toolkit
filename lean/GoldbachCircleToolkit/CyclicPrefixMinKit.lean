/-
Copyright (c) 2026 ftxj. Released under Apache-2.0.

Minimum forward sums for periodic real sequences.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/- A period starting at i+1 ends at i+M. -/
noncomputable section
open Finset
namespace GoldbachCircleToolkit.CyclicPrefixMinKit

variable {M : ℕ} {C : ℝ}

theorem nonemptyRange (h : 0 < M) : (range M).Nonempty := ⟨0, mem_range.mpr h⟩

/-- Minimum of M consecutive values of S beginning at i. -/
def windowMin (h : 0 < M) (S : ℕ → ℝ) (i : ℕ) : ℝ :=
  (range M).inf' (nonemptyRange h) (fun j => S (i+j))

/-- Positive part of the least change in S over the next one to M steps. -/
def positiveMin (h : 0 < M) (S : ℕ → ℝ) (i : ℕ) : ℝ :=
  max (windowMin h S (i+1) - S i) 0

theorem lower (h : 0 < M) (S : ℕ → ℝ) (i : ℕ) (v : ℝ) :
    v ≤ windowMin h S i ↔ ∀ j < M, v ≤ S (i+j) := by
  constructor
  · intro le j hj
    exact le.trans (Finset.inf'_le _ (mem_range.mpr hj))
  · intro le
    unfold windowMin
    apply Finset.le_inf'
    exact fun j hj => le j (mem_range.mp hj)

theorem at_offset (h : 0 < M) (S : ℕ → ℝ) (i : ℕ) {j : ℕ} (hj : j < M) :
    windowMin h S i ≤ S (i+j) := (lower h S i _).mp le_rfl j hj

theorem at_start (h : 0 < M) (S : ℕ → ℝ) (i : ℕ) : windowMin h S i ≤ S i := by
  simpa only [Nat.add_zero] using at_offset h S i h

theorem bounds (h : 0 < M) (S : ℕ → ℝ) (i : ℕ) :
    0 ≤ positiveMin h S i ∧ positiveMin h S i ≤ max (S (i+1)-S i) 0 :=
  ⟨le_max_right _ _, max_le_max (sub_le_sub_right (at_start h S _) _) le_rfl⟩

theorem shift (h : 0 < M) (S : ℕ → ℝ) (per : ∀ i, S (i+M) = S i + C)
    (i : ℕ) : windowMin h S (i+M) = windowMin h S i + C := by
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    refine (lower h S i _).mpr fun j hj => ?_
    apply sub_le_iff_le_add.mpr
    rw [←per, Nat.add_right_comm i j M]
    exact at_offset h S (i+M) hj
  · refine (lower h S (i+M) _).mpr fun j hj => ?_
    rw [Nat.add_right_comm i M j, per]
    exact add_le_add_left (at_offset h S i hj) _

theorem recur (h : 0 < M) (S : ℕ → ℝ) (per : ∀ i, S (i+M) = S i + C)
    (hc : 0 ≤ C) (i : ℕ) : windowMin h S i = min (S i) (windowMin h S (i+1)) := by
  apply le_antisymm
  · refine le_min (at_start h S i) ((lower h S (i+1) _).mpr fun j hj => ?_)
    by_cases lt : j+1 < M
    · rw [Nat.add_right_comm i 1 j, Nat.add_assoc]
      exact at_offset h S i lt
    · rw [show i+1+j=i+M by omega, per]
      exact (at_start h S i).trans (le_add_of_nonneg_right hc)
  · refine (lower h S i _).mpr fun j hj => ?_
    cases j with
    | zero => exact min_le_left _ _
    | succ j =>
      rw [show i+j.succ=i+1+j by omega]
      exact (min_le_right _ _).trans (at_offset h S (i+1) (by omega))

theorem increment (h : 0 < M) (S : ℕ → ℝ) (per : ∀ i, S (i+M) = S i + C)
    (hc : 0 ≤ C) (i : ℕ) : positiveMin h S i = windowMin h S (i+1) - windowMin h S i := by
  rw [positiveMin, recur h S per hc i]
  rcases le_total (S i) (windowMin h S (i+1)) with le|le
  · rw [min_eq_left le, max_eq_left (sub_nonneg.mpr le)]
  · rw [min_eq_right le, max_eq_right (sub_nonpos.mpr le), sub_self]

/-- A shift by one period adds C to S. The sum of the positive minima
    over a period is exactly the positive part of C. -/
theorem total (h : 0 < M) (S : ℕ → ℝ) (per : ∀ i, S (i+M) = S i + C) :
    (∑ i ∈ range M, positiveMin h S i) = max C 0 := by
  rcases le_total 0 C with hc|hc
  · have telesc (n : ℕ) : (∑ i ∈ range n, positiveMin h S i) = windowMin h S n - windowMin h S 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, increment h S per hc]; linarith
    have endpt := shift h S per 0
    rw [zero_add] at endpt
    rw [telesc, endpt, max_eq_left hc]
    linarith
  · rw [max_eq_right hc]
    refine sum_eq_zero fun i _ => ?_
    have last := at_offset h S (i+1) (show M-1 < M by omega)
    rw [show i+1+(M-1)=i+M by omega, per] at last
    exact max_eq_right (sub_nonpos.mpr (last.trans (add_le_of_nonpos_right hc)))

def partialSum (g : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, g j

theorem forward (g : ℕ → ℝ) (i n : ℕ) :
    partialSum g (i+n) - partialSum g i = ∑ j ∈ range n, g (i+j) := by
  unfold partialSum
  rw [sum_range_add, add_sub_cancel_left]

/-- Express each change of cumulative sums using the corresponding nonempty initial segment. -/
theorem spec (h : 0 < M) (g : ℕ → ℝ) (i : ℕ) :
    positiveMin h (partialSum g) i =
      max ((range M).inf' (nonemptyRange h)
        (fun n => ∑ j ∈ range (n+1), g (i+j))) 0 := by
  unfold positiveMin
  congr 1
  apply le_antisymm
  · apply Finset.le_inf'
    intro n hn
    rw [←forward, show i+(n+1)=i+1+n by omega]
    exact sub_le_sub_right (at_offset h _ _ (mem_range.mp hn)) _
  · apply le_sub_iff_add_le.mpr
    refine (lower h _ (i+1) _).mpr fun n hn => ?_
    apply le_sub_iff_add_le.mp
    rw [show i+1+n=i+(n+1) by omega, forward]
    exact inf'_le _ (mem_range.mpr hn)

/-- Sum the positive minima over every cyclic start. The second assertion
    bounds each contribution by the positive part of the first term. -/
theorem cyclic (h : 0 < M) (g : ℕ → ℝ) (period : ∀ j, g (j+M) = g j) :
    (∑ i ∈ range M, positiveMin h (partialSum g) i) = max (∑ j ∈ range M, g j) 0 ∧
    ∀ i, 0 ≤ positiveMin h (partialSum g) i ∧ positiveMin h (partialSum g) i ≤ max (g i) 0 := by
  constructor
  · apply total
    intro i
    unfold partialSum
    rw [Nat.add_comm i M, sum_range_add, add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by rw [Nat.add_comm, period]
  · intro i
    simpa only [partialSum, sum_range_succ, add_sub_cancel_left] using bounds h (partialSum g) i

end GoldbachCircleToolkit.CyclicPrefixMinKit
