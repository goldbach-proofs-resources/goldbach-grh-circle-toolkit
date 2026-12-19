/-
Copyright (c) 2026 xsyg490423. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.

An exact-degree-four leaf extension for a given projected-rainbow six-cycle.
Adapted and consolidated from the author's verified proof at
https://github.com/xsyg490423/erdos811-rainbow-leaf-extension/commit/fa5012ff8cba74e176f179c762b048ac1e79cee9.
It uses Mathlib's Hall marriage theorem and finite counting APIs. It does not
prove the existence of the core cycle or solve the full Erdős #811 problem.
-/


import GoldbachCircleToolkit.PairBalancedLeafKit
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators



/- Consolidated from DegreeFourHall.lean. -/

namespace GoldbachCircleToolkit.DegreeFourHall

open Finset

variable {α : Type*} [DecidableEq α]

/-- The sum of pairwise intersections, counting each unordered pair once. -/
def pairOverlap (A : Fin 6 → Finset α) (s : Finset (Fin 6)) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then (A i ∩ A j).card else 0

/-- The union of a finite family is no larger than the sum of its members. -/
lemma card_biUnion_le_sum (A : Fin 6 → Finset α) (s : Finset (Fin 6)) :
    (s.biUnion A).card ≤ ∑ i ∈ s, (A i).card := by
  exact Finset.card_biUnion_le

/-- Bonferroni's first lower bound: pairwise intersections account for the
excess of the sum of cardinalities over the cardinality of the union. -/
lemma sum_card_le_card_biUnion_add_pairOverlap
    (A : Fin 6 → Finset α) (s : Finset (Fin 6)) :
    (∑ i ∈ s, (A i).card) ≤ (s.biUnion A).card + pairOverlap A s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairOverlap]
  | @insert a s ha ih =>
      have hpair : pairOverlap A (insert a s) =
          pairOverlap A s + ∑ i ∈ s, (A a ∩ A i).card := by
        have hsplit : pairOverlap A (insert a s) =
            pairOverlap A s +
              (∑ i ∈ s, if i < a then (A i ∩ A a).card else 0) +
              (∑ i ∈ s, if a < i then (A a ∩ A i).card else 0) := by
          simp [pairOverlap, ha, Finset.sum_add_distrib, add_assoc]; omega
        calc
          pairOverlap A (insert a s) = pairOverlap A s +
              ((∑ i ∈ s, if i < a then (A i ∩ A a).card else 0) +
                ∑ i ∈ s, if a < i then (A a ∩ A i).card else 0) := by
            rw [hsplit]
            omega
          _ = pairOverlap A s +
              ∑ i ∈ s,
                ((if i < a then (A i ∩ A a).card else 0) +
                  (if a < i then (A a ∩ A i).card else 0)) := by
            rw [← Finset.sum_add_distrib]
          _ = pairOverlap A s + ∑ i ∈ s, (A a ∩ A i).card := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ a := by
              intro h
              exact ha (h ▸ hi)
            rcases lt_or_gt_of_ne hne with hia | hai
            · simp [hia, not_lt_of_ge hia.le, Finset.inter_comm]
            · simp [hai, not_lt_of_ge hai.le]
      rw [hpair, Finset.sum_insert ha, Finset.biUnion_insert]
      have hle : ((A a) ∩ s.biUnion A).card ≤ ∑ i ∈ s, (A a ∩ A i).card := by
        calc
          ((A a) ∩ s.biUnion A).card = (s.biUnion fun i => A a ∩ A i).card := by
            congr 1
            ext x
            simp [and_left_comm]
          _ ≤ ∑ i ∈ s, (A a ∩ A i).card := Finset.card_biUnion_le
      have hcard := Finset.card_union_add_card_inter (A a) (s.biUnion A)
      omega

/-- The number of unordered pairs of indices in a subset of the six rows. -/
def indexPairs (s : Finset (Fin 6)) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then 1 else 0

private lemma twice_card_le_indexPairs_add_three :
    ∀ s : Finset (Fin 6), 2 * s.card ≤ indexPairs s + 3 := by
  decide

/-- Double-count all memberships by the point that occurs in the sets. -/
lemma sum_card_eq_sum_multiplicity
    (A : Fin 6 → Finset α) (s : Finset (Fin 6)) :
    (∑ i ∈ s, (A i).card) =
      ∑ x ∈ s.biUnion A, (s.filter fun i => x ∈ A i).card := by
  rw [Finset.sum_card_eq_sum_biUnion_card A s]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  ext i
  simp

/-- Double-count each pairwise intersection by its common point. -/
lemma pairOverlap_eq_sum_indexPairs
    (A : Fin 6 → Finset α) (s : Finset (Fin 6)) :
    pairOverlap A s =
      ∑ x ∈ s.biUnion A, indexPairs (s.filter fun i => x ∈ A i) := by
  classical
  have hc (i : Fin 6) (hi : i ∈ s) (j : Fin 6) (hj : j ∈ s) :
      (A i ∩ A j).card =
        ∑ x ∈ s.biUnion A, if x ∈ A i ∧ x ∈ A j then 1 else 0 := by
    have he : ((s.biUnion A).filter fun x => x ∈ A i ∧ x ∈ A j) = A i ∩ A j := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨Finset.mem_biUnion.mpr ⟨i, hi, h.1⟩, h⟩
    rw [← he]
    simp
  unfold pairOverlap
  calc
    (∑ i ∈ s, ∑ j ∈ s, if i < j then (A i ∩ A j).card else 0) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ x ∈ s.biUnion A,
          if i < j ∧ x ∈ A i ∧ x ∈ A j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hij : i < j
      · simp only [hij, ite_true, true_and, hc i hi j hj]
      · simp [hij]
    _ = ∑ x ∈ s.biUnion A, ∑ i ∈ s, ∑ j ∈ s,
          if i < j ∧ x ∈ A i ∧ x ∈ A j then 1 else 0 := by
      calc
        _ = ∑ i ∈ s, ∑ x ∈ s.biUnion A, ∑ j ∈ s,
            if i < j ∧ x ∈ A i ∧ x ∈ A j then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = ∑ x ∈ s.biUnion A, indexPairs (s.filter fun i => x ∈ A i) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [indexPairs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hxi : x ∈ A i
      · simp only [hxi, ite_true]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hxj : x ∈ A j <;> by_cases hij : i < j <;> simp [*]
      · simp [hxi]

/-- A second overlap bound, obtained from an elementary quadratic inequality
for the multiplicity of each point. -/
lemma twice_sum_card_le_pairOverlap_add_three_card_biUnion
    (A : Fin 6 → Finset α) (s : Finset (Fin 6)) :
    2 * (∑ i ∈ s, (A i).card) ≤
      pairOverlap A s + 3 * (s.biUnion A).card := by
  rw [sum_card_eq_sum_multiplicity, pairOverlap_eq_sum_indexPairs]
  calc
    2 * (∑ x ∈ s.biUnion A, (s.filter fun i => x ∈ A i).card) =
        ∑ x ∈ s.biUnion A, 2 * (s.filter fun i => x ∈ A i).card := by
      rw [Finset.mul_sum]
    _ ≤ ∑ x ∈ s.biUnion A, (indexPairs (s.filter fun i => x ∈ A i) + 3) := by
      apply Finset.sum_le_sum
      intro x hx
      exact twice_card_le_indexPairs_add_three _
    _ = (∑ x ∈ s.biUnion A, indexPairs (s.filter fun i => x ∈ A i)) +
        3 * (s.biUnion A).card := by
      simp [Finset.sum_add_distrib, Nat.mul_comm]

lemma pairOverlap_mono (A : Fin 6 → Finset α)
    {s t : Finset (Fin 6)} (hst : s ⊆ t) :
    pairOverlap A s ≤ pairOverlap A t := by
  unfold pairOverlap
  calc
    (∑ i ∈ s, ∑ j ∈ s, if i < j then (A i ∩ A j).card else 0) ≤
        ∑ i ∈ t, ∑ j ∈ s, if i < j then (A i ∩ A j).card else 0 :=
      Finset.sum_le_sum_of_subset hst
    _ ≤ ∑ i ∈ t, ∑ j ∈ t, if i < j then (A i ∩ A j).card else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset hst

/-- A six-set family of sizes four minus its defects has a system of distinct
representatives whenever its overlap-defect score is at most 24. -/
theorem exists_sdr_of_score_le_twenty_four
    (A : Fin 6 → Finset α) (b : Fin 6 → ℕ)
    (hb : ∀ i, b i ≤ 3)
    (hcard : ∀ i, (A i).card = 4 - b i)
    (hscore : pairOverlap A Finset.univ + 4 * (∑ i, b i) ≤ 24) :
    ∃ f : Fin 6 → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro s
  by_contra! hfail
  have hs6 : s.card ≤ 6 := by simpa using s.card_le_univ
  have hsub : s ⊆ (Finset.univ : Finset (Fin 6)) := Finset.subset_univ _
  have hp := pairOverlap_mono A hsub
  have ht : (∑ i ∈ s, b i) ≤ ∑ i, b i := Finset.sum_le_sum_of_subset hsub
  have hscoreS : pairOverlap A s + 4 * (∑ i ∈ s, b i) ≤ 24 := by omega
  have hsum : (∑ i ∈ s, (A i).card) + (∑ i ∈ s, b i) = 4 * s.card := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i ∈ s, ((A i).card + b i)) = ∑ i ∈ s, 4 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcard i]
        have := hb i
        omega
      _ = 4 * s.card := by simp [Nat.mul_comm]
  have hbonf := sum_card_le_card_biUnion_add_pairOverlap A s
  have htwo := twice_sum_card_le_pairOverlap_add_three_card_biUnion A s
  have hsize (i : Fin 6) (hi : i ∈ s) : (A i).card ≤ (s.biUnion A).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  have hsmall : s.card * (5 - s.card) ≤ ∑ i ∈ s, b i := by
    calc
      s.card * (5 - s.card) = ∑ i ∈ s, (5 - s.card) := by simp
      _ ≤ ∑ i ∈ s, b i := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := hcard i
        have hs := hsize i hi
        have hb' := hb i
        omega
  have hbSum : (∑ i ∈ s, b i) ≤ 3 * s.card := by
    calc
      (∑ i ∈ s, b i) ≤ ∑ i ∈ s, 3 := Finset.sum_le_sum fun i _ => hb i
      _ = 3 * s.card := by simp [Nat.mul_comm]
  interval_cases h : s.card <;> simp_all <;> omega

end GoldbachCircleToolkit.DegreeFourHall



/- Consolidated from DegreeFourOverlap.lean. -/

namespace GoldbachCircleToolkit.DegreeFourHall

open Finset

variable {α : Type*} [DecidableEq α]

/-- Two rows of disjoint color lists have at most twenty-four cross incidences. -/
lemma cross_row_overlap_le_twenty_four
    (A B : Fin 6 → Finset α)
    (hB : ∀ i k, i ≠ k → Disjoint (B i) (B k))
    (hA : ∀ i, (A i).card ≤ 4) :
    (∑ i : Fin 6, ∑ k : Fin 6, (A i ∩ B k).card) ≤ 24 := by
  classical
  have hrow (i : Fin 6) : (∑ k : Fin 6, (A i ∩ B k).card) ≤ 4 := by
    have hp : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
        (fun k => A i ∩ B k) := by
      intro k hk l hl hkl
      apply Finset.disjoint_left.mpr
      intro x hxk hxl
      exact Finset.disjoint_left.mp (hB k l hkl)
        (Finset.mem_inter.mp hxk).2 (Finset.mem_inter.mp hxl).2
    have hs : univ.biUnion (fun k => A i ∩ B k) ⊆ A i := by
      intro x hx
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hk).1
    calc
      (∑ k : Fin 6, (A i ∩ B k).card) =
          (univ.biUnion (fun k => A i ∩ B k)).card := by
        simpa using (Finset.card_biUnion hp).symm
      _ ≤ (A i).card := Finset.card_le_card hs
      _ ≤ 4 := hA i
  calc
    (∑ i : Fin 6, ∑ k : Fin 6, (A i ∩ B k).card) ≤
        ∑ _i : Fin 6, (4 : ℕ) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = 24 := by simp

/-- All unordered pairs of rows have at most 360 cross incidences. -/
lemma total_cross_overlap_le_three_hundred_sixty
    (A : Fin 6 → Fin 6 → Finset α)
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hcard : ∀ j i, (A j i).card ≤ 4) :
    (∑ j : Fin 6, ∑ k : Fin 6,
      if j < k then ∑ i : Fin 6, ∑ l : Fin 6, (A j i ∩ A k l).card else 0) ≤ 360 := by
  calc
    _ ≤ ∑ j : Fin 6, ∑ k : Fin 6, if j < k then (24 : ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : j < k
      · simp only [h, ite_true]
        exact cross_row_overlap_le_twenty_four (A j) (A k) (hdisj k) (hcard j)
      · simp [h]
    _ = 360 := by decide

end GoldbachCircleToolkit.DegreeFourHall



/- Consolidated from SixPermutationCounts.lean. -/

namespace GoldbachCircleToolkit.SixPermutationCounts

open Finset

/-- A computable enumeration of all permutations on the six color indices. -/
def allPerms : Finset (Equiv.Perm (Fin 6)) := permsOfFinset Finset.univ

@[simp] lemma mem_allPerms (p : Equiv.Perm (Fin 6)) : p ∈ allPerms := by
  simp [allPerms, mem_perms_of_finset_iff]

@[simp] lemma allPerms_card : allPerms.card = 720 := by
  rw [allPerms, card_perms_of_finset]
  rfl

lemma card_filter_trans (t : Equiv.Perm (Fin 6))
    (P : Equiv.Perm (Fin 6) → Prop) [DecidablePred P] :
    (allPerms.filter (fun p => P (p.trans t))).card = (allPerms.filter P).card := by
  classical
  apply Finset.card_bij (fun p _ => p.trans t)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨mem_allPerms _, (Finset.mem_filter.mp hp).2⟩
  · intro p hp q hq heq
    apply Equiv.ext
    intro x
    exact t.injective (Equiv.congr_fun heq x)
  · intro q hq
    refine ⟨q.trans t.symm, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨mem_allPerms _, ?_⟩
      have heq : (q.trans t.symm).trans t = q := by ext x; simp
      rw [heq]
      exact (Finset.mem_filter.mp hq).2
    · ext x
      simp

lemma single_fiber_eq (j i l : Fin 6) :
    (allPerms.filter (fun p => p j = i)).card =
      (allPerms.filter (fun p => p j = l)).card := by
  have h := card_filter_trans (Equiv.swap i l) (fun p => p j = l)
  have hs (p : Equiv.Perm (Fin 6)) :
      (p.trans (Equiv.swap i l)) j = l ↔ p j = i := by
    change Equiv.swap i l (p j) = l ↔ p j = i
    constructor
    · intro hp
      apply (Equiv.swap i l).injective
      simpa using hp
    · intro hp
      simp [hp]
  simpa only [hs] using h

lemma single_fiber_card (j i : Fin 6) :
    (allPerms.filter (fun p => p j = i)).card = 120 := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := allPerms) (t := (univ : Finset (Fin 6)))
    (f := fun p : Equiv.Perm (Fin 6) => p j) (by intro p hp; exact mem_univ _)
  have heq : (∑ l : Fin 6, (allPerms.filter (fun p => p j = l)).card) =
      6 * (allPerms.filter (fun p => p j = i)).card := by
    calc
      _ = ∑ _l : Fin 6, (allPerms.filter (fun p => p j = i)).card := by
        apply Finset.sum_congr rfl
        intro l hl
        exact single_fiber_eq j l i
      _ = _ := by simp
  rw [allPerms_card, heq] at hsum
  omega

lemma double_fiber_eq (j k i l m : Fin 6) (hil : i ≠ l) (him : i ≠ m) :
    (allPerms.filter (fun p => p j = i ∧ p k = l)).card =
      (allPerms.filter (fun p => p j = i ∧ p k = m)).card := by
  have h := card_filter_trans (Equiv.swap l m) (fun p => p j = i ∧ p k = m)
  have hs (p : Equiv.Perm (Fin 6)) :
      ((p.trans (Equiv.swap l m)) j = i ∧ (p.trans (Equiv.swap l m)) k = m) ↔
        (p j = i ∧ p k = l) := by
    have hfix : Equiv.swap l m i = i := Equiv.swap_apply_of_ne_of_ne hil him
    have hji : Equiv.swap l m (p j) = i ↔ p j = i := by
      constructor
      · intro hp
        exact (Equiv.swap l m).injective (hp.trans hfix.symm)
      · intro hp
        rw [hp]
        exact hfix
    have hkl : Equiv.swap l m (p k) = m ↔ p k = l := by
      have hswap : Equiv.swap l m l = m := Equiv.swap_apply_left l m
      constructor
      · intro hp
        exact (Equiv.swap l m).injective (hp.trans hswap.symm)
      · intro hp
        rw [hp]
        exact hswap
    exact and_congr hji hkl
  simpa only [hs] using h

lemma double_fiber_card (j k i l : Fin 6) (hjk : j ≠ k) (hil : i ≠ l) :
    (allPerms.filter (fun p => p j = i ∧ p k = l)).card = 24 := by
  classical
  let s := allPerms.filter (fun p => p j = i)
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := s) (t := (univ : Finset (Fin 6)).erase i)
    (f := fun p : Equiv.Perm (Fin 6) => p k) (by
      intro p hp
      have hpj := (Finset.mem_filter.mp hp).2
      apply Finset.mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro hpk
      exact hjk (p.injective (hpj.trans hpk.symm)))
  have heq : (∑ m ∈ (univ : Finset (Fin 6)).erase i,
      (s.filter (fun p => p k = m)).card) =
      5 * (allPerms.filter (fun p => p j = i ∧ p k = l)).card := by
    calc
      _ = ∑ _m ∈ (univ : Finset (Fin 6)).erase i,
          (allPerms.filter (fun p => p j = i ∧ p k = l)).card := by
        apply Finset.sum_congr rfl
        intro m hm
        have him : i ≠ m := (Finset.mem_erase.mp hm).1.symm
        simpa only [s, Finset.filter_filter] using double_fiber_eq j k i m l him hil
      _ = _ := by simp
  have hs : s.card = 120 := single_fiber_card j i
  rw [hs, heq] at hsum
  omega

end GoldbachCircleToolkit.SixPermutationCounts



/- Consolidated from DegreeFourAveraging.lean. -/

namespace GoldbachCircleToolkit.DegreeFourHall

open Finset SixPermutationCounts

lemma sum_single_cell (j : Fin 6) (v : Fin 6 → ℕ) :
    (∑ p ∈ allPerms, v (p j)) = 120 * ∑ i, v i := by
  classical
  calc
    _ = ∑ p ∈ allPerms, ∑ i : Fin 6, if p j = i then v i else 0 := by simp
    _ = ∑ i : Fin 6, ∑ p ∈ allPerms, if p j = i then v i else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin 6, 120 * v i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp [single_fiber_card]
    _ = _ := (Finset.mul_sum ..).symm

lemma sum_two_cells_le (j k : Fin 6) (hjk : j ≠ k) (v : Fin 6 → Fin 6 → ℕ) :
    (∑ p ∈ allPerms, v (p j) (p k)) ≤ 24 * ∑ i : Fin 6, ∑ l : Fin 6, v i l := by
  classical
  have hfiber (i l : Fin 6) :
      (allPerms.filter (fun p => p j = i ∧ p k = l)).card ≤ 24 := by
    by_cases hil : i = l
    · subst l
      have he : allPerms.filter (fun p => p j = i ∧ p k = i) = ∅ := by
        ext p
        constructor
        · intro hp
          have hh := (Finset.mem_filter.mp hp).2
          exact (hjk (p.injective (hh.1.trans hh.2.symm))).elim
        · intro hp
          simp at hp
      simp [he]
    · rw [double_fiber_card j k i l hjk hil]
  calc
    _ = ∑ p ∈ allPerms, ∑ i : Fin 6, ∑ l : Fin 6,
        if p j = i ∧ p k = l then v i l else 0 := by simp [ite_and]
    _ = ∑ i : Fin 6, ∑ l : Fin 6, ∑ p ∈ allPerms,
        if p j = i ∧ p k = l then v i l else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin 6, ∑ l : Fin 6, 24 * v i l := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro l hl
      calc
        _ = (allPerms.filter (fun p => p j = i ∧ p k = l)).card * v i l := by
          rw [← Finset.sum_filter]
          simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hfiber i l)
    _ = _ := by simp_rw [← Finset.mul_sum]

variable {α : Type*} [DecidableEq α]

/-- The total overlap of all 720 assignments is at most 8640. -/
lemma sum_assignment_overlap_le
    (A : Fin 6 → Fin 6 → Finset α)
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hcard : ∀ j i, (A j i).card ≤ 4) :
    (∑ p ∈ allPerms, pairOverlap (fun j => A j (p j)) univ) ≤ 8640 := by
  classical
  have ht := total_cross_overlap_le_three_hundred_sixty A hdisj hcard
  calc
    _ = ∑ j : Fin 6, ∑ k : Fin 6, ∑ p ∈ allPerms,
        if j < k then (A j (p j) ∩ A k (p k)).card else 0 := by
      simp only [pairOverlap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ ≤ ∑ j : Fin 6, ∑ k : Fin 6,
        if j < k then 24 * ∑ i : Fin 6, ∑ l : Fin 6, (A j i ∩ A k l).card else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : j < k
      · simp only [h, ite_true]
        exact sum_two_cells_le j k (ne_of_lt h) (fun i l => (A j i ∩ A k l).card)
      · simp [h]
    _ = 24 * (∑ j : Fin 6, ∑ k : Fin 6,
        if j < k then ∑ i : Fin 6, ∑ l : Fin 6, (A j i ∩ A k l).card else 0) := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ 8640 := by omega

/-- Averaging the finite overlap-defect score yields a low-score assignment. -/
theorem exists_assignment_score_le_twenty_four
    (A : Fin 6 → Fin 6 → Finset α) (b : Fin 6 → Fin 6 → ℕ)
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hcard : ∀ j i, (A j i).card ≤ 4)
    (hb : (∑ j : Fin 6, ∑ i : Fin 6, b j i) ≤ 18) :
    ∃ p : Equiv.Perm (Fin 6),
      pairOverlap (fun j => A j (p j)) univ + 4 * (∑ j, b j (p j)) ≤ 24 := by
  classical
  have hB : (∑ p ∈ allPerms, ∑ j : Fin 6, b j (p j)) ≤ 2160 := by
    calc
      _ = ∑ j : Fin 6, ∑ p ∈ allPerms, b j (p j) := Finset.sum_comm
      _ = ∑ j : Fin 6, 120 * ∑ i : Fin 6, b j i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact sum_single_cell j (b j)
      _ = 120 * (∑ j : Fin 6, ∑ i : Fin 6, b j i) := (Finset.mul_sum ..).symm
      _ ≤ 2160 := by omega
  have hT := sum_assignment_overlap_le A hdisj hcard
  have hscore : (∑ p ∈ allPerms,
      (pairOverlap (fun j => A j (p j)) univ + 4 * ∑ j, b j (p j))) ≤
        ∑ _p ∈ allPerms, (24 : ℕ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, allPerms_card, nsmul_eq_mul]
    omega
  have hnonempty : allPerms.Nonempty := ⟨Equiv.refl _, mem_allPerms _⟩
  obtain ⟨p, hp, hle⟩ := Finset.exists_le_of_sum_le hnonempty hscore
  exact ⟨p, hle⟩

end GoldbachCircleToolkit.DegreeFourHall



/- Consolidated from DegreeFourLeafExtension.lean. -/

namespace GoldbachCircleToolkit.PairBalancedLeaf

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private def fourChordAllowed (j : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun l => l ≠ j ∧ l ≠ j + 1 ∧ l ≠ j + 5)

private lemma fourChordAllowed_card (j : Fin 6) : (fourChordAllowed j).card = 3 := by
  fin_cases j <;> decide

/-- All non-loop neighbors of a given missing complementary cycle color. -/
def complementaryCandidates (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (j i : Fin 6) : Finset V :=
  Finset.univ.filter (fun w => w ≠ f j ∧ c (Sym2.mk (f j) w) =
    ((c (Sym2.mk (f i) (f (i + 1)))).1,
      !((c (Sym2.mk (f i) (f (i + 1)))).2)))

/-- Candidates outside the six core vertices. -/
def complementaryAvailable (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (j i : Fin 6) : Finset V :=
  complementaryCandidates c f j i \ Finset.univ.image f

/-- The internal candidate count for one row and missing color. -/
def complementaryDefect (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (j i : Fin 6) : ℕ :=
  (complementaryCandidates c f j i ∩ Finset.univ.image f).card

/-- The overlap-plus-defect score of a reassignment of the missing colors. -/
def complementaryAssignmentScore (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (pi : Equiv.Perm (Fin 6)) : ℕ :=
  DegreeFourHall.pairOverlap (fun j => complementaryAvailable c f j (pi j))
    Finset.univ + 4 * ∑ j, complementaryDefect c f j (pi j)

/-- A degree-four projected-rainbow core extends by six distinct leaves
when a color permutation of score at most 24 is supplied.
The existence of such a low-score permutation is a separate obligation. -/
theorem six_cycle_with_reassigned_leaves_of_four_of_score
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 4 c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (pi : Equiv.Perm (Fin 6))
    (hscore : complementaryAssignmentScore c f pi ≤ 24) :
    ∃ g : Fin 6 → V,
      Function.Injective (Sum.elim f g) ∧
      (∀ i, c (Sym2.mk (f i) (g i)) =
        ((c (Sym2.mk (f (pi i)) (f ((pi i) + 1)))).1,
          !((c (Sym2.mk (f (pi i)) (f ((pi i) + 1)))).2))) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (i + 1))))
        (fun i => c (Sym2.mk (f i) (g i)))) := by
  classical
  let ringColor : Fin 6 → Fin 6 × Bool := fun i =>
    c (Sym2.mk (f i) (f (i + 1)))
  let palette : Fin 6 → Fin 6 := fun i => (ringColor i).1
  let missingColor : Fin 6 → Fin 6 × Bool := fun i =>
    (palette i, !((ringColor i).2))
  have hpalette : Function.Injective palette := hcycle
  let cand : Fin 6 → Fin 6 → Finset V := fun j i =>
    Finset.univ.filter (fun w => w ≠ f j ∧ c (Sym2.mk (f j) w) = missingColor i)
  have hcand : ∀ j i, (cand j i).card = 4 := by
    intro j i
    simpa [cand] using hc (f j) (missingColor i).1 (missingColor i).2
  let core : Finset V := Finset.univ.image f
  let available : Fin 6 → Finset V := fun j => cand j (pi j) \ core
  let coreChoices : Fin 6 → Finset (Fin 6) := fun j =>
    Finset.univ.filter (fun l => f l ∈ cand j (pi j))
  have hbasic (j i l : Fin 6) (hl : f l ∈ cand j i) :
      l ∈ fourChordAllowed j := by
    have hm := (Finset.mem_filter.mp hl).2
    have hself : l ≠ j := by
      intro h
      exact hm.1 (congrArg f h)
    have hnext : l ≠ j + 1 := by
      intro h
      subst l
      have heq : ringColor j = missingColor i := by
        simpa [ringColor, missingColor, palette] using hm.2
      have hpal : palette j = palette i := by
        simpa [missingColor, palette] using congrArg Prod.fst heq
      have hidx : j = i := hcycle hpal
      subst i
      have htag : (ringColor j).2 = !((ringColor j).2) := by
        simpa [missingColor, palette] using congrArg Prod.snd heq
      cases ht : (ringColor j).2 <;> simp [ht] at htag
    have hprev : l ≠ j + 5 := by
      intro h
      subst l
      have hback : (j + 5 : Fin 6) + 1 = j := by
        fin_cases j <;> decide
      have hring : c (Sym2.mk (f j) (f (j + 5))) = ringColor (j + 5) := by
        dsimp [ringColor]
        rw [hback, Sym2.eq_swap]
      have heq : ringColor (j + 5) = missingColor i := hring.symm.trans hm.2
      have hpal : palette (j + 5) = palette i := by
        simpa [missingColor, palette] using congrArg Prod.fst heq
      have hidx : j + 5 = i := hcycle hpal
      subst i
      have htag : (ringColor (j + 5)).2 = !((ringColor (j + 5)).2) := by
        simpa [missingColor, palette] using congrArg Prod.snd heq
      cases ht : (ringColor (j + 5)).2 <;> simp [ht] at htag
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself, hnext, hprev⟩
  have hcoreChoices_sub : ∀ j, coreChoices j ⊆ fourChordAllowed j := by
    intro j l hl
    exact hbasic j (pi j) l (Finset.mem_filter.mp hl).2
  have hcoreChoices_image : ∀ j,
      (coreChoices j).image f = cand j (pi j) ∩ core := by
    intro j
    ext w
    constructor
    · intro hw
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hl).2,
          Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩⟩
    · intro hw
      obtain ⟨l, _, hlw⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      subst w
      exact Finset.mem_image.mpr
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hw).1⟩, rfl⟩
  have hcoreChoices_card (j : Fin 6) :
      (coreChoices j).card = (cand j (pi j) ∩ core).card := by
    rw [← hcoreChoices_image j, Finset.card_image_of_injective _ hf]
  have hpartition (j : Fin 6) : (available j).card + (coreChoices j).card = 4 := by
    have hcount := Finset.card_sdiff_add_card_inter (cand j (pi j)) core
    rw [hcand j (pi j), ← hcoreChoices_card j] at hcount
    simpa [available] using hcount
  have hcoreChoices_le_three (j : Fin 6) : (coreChoices j).card ≤ 3 := by
    calc
      (coreChoices j).card ≤ (fourChordAllowed j).card := Finset.card_le_card (hcoreChoices_sub j)
      _ = 3 := fourChordAllowed_card j
  have havailableDef : available = fun j => complementaryAvailable c f j (pi j) := rfl
  have hdefect (j : Fin 6) :
      (coreChoices j).card = complementaryDefect c f j (pi j) := by
    simpa only [complementaryDefect, complementaryCandidates] using hcoreChoices_card j
  have hscore' : DegreeFourHall.pairOverlap available Finset.univ +
      4 * (∑ j, (coreChoices j).card) ≤ 24 := by
    rw [havailableDef]
    simp_rw [hdefect]
    exact hscore
  have hcard (j : Fin 6) : (available j).card = 4 - (coreChoices j).card := by
    have h := hpartition j
    omega
  obtain ⟨g, hg, hgm⟩ := DegreeFourHall.exists_sdr_of_score_le_twenty_four
    available (fun j => (coreChoices j).card) hcoreChoices_le_three hcard hscore'
  have hgoutside : ∀ j, g j ∉ core := by
    intro j hj
    exact (Finset.mem_sdiff.mp (hgm j)).2 hj
  have hgleaf : ∀ j, c (Sym2.mk (f j) (g j)) = missingColor (pi j) := by
    intro j
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hgm j)).1).2.2
  have hvertex : Function.Injective (Sum.elim f g) := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Sum.elim_inl] at h
        exact congrArg Sum.inl (hf h)
      | inr j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact (hgoutside j (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)).elim
    | inr i =>
      cases y with
      | inl j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact (hgoutside i (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)).elim
      | inr j =>
        simp only [Sum.elim_inr] at h
        exact congrArg Sum.inr (hg h)
  let reindex : Equiv.Perm (Fin 6 ⊕ Fin 6) := Equiv.sumCongr (Equiv.refl _) pi
  have hcolors : Function.Injective (Sum.elim
      (fun i => ringColor i)
      (fun i => c (Sym2.mk (f i) (g i)))) := by
    have hbase : Function.Injective (Sum.elim ringColor missingColor) := by
      have h := injective_sum_complement palette (fun i => (ringColor i).2) hpalette
      simpa [ringColor, missingColor, palette] using h
    have hcomp : Sum.elim ringColor (fun i => c (Sym2.mk (f i) (g i))) =
        (Sum.elim ringColor missingColor) ∘ reindex := by
      funext x
      cases x <;> simp [reindex, missingColor, palette, ringColor, hgleaf]
    intro x y hxy
    have hbaseEq : (Sum.elim ringColor missingColor) (reindex x) =
        (Sum.elim ringColor missingColor) (reindex y) := by
      simpa [hcomp] using hxy
    exact reindex.injective (hbase hbaseEq)
  exact ⟨g, hvertex, hgleaf, hcolors⟩
end GoldbachCircleToolkit.PairBalancedLeaf



/- Consolidated from DegreeFourGeometry.lean. -/

namespace GoldbachCircleToolkit.PairBalancedLeaf

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private def fourChordIndices (j : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun l => l ≠ j ∧ l ≠ j + 1 ∧ l ≠ j + 5)

private lemma fourChordIndices_card (j : Fin 6) : (fourChordIndices j).card = 3 := by
  fin_cases j <;> decide

/-- Exact balance partitions a candidate color into its outside and inside parts. -/
lemma complementaryAvailable_card_add_defect
    (c : Sym2 V → Fin 6 × Bool) (hc : twoTagBalanced 6 4 c)
    (f : Fin 6 → V) (j i : Fin 6) :
    (complementaryAvailable c f j i).card + complementaryDefect c f j i = 4 := by
  have hcard : (complementaryCandidates c f j i).card = 4 := by
    simpa only [complementaryCandidates] using
      hc (f j)
        (c (Sym2.mk (f i) (f (i + 1)))).1
        (!((c (Sym2.mk (f i) (f (i + 1)))).2) )
  simpa only [complementaryAvailable, complementaryDefect, hcard] using
    Finset.card_sdiff_add_card_inter (complementaryCandidates c f j i)
      (Finset.univ.image f)

/-- Distinct missing colors cannot share a candidate at the same core row. -/
lemma complementaryCandidates_disjoint
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (j i k : Fin 6) (hik : i ≠ k) :
    Disjoint (complementaryCandidates c f j i)
      (complementaryCandidates c f j k) := by
  apply Finset.disjoint_left.mpr
  intro w hwi hwk
  have hi := (Finset.mem_filter.mp hwi).2.2
  have hk := (Finset.mem_filter.mp hwk).2.2
  have hpal : (c (Sym2.mk (f i) (f (i + 1)))).1 =
      (c (Sym2.mk (f k) (f (k + 1)))).1 := by
    simpa using congrArg Prod.fst (hi.symm.trans hk)
  exact hik (hcycle hpal)

/-- Outside lists inherit rowwise disjointness from their edge colors. -/
lemma complementaryAvailable_disjoint
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (j i k : Fin 6) (hik : i ≠ k) :
    Disjoint (complementaryAvailable c f j i)
      (complementaryAvailable c f j k) := by
  apply Finset.disjoint_left.mpr
  intro w hwi hwk
  exact Finset.disjoint_left.mp (complementaryCandidates_disjoint c f hcycle j i k hik)
    (Finset.mem_sdiff.mp hwi).1 (Finset.mem_sdiff.mp hwk).1

private lemma complementary_internal_subset_chords
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (j i : Fin 6) :
    complementaryCandidates c f j i ∩ Finset.univ.image f ⊆
      (fourChordIndices j).image f := by
  intro w hw
  obtain ⟨l, _, hlw⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
  subst w
  have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
  have hself : l ≠ j := by
    intro h
    exact hm.1 (congrArg f h)
  have hnext : l ≠ j + 1 := by
    intro h
    subst l
    have hpal : (c (Sym2.mk (f j) (f (j + 1)))).1 =
        (c (Sym2.mk (f i) (f (i + 1)))).1 := by
      simpa using congrArg Prod.fst hm.2
    have hidx : j = i := hcycle hpal
    subst i
    have htag := congrArg Prod.snd hm.2
    cases ht : (c (Sym2.mk (f j) (f (j + 1)))).2 <;> simp [ht] at htag
  have hprev : l ≠ j + 5 := by
    intro h
    subst l
    have hback : (j + 5 : Fin 6) + 1 = j := by
      fin_cases j <;> decide
    have hring : c (Sym2.mk (f j) (f (j + 5))) =
        c (Sym2.mk (f (j + 5)) (f ((j + 5) + 1))) := by
      rw [hback, Sym2.eq_swap]
    have heq := hring.symm.trans hm.2
    have hpal : (c (Sym2.mk (f (j + 5)) (f ((j + 5) + 1)))).1 =
        (c (Sym2.mk (f i) (f (i + 1)))).1 := by
      simpa using congrArg Prod.fst heq
    have hidx : j + 5 = i := hcycle hpal
    subst i
    have htag := congrArg Prod.snd heq
    cases ht : (c (Sym2.mk (f (j + 5)) (f ((j + 5) + 1)))).2 <;> simp [ht] at htag
  exact Finset.mem_image.mpr
    ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself, hnext, hprev⟩, rfl⟩

/-- At one core vertex the six internal missing-color lists use at most its three chords. -/
lemma complementaryDefect_row_sum_le_three
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (j : Fin 6) : (∑ i : Fin 6, complementaryDefect c f j i) ≤ 3 := by
  classical
  let internal : Fin 6 → Finset V := fun i =>
    complementaryCandidates c f j i ∩ Finset.univ.image f
  have hpair : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint internal := by
    intro i hi k hk hik
    apply Finset.disjoint_left.mpr
    intro w hwi hwk
    exact Finset.disjoint_left.mp (complementaryCandidates_disjoint c f hcycle j i k hik)
      (Finset.mem_inter.mp hwi).1 (Finset.mem_inter.mp hwk).1
  have hsub : Finset.univ.biUnion internal ⊆ (fourChordIndices j).image f := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    exact complementary_internal_subset_chords c f hcycle j i hwi
  calc
    (∑ i : Fin 6, complementaryDefect c f j i) =
        ∑ i ∈ (Finset.univ : Finset (Fin 6)), (internal i).card := by
      simp [internal, complementaryDefect]
    _ = (Finset.univ.biUnion internal).card := (Finset.card_biUnion hpair).symm
    _ ≤ ((fourChordIndices j).image f).card := Finset.card_le_card hsub
    _ ≤ (fourChordIndices j).card := Finset.card_image_le
    _ = 3 := fourChordIndices_card j

/-- The complete six-by-six defect matrix has total weight at most eighteen. -/
lemma complementaryDefect_sum_le_eighteen
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1)) :
    (∑ j : Fin 6, ∑ i : Fin 6, complementaryDefect c f j i) ≤ 18 := by
  calc
    (∑ j : Fin 6, ∑ i : Fin 6, complementaryDefect c f j i) ≤
        ∑ _j : Fin 6, (3 : ℕ) :=
      Finset.sum_le_sum (fun j _ => complementaryDefect_row_sum_le_three c f hcycle j)
    _ = 18 := by simp

/-- Each cell has defect at most three, so its outside list is nonempty. -/
lemma complementaryDefect_le_three
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (j i : Fin 6) : complementaryDefect c f j i ≤ 3 := by
  have hle : complementaryDefect c f j i ≤
      ∑ k : Fin 6, complementaryDefect c f j k :=
    Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hle.trans (complementaryDefect_row_sum_le_three c f hcycle j)

/-- At most 144 memberships occur among all thirty-six outside candidate lists. -/
lemma complementaryAvailable_sum_card_le_one_hundred_forty_four
    (c : Sym2 V → Fin 6 × Bool) (hc : twoTagBalanced 6 4 c) (f : Fin 6 → V) :
    (∑ j : Fin 6, ∑ i : Fin 6, (complementaryAvailable c f j i).card) ≤ 144 := by
  have hcell (j i : Fin 6) : (complementaryAvailable c f j i).card ≤ 4 := by
    have h := complementaryAvailable_card_add_defect c hc f j i
    omega
  calc
    (∑ j : Fin 6, ∑ i : Fin 6, (complementaryAvailable c f j i).card) ≤
        ∑ _j : Fin 6, ∑ _i : Fin 6, (4 : ℕ) :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hcell j i))
    _ = 144 := by simp

/-- A point belongs to at most one missing-color list in a fixed core row. -/
lemma complementaryAvailable_row_multiplicity_le_one
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (j : Fin 6) (w : V) :
    ((Finset.univ : Finset (Fin 6)).filter
      (fun i => w ∈ complementaryAvailable c f j i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi k hk
  by_contra hik
  exact Finset.disjoint_left.mp (complementaryAvailable_disjoint c f hcycle j i k hik)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2

/-- Any point occurs in at most six cells of the complete outside-list matrix. -/
lemma complementaryAvailable_multiplicity_le_six
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (w : V) :
    ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
      (fun ji => w ∈ complementaryAvailable c f ji.1 ji.2)).card ≤ 6 := by
  have hcount :
      ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
        (fun ji => w ∈ complementaryAvailable c f ji.1 ji.2)).card =
      ∑ j : Fin 6, ((Finset.univ : Finset (Fin 6)).filter
        (fun i => w ∈ complementaryAvailable c f j i)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hcount]
  calc
    (∑ j : Fin 6, ((Finset.univ : Finset (Fin 6)).filter
        (fun i => w ∈ complementaryAvailable c f j i)).card) ≤
        ∑ _j : Fin 6, (1 : ℕ) :=
      Finset.sum_le_sum (fun j _ => complementaryAvailable_row_multiplicity_le_one c f hcycle j w)
    _ = 6 := by simp

end GoldbachCircleToolkit.PairBalancedLeaf



/- Consolidated from DegreeFourTheorem.lean. -/

namespace GoldbachCircleToolkit.PairBalancedLeaf

open Finset

/-- In exact degree four, every given projected-rainbow six-cycle extends
by six distinct outside leaves after reassigning its missing colors. -/
theorem six_cycle_with_reassigned_leaves_of_four
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 4 c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1)) :
    ∃ pi : Equiv.Perm (Fin 6), ∃ g : Fin 6 → V,
      Function.Injective (Sum.elim f g) ∧
      (∀ i, c (Sym2.mk (f i) (g i)) =
        ((c (Sym2.mk (f (pi i)) (f ((pi i) + 1)))).1,
          !((c (Sym2.mk (f (pi i)) (f ((pi i) + 1)))).2))) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (i + 1))))
        (fun i => c (Sym2.mk (f i) (g i)))) := by
  classical
  have hcard (j i : Fin 6) : (complementaryAvailable c f j i).card ≤ 4 := by
    have h := complementaryAvailable_card_add_defect c hc f j i
    omega
  obtain ⟨pi, hscore⟩ := DegreeFourHall.exists_assignment_score_le_twenty_four
    (complementaryAvailable c f) (complementaryDefect c f)
    (complementaryAvailable_disjoint c f hcycle) hcard
    (complementaryDefect_sum_le_eighteen c f hcycle)
  exact ⟨pi, six_cycle_with_reassigned_leaves_of_four_of_score
    c hc f hf hcycle pi hscore⟩

end GoldbachCircleToolkit.PairBalancedLeaf
