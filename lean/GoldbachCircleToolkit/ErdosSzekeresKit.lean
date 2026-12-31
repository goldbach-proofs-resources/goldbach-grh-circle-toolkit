/-
Copyright 2026 The GoldbachCircleToolkit Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

open Finset

/-!
# The Erdős–Szekeres theorem

For natural numbers `r` and `s`, every sequence of `r * s + 1` pairwise distinct natural
numbers contains a strictly increasing subsequence of length `r + 1` or a strictly
decreasing subsequence of length `s + 1`. A subsequence is represented by the list of its
strictly increasing indices.

The proof assigns to each position `i` two ranks: the length of the longest increasing
subsequence ending at `i` and the length of the longest decreasing subsequence ending
at `i`. The ranks are defined recursively through the finite supremum over earlier
positions. If no longer subsequence exists, the two ranks are bounded by `r` and `s`;
distinct positions must also receive distinct rank pairs, so the `r * s + 1` positions
would inject into `Fin r × Fin s`, which is impossible.

*References:*
- P. Erdős and G. Szekeres, *A combinatorial problem in geometry*, Compositio Mathematica 2
  (1935), 463–470.
- [Wikipedia: Erdős–Szekeres theorem](https://en.wikipedia.org/wiki/Erdős–Szekeres_theorem)
-/

namespace GoldbachCircleToolkit.ErdosSzekeres

variable {N : ℕ} {α : Type*} [LinearOrder α] [DecidableRel (· < · : α → α → Prop)]

private def incLen (f : Fin N → α) : Fin N → ℕ
  | i => 1 + (Finset.univ.filter (fun j : Fin N => j < i ∧ f j < f i)).attach.sup
      (fun j => incLen f j.1)
termination_by i => i.val
decreasing_by
  have h := j.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.lt_def.mp h.1

private lemma incLen_def (f : Fin N → α) (i : Fin N) :
    incLen f i = 1 + (Finset.univ.filter (fun j : Fin N => j < i ∧ f j < f i)).sup
      (fun j => incLen f j) := by
  rw [incLen, Finset.sup_attach]

private lemma one_le_incLen (f : Fin N → α) (i : Fin N) : 1 ≤ incLen f i := by
  rw [incLen_def]
  omega

private lemma lt_incLen_of_lt (f : Fin N → α) {j i : Fin N}
    (hji : j < i) (hval : f j < f i) : incLen f j < incLen f i := by
  rw [incLen_def (f := f) (i := i)]
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k < i ∧ f k < f i)
  have hmem : j ∈ S := by
    simp [S, hji, hval]
  have hle : incLen f j ≤ S.sup (fun k => incLen f k) := Finset.le_sup hmem
  have hsup : (Finset.univ.filter (fun k : Fin N => k < i ∧ f k < f i)).sup
      (fun k => incLen f k) = S.sup (fun k => incLen f k) := rfl
  rw [hsup]
  omega

private def IsIncChainEnding (f : Fin N → α) (i : Fin N) (l : List (Fin N)) : Prop :=
  l.getLast? = some i ∧ l.Pairwise (· < ·) ∧ l.Pairwise (fun a b => f a < f b) ∧
    (∀ a ∈ l, a ≤ i) ∧ (∀ a ∈ l, f a ≤ f i)

private lemma incLen_chain_exists (f : Fin N → α) (i : Fin N) :
    ∃ l : List (Fin N), l.length = incLen f i ∧ IsIncChainEnding f i l := by
  classical
  have key : ∀ n : ℕ, ∀ i : Fin N, i.val = n →
      ∃ l : List (Fin N), l.length = incLen f i ∧ IsIncChainEnding f i l := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j < i ∧ f j < f i)
      by_cases hS : S.Nonempty
      · obtain ⟨j, hjS, hsup⟩ := Finset.exists_mem_eq_sup S hS (fun j => incLen f j)
        have hji : j < i := (Finset.mem_filter.mp hjS).2.1
        have hjval : f j < f i := (Finset.mem_filter.mp hjS).2.2
        have hjn : j.val < n := by
          have hlt := Fin.lt_def.mp hji
          omega
        obtain ⟨l, hlen, hspec⟩ := ih j.val hjn j rfl
        have hsup' : (Finset.univ.filter (fun k : Fin N => k < i ∧ f k < f i)).sup
            (fun k => incLen f k) = incLen f j := by
          simpa [S] using hsup
        refine ⟨l ++ [i], ?_, ?_⟩
        · rw [List.length_append, List.length_singleton, hlen]
          rw [incLen_def (f := f) (i := i), hsup']
          omega
        · have hlast : (l ++ [i]).getLast? = some i := by simp
          have hind : (l ++ [i]).Pairwise (· < ·) := by
            rw [List.pairwise_append]
            refine ⟨hspec.2.1, by simp, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton] at hb
            subst hb
            have haj : a ≤ j := hspec.2.2.2.1 a ha
            exact lt_of_le_of_lt haj hji
          have hvalpair : (l ++ [i]).Pairwise (fun a b => f a < f b) := by
            rw [List.pairwise_append]
            refine ⟨hspec.2.2.1, by simp, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton] at hb
            subst hb
            have haj : f a ≤ f j := hspec.2.2.2.2 a ha
            exact lt_of_le_of_lt haj hjval
          have hle : ∀ a ∈ l ++ [i], a ≤ i := by
            intro a ha
            rw [List.mem_append] at ha
            rcases ha with ha | ha
            · have haj : a ≤ j := hspec.2.2.2.1 a ha
              exact le_of_lt (lt_of_le_of_lt haj hji)
            · rw [List.mem_singleton] at ha
              rw [ha]
          have hfval : ∀ a ∈ l ++ [i], f a ≤ f i := by
            intro a ha
            rw [List.mem_append] at ha
            rcases ha with ha | ha
            · have haj : f a ≤ f j := hspec.2.2.2.2 a ha
              exact le_of_lt (lt_of_le_of_lt haj hjval)
            · rw [List.mem_singleton] at ha
              rw [ha]
          exact ⟨hlast, hind, hvalpair, hle, hfval⟩
      · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        have hempty : (Finset.univ.filter (fun k : Fin N => k < i ∧ f k < f i)) = ∅ := by
          simpa [S] using hSempty
        refine ⟨[i], ?_, ?_⟩
        · rw [List.length_singleton, incLen_def, hempty]
          simp
        · refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simp
          · simp
          · simp
          · intro a ha
            rw [List.mem_singleton] at ha
            subst ha
            exact le_rfl
          · intro a ha
            rw [List.mem_singleton] at ha
            subst ha
            exact le_rfl
  exact key i.val i rfl

/-- The length of the longest decreasing chain ending at `i`, as the increasing rank of
the dual-order values. -/
private def decRank {N : ℕ} (f : Fin N → ℕ) : Fin N → ℕ :=
  incLen (fun i : Fin N => (OrderDual.toDual (f i) : ℕᵒᵈ))


private lemma incLen_le_of_no_inc (f : Fin N → ℕ) (r : ℕ)
    (h : ¬ ∃ l : List (Fin N), l.length = r + 1 ∧ l.Pairwise (· < ·) ∧
      l.Pairwise (fun a b => f a < f b)) (i : Fin N) : incLen f i ≤ r := by
  by_contra hgt
  have hge : r + 1 ≤ incLen f i := by omega
  obtain ⟨l, hlen, hspec⟩ := incLen_chain_exists f i
  refine h ⟨l.take (r + 1), ?_, ?_, ?_⟩
  · rw [List.length_take, hlen, min_eq_left hge]
  · exact hspec.2.1.take
  · exact hspec.2.2.1.take

private lemma decRank_le_of_no_dec (f : Fin N → ℕ) (s : ℕ)
    (h : ¬ ∃ l : List (Fin N), l.length = s + 1 ∧ l.Pairwise (· < ·) ∧
      l.Pairwise (fun a b => f a > f b)) (i : Fin N) : decRank f i ≤ s := by
  by_contra hgt
  have hge : s + 1 ≤ decRank f i := by omega
  obtain ⟨l, hlen, hspec⟩ :=
    incLen_chain_exists (fun i : Fin N => (OrderDual.toDual (f i) : ℕᵒᵈ)) i
  have hpair : l.Pairwise (fun a b => f a > f b) := by
    refine hspec.2.2.1.imp ?_
    intro a b hab
    rw [OrderDual.toDual_lt_toDual] at hab
    exact hab
  refine h ⟨l.take (s + 1), ?_, ?_, ?_⟩
  · rw [List.length_take, hlen]
    exact min_eq_left hge
  · exact hspec.2.1.take
  · exact hpair.take

private lemma rank_pair_ne_of_lt (f : Fin N → ℕ) (hf : Function.Injective f)
    {i j : Fin N} (hij : i < j) :
    (incLen f i, decRank f i) ≠ (incLen f j, decRank f j) := by
  intro h
  have h1 : incLen f i = incLen f j := congrArg Prod.fst h
  have h2 : decRank f i = decRank f j := congrArg Prod.snd h
  have hne : i ≠ j := ne_of_lt hij
  have hvalne : f i ≠ f j := fun hh => hne (hf hh)
  rcases lt_or_gt_of_ne hvalne with hval | hval
  · have hlt := lt_incLen_of_lt f hij hval
    omega
  · have hdual : (fun k : Fin N => (OrderDual.toDual (f k) : ℕᵒᵈ)) i <
        (fun k : Fin N => (OrderDual.toDual (f k) : ℕᵒᵈ)) j := by
      rw [OrderDual.toDual_lt_toDual]
      exact hval
    have hlt := lt_incLen_of_lt (fun k : Fin N => (OrderDual.toDual (f k) : ℕᵒᵈ)) hij hdual
    have : decRank f i < decRank f j := hlt
    omega

/-- A strictly increasing subsequence of `f`, represented by the list of its strictly
increasing indices. -/
abbrev IsIncreasingSubsequence {N : ℕ} (f : Fin N → ℕ) (l : List (Fin N)) : Prop :=
  l.Pairwise (· < ·) ∧ l.Pairwise (fun a b => f a < f b)

/-- A strictly decreasing subsequence of `f`, represented by the list of its strictly
increasing indices. -/
abbrev IsDecreasingSubsequence {N : ℕ} (f : Fin N → ℕ) (l : List (Fin N)) : Prop :=
  l.Pairwise (· < ·) ∧ l.Pairwise (fun a b => f a > f b)

/-- **Erdős–Szekeres theorem.** Every sequence of `r * s + 1` pairwise distinct natural
numbers contains an increasing subsequence of length `r + 1` or a decreasing subsequence of
length `s + 1`. A subsequence is represented by its list of strictly increasing indices. -/
theorem erdos_szekeres (r s : ℕ) (f : Fin (r * s + 1) → ℕ)
    (hf : Function.Injective f) :
    (∃ l : List (Fin (r * s + 1)), l.length = r + 1 ∧ IsIncreasingSubsequence f l) ∨
      (∃ l : List (Fin (r * s + 1)), l.length = s + 1 ∧ IsDecreasingSubsequence f l) := by
  classical
  let N := r * s + 1
  by_contra h
  rw [not_or] at h
  rcases h with ⟨hnoinc, hnodec⟩
  let incR : Fin N → ℕ := incLen f
  let decR : Fin N → ℕ := decRank f
  have hinc : ∀ i : Fin N, incR i ≤ r := fun i => incLen_le_of_no_inc f r hnoinc i
  have hdec : ∀ i : Fin N, decR i ≤ s := fun i => decRank_le_of_no_dec f s hnodec i
  have hposInc : ∀ i : Fin N, 1 ≤ incR i := fun i => one_le_incLen f i
  have hposDec : ∀ i : Fin N, 1 ≤ decR i := fun i =>
    one_le_incLen (fun k : Fin N => (OrderDual.toDual (f k) : ℕᵒᵈ)) i
  let toBox : Fin N → Fin r × Fin s := fun i =>
    (⟨incR i - 1, by have h1 := hinc i; have h2 := hposInc i; omega⟩,
     ⟨decR i - 1, by have h1 := hdec i; have h2 := hposDec i; omega⟩)
  have pairEq_of_boxEq : ∀ {i j : Fin N}, toBox i = toBox j →
      (incLen f i, decRank f i) = (incLen f j, decRank f j) := by
    intro i j hij
    have h1sub : incR i - 1 = incR j - 1 := by
      simpa [toBox] using congrArg (fun p : Fin r × Fin s => p.1.val) hij
    have h2sub : decR i - 1 = decR j - 1 := by
      simpa [toBox] using congrArg (fun p : Fin r × Fin s => p.2.val) hij
    have h1 : incR i = incR j := by
      have := hposInc i
      have := hposInc j
      omega
    have h2 : decR i = decR j := by
      have := hposDec i
      have := hposDec j
      omega
    exact Prod.ext h1 h2
  have hinj : Function.Injective toBox := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact rank_pair_ne_of_lt f hf hlt (pairEq_of_boxEq hij)
    · exact rank_pair_ne_of_lt f hf hgt (pairEq_of_boxEq hij.symm)
  have hcard := Fintype.card_le_of_injective toBox hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  omega


/-- The square case: every sequence of `n * n + 1` distinct naturals has an increasing or a
decreasing subsequence of length `n + 1`. -/
theorem erdos_szekeres_square (n : ℕ) (f : Fin (n * n + 1) → ℕ)
    (hf : Function.Injective f) :
    (∃ l : List (Fin (n * n + 1)), l.length = n + 1 ∧ IsIncreasingSubsequence f l) ∨
      (∃ l : List (Fin (n * n + 1)), l.length = n + 1 ∧ IsDecreasingSubsequence f l) :=
  erdos_szekeres n n f hf

end GoldbachCircleToolkit.ErdosSzekeres
