/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import Mathlib

/-!
# Balanced partitions of finite integer intervals. The final piece absorbs
the tail, and therefore has length strictly less than twice the base size.
-/

open Finset Filter
open scoped Classical BigOperators
namespace GoldbachCircleToolkit.IntegerIntervalPartition

/-- Decompose any interval of at least `n` integers into disjoint
closed intervals with sizes from `n` through `2*n - 1`. -/
theorem Icc_chunks (n : ℕ) (hn : 0 < n) (x y : ℤ) (h : n ≤ (Icc x y).card) :
    ∃ I : Finset (Finset ℤ), I.biUnion id = Icc x y ∧ Set.PairwiseDisjoint (↑I : Set (Finset ℤ)) id ∧
      ∀ K ∈ I, ∃ a b : ℤ, K = Icc a b ∧ n ≤ K.card ∧ K.card < 2*n := by
  generalize he : (Icc x y).card = m at h
  induction m using Nat.strong_induction_on generalizing x y with
  | ind m ih =>
    by_cases hshort : m < 2*n
    · refine ⟨{Icc x y},by simp,by simp,?_⟩
      intro K hK
      obtain rfl := mem_singleton.mp hK
      exact ⟨x,y,rfl,he.symm ▸ h,he.symm ▸ hshort⟩
    let z := x + n
    let J := Icc x (z-1)
    have hj : J.card = n := by
      unfold J z
      rw [Int.card_Icc]
      omega
    have htail : n ≤ (Icc z y).card ∧ (Icc z y).card < m := by
      rw [Int.card_Icc] at he
      rw [Int.card_Icc]
      unfold z
      omega
    obtain ⟨I,hI,hpair,hpieces⟩ := ih _ htail.2 z y rfl htail.1
    have hd (K) (hK : K ∈ I) : Disjoint J K := by
      apply disjoint_left.mpr
      intro i hi h'
      have hi' : i ∈ Icc z y := by
        rw [← hI]
        exact mem_biUnion.mpr ⟨K,hK,h'⟩
      have := (mem_Icc.mp hi).2
      have := (mem_Icc.mp hi').1
      omega
    refine ⟨insert J I,?_,?_,?_⟩
    · rw [biUnion_insert,hI,id_eq]
      unfold J z
      rw [Int.card_Icc] at he
      ext i
      simp only [mem_union,mem_Icc]
      omega
    · intro K hK L hL hne
      rcases mem_insert.mp hK with rfl|hk <;> rcases mem_insert.mp hL with rfl|hl
      · exact False.elim (hne rfl)
      · exact hd _ hl
      · exact (hd _ hk).symm
      exact hpair hk hl hne
    intro K hK
    rcases mem_insert.mp hK with rfl|hk
    · exact ⟨x,z-1,rfl,hj.ge,by omega⟩
    exact hpieces K hk

/-- A convenient bound for the distance between two integers in a closed interval.
The sharp bound is `K.card - 1`. -/
lemma abs_sub_le_card_Icc {K : Finset ℤ} {a b : ℤ} (hk : K = Icc a b)
    {i j : ℤ} (hi : i ∈ K) (hj : j ∈ K) : |(i:ℝ)-j| ≤ K.card := by
  subst K
  obtain ⟨hai,hib⟩ := mem_Icc.mp hi
  obtain ⟨haj,hjb⟩ := mem_Icc.mp hj
  have hs : i-j ≤ ((Icc a b).card:ℤ) := by rw [Int.card_Icc]; omega
  have ht : j-i ≤ ((Icc a b).card:ℤ) := by rw [Int.card_Icc]; omega
  rw [abs_le,neg_le,neg_sub]
  exact ⟨by exact_mod_cast ht,by exact_mod_cast hs⟩

/-- Uniformly bounded partition count for intervals of length comparable to
a real scale. All blocks have positive relative size and small diameter. -/
theorem Icc_split_atTop {c C w : ℝ} (hc : 0 < c) (hC : 0 < C) (hw : 0 < w) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop, ∀ x y : ℤ,
      c*L ≤ ((Icc x y).card:ℝ) → ((Icc x y).card:ℝ) ≤ C*L →
      ∃ I : Finset (Finset ℤ), I.biUnion id = Icc x y ∧ Set.PairwiseDisjoint (↑I : Set (Finset ℤ)) id ∧
        (I.card:ℝ) ≤ D ∧ ∀ K ∈ I, K.Nonempty ∧ b*L ≤ (K.card:ℝ) ∧
          ∀ i ∈ K, ∀ j ∈ K, |(i:ℝ)-j| ≤ w*L := by
  let d := min c w / 4
  let b := d / 2
  have hd : 0 < d := by unfold d; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,C/b,hb,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2/d)] with L hL
  have h₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h₁ : 2 ≤ d * L := by rwa [mul_comm,← div_le_iff₀ hd]
  let n := ⌊d*L⌋₊
  have hn : b*L ≤ (n:ℝ) := by
    have hx := Nat.lt_floor_add_one (d*L)
    unfold n b
    linarith
  have hpos : 0 < n := Nat.cast_pos.mp ((mul_pos hb h₀).trans_le hn)
  have hn' : (n:ℝ) ≤ d*L := Nat.floor_le (by positivity)
  have hd₁ : d ≤ c := by unfold d; linarith [min_le_left c w]
  have hd₂ : 2*d ≤ w := by unfold d; linarith [min_le_right c w]
  intro x y hsmall hlarge
  have hs := hn'.trans ((mul_le_mul_of_nonneg_right hd₁ h₀.le).trans hsmall)
  obtain ⟨I,hI,hpair,hpieces⟩ := Icc_chunks n hpos x y (Nat.cast_le.mp hs)
  have hbound (K) (hK : K ∈ I) : b*L ≤ (K.card:ℝ) := by
    obtain ⟨_,_,_,hk,_⟩ := hpieces K hK
    exact hn.trans (Nat.cast_le.mpr hk)
  refine ⟨I,hI,hpair,?_,?_⟩
  · have hsum := sum_le_sum hbound
    have hu := card_biUnion hpair
    simp only [hI,id_eq] at hu
    rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← hu] at hsum
    rw [le_div_iff₀ hb]
    apply le_of_mul_le_mul_right _ h₀
    rw [mul_assoc]
    exact hsum.trans hlarge
  intro K hK
  obtain ⟨a,b',h,k₁,k₂⟩ := hpieces K hK
  refine ⟨card_pos.mp (hpos.trans_le k₁),hbound K hK,?_⟩
  intro i hi j hj
  refine (abs_sub_le_card_Icc h hi hj).trans ?_
  have hu : (K.card:ℝ) ≤ 2*n := by exact_mod_cast k₂.le
  exact hu.trans ((mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd₂ h₀.le))

end GoldbachCircleToolkit.IntegerIntervalPartition
