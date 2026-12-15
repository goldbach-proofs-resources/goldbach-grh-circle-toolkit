/-
Copyright (c) 2026 xsyg490423. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Rainbow leaf extensions of a loop-free finite edge family.
The proof is an original generalization of a local Erdős #811 leaf-extension
argument, using Mathlib's Hall marriage theorem. No upstream Conjectures
module is imported or copied. It does not prove the existence of a core cycle.

Main result: pair_balanced_edge_family_with_leaves.
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

namespace GoldbachCircleToolkit.PairBalancedLeaf

open Finset

/-- Each vertex sees exactly d neighbors in every color (i, b), where i is a palette color and b is one of two tags. -/
def twoTagBalanced {V : Type*} [Fintype V] [DecidableEq V]
    (k d : ℕ) (c : Sym2 V → Fin k × Bool) : Prop :=
  ∀ v : V, ∀ i : Fin k, ∀ b : Bool,
    (Finset.univ.filter (fun w : V =>
      w ≠ v ∧ c (Sym2.mk v w) = (i, b))).card = d

lemma injective_sum_complement {α β : Type*} (q : α → β) (b : α → Bool)
    (hq : Function.Injective q) :
    Function.Injective
      (Sum.elim (fun i => (q i, b i)) (fun i => (q i, !b i))) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [Sum.elim_inl] at h
      exact congrArg Sum.inl (hq (congrArg Prod.fst h))
    | inr j =>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have hij : i = j := hq (congrArg Prod.fst h)
      subst j
      have hb := congrArg Prod.snd h
      cases b i <;> simp at hb
  | inr i =>
    cases y with
    | inl j =>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      have hji : j = i := hq (congrArg Prod.fst h).symm
      subst j
      have hb := congrArg Prod.snd h
      cases b i <;> simp at hb
    | inr j =>
      simp only [Sum.elim_inr] at h
      exact congrArg Sum.inr (hq (congrArg Prod.fst h))

/-- A balanced two-tag coloring extends a loop-free edge family with distinct
projected palette colors by outside leaves of complementary tags. Each
candidate set avoids both endpoints of its core edge, so `2 * k ≤ d + 2`
suffices for Hall's condition. No existence of a rainbow core is asserted. -/
theorem pair_balanced_edge_family_with_leaves
    {V : Type*} [Fintype V] [DecidableEq V]
    (k d : ℕ) (c : Sym2 V → Fin k × Bool)
    (hc : twoTagBalanced k d c) (hd : 2 * k ≤ d + 2)
    (f : Fin k → V) (hf : Function.Injective f)
    (next : Fin k → Fin k)
    (hnext : ∀ i, next i ≠ i)
    (hcycle : Function.Injective
      (fun i : Fin k => (c (Sym2.mk (f i) (f (next i)))).1))
    (hk : 2 ≤ k) :
    ∃ g : Fin k → V,
      Function.Injective (Sum.elim f g) ∧
      (∀ i, c (Sym2.mk (f i) (g i)) =
        ((c (Sym2.mk (f i) (f (next i)))).1,
          !((c (Sym2.mk (f i) (f (next i)))).2))) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (next i))))
        (fun i => c (Sym2.mk (f i) (g i)))) := by
  classical
  let ringColor : Fin k → Fin k × Bool := fun i =>
    c (Sym2.mk (f i) (f (next i)))
  let core : Finset V := Finset.univ.image f
  have hcore : core.card = k := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  let candidates : Fin k → Finset V := fun i =>
    Finset.univ.filter (fun w => w ≠ f i ∧
      c (Sym2.mk (f i) w) = ((ringColor i).1, !((ringColor i).2)))
  let available : Fin k → Finset V := fun i => candidates i \ core
  have hcandidates : ∀ i, (candidates i).card = d := by
    intro i
    exact hc (f i) (ringColor i).1 (!((ringColor i).2))
  have havailable : ∀ i, k ≤ (available i).card := by
    intro i
    have hself : f i ∉ (candidates i) ∩ core := by
      intro h
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2.1 rfl
    have hother : f (next i) ∉ (candidates i) ∩ core := by
      intro h
      have heq := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2.2
      have hb : (ringColor i).2 = !((ringColor i).2) := congrArg Prod.snd heq
      cases ht : (ringColor i).2 <;> simp [ht] at hb
    have hne : f i ≠ f (next i) := by
      intro h
      exact hnext i (hf h).symm
    have hinCore : ∀ j, f j ∈ core := by
      intro j
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hsub : (candidates i ∩ core) ⊆ (core.erase (f i)).erase (f (next i)) := by
      intro w hw
      rw [Finset.mem_erase]
      constructor
      · intro heq
        subst w
        exact hother hw
      · rw [Finset.mem_erase]
        constructor
        · intro heq
          subst w
          exact hself hw
        · exact (Finset.mem_inter.mp hw).2
    have hnextCore : f (next i) ∈ core.erase (f i) :=
      Finset.mem_erase.mpr ⟨hne.symm, hinCore _⟩
    have hinter_bound : ((candidates i) ∩ core).card + 2 ≤ k := by
      have hcount := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hnextCore, Finset.card_erase_of_mem (hinCore i),
        hcore] at hcount
      omega
    have hcard := Finset.card_sdiff_add_card_inter (candidates i) core
    rw [hcandidates i] at hcard
    change k ≤ (candidates i \ core).card
    omega
  have hhall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion available).card := by
    intro s
    by_cases hs : s = ∅
    · simp [hs]
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hsub : available i ⊆ s.biUnion available := by
        intro w hw
        simp only [Finset.mem_biUnion]
        exact ⟨i, hi, hw⟩
      have hbig : k ≤ (s.biUnion available).card :=
        (havailable i).trans (Finset.card_le_card hsub)
      have hsmall : s.card ≤ k := by
        simpa using (Finset.card_le_univ s)
      omega
  obtain ⟨g, hg, hgm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective available).mp hhall
  have hgoutside : ∀ i, g i ∉ core := by
    intro i hi
    exact (Finset.mem_sdiff.mp (hgm i)).2 hi
  have hgleaf : ∀ i, c (Sym2.mk (f i) (g i)) =
      ((ringColor i).1, !((ringColor i).2)) := by
    intro i
    have hm := (Finset.mem_sdiff.mp (hgm i)).1
    change g i ∈ Finset.univ.filter (fun w => w ≠ f i ∧
      c (Sym2.mk (f i) w) = ((ringColor i).1, !((ringColor i).2))) at hm
    exact (Finset.mem_filter.mp hm).2.2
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
        have hj : g j ∉ core := hgoutside j
        have hjcore : g j ∈ core := by
          change g j ∈ Finset.univ.image f
          rw [Finset.mem_image]
          exact ⟨i, Finset.mem_univ _, h⟩
        exact (hj hjcore).elim
    | inr i =>
      cases y with
      | inl j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        have hi : g i ∉ core := hgoutside i
        have hicore : g i ∈ core := by
          change g i ∈ Finset.univ.image f
          rw [Finset.mem_image]
          exact ⟨j, Finset.mem_univ _, h.symm⟩
        exact (hi hicore).elim
      | inr j =>
        simp only [Sum.elim_inr] at h
        exact congrArg Sum.inr (hg h)
  have hcolors : Function.Injective (Sum.elim
      (fun i => c (Sym2.mk (f i) (f (next i))))
      (fun i => c (Sym2.mk (f i) (g i)))) := by
    have h := injective_sum_complement
      (fun i : Fin k => (ringColor i).1)
      (fun i : Fin k => (ringColor i).2) hcycle
    simpa [ringColor, hgleaf] using h
  exact ⟨g, hvertex, hgleaf, hcolors⟩

end GoldbachCircleToolkit.PairBalancedLeaf
