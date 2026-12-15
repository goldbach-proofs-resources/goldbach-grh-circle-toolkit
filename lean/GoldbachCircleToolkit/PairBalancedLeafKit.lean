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
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

private def chordAllowed (i : Fin 6) : Finset (Fin 6) :=
  Finset.univ.filter (fun j => j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 5)

private theorem chordAllowed_card (i : Fin 6) : (chordAllowed i).card = 3 := by
  fin_cases i <;> decide

private theorem chordAllowed_symm : ∀ i j,
    j ∈ chordAllowed i → i ∈ chordAllowed j := by
  have hnext : ∀ k : Fin 6, k + 1 + 5 = k := by
    intro k
    fin_cases k <;> decide
  have hprev : ∀ k : Fin 6, k + 5 + 1 = k := by
    intro k
    fin_cases k <;> decide
  intro i j hij
  have hh : j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 5 :=
    (Finset.mem_filter.mp hij).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hh.1.symm, ?_, ?_⟩
  · intro h
    have heq : i + 5 = j := by rw [h]; exact hnext j
    exact hh.2.2 heq.symm
  · intro h
    have heq : i + 1 = j := by rw [h]; exact hprev j
    exact hh.2.1 heq.symm

private def directedChords : Finset (Fin 6 × Fin 6) :=
  ((Finset.univ : Finset (Fin 6)).sigma chordAllowed).image
    (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2))

private theorem mem_directedChords (p : Fin 6 × Fin 6) :
    p ∈ directedChords ↔ p.2 ∈ chordAllowed p.1 := by
  change p ∈ ((Finset.univ : Finset (Fin 6)).sigma chordAllowed).image
      (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2)) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩, hij, hEq⟩
    have hi : i = p.1 := congrArg Prod.fst hEq
    have hj : j = p.2 := congrArg Prod.snd hEq
    subst i
    subst j
    exact (Finset.mem_sigma.mp hij).2
  · intro hp
    exact ⟨⟨p.1,p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hp⟩, rfl⟩

private theorem directedChords_card : directedChords.card = 18 := by
  have hinj : Function.Injective
      (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [Prod.mk.injEq] at h
    simp [h]
  change (((Finset.univ : Finset (Fin 6)).sigma chordAllowed).image
      (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2))).card = 18
  rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  simp only [chordAllowed_card]
  decide

/-- The six-cycle has 18 directed chord incidences. If selected chord incidences
never occur in both directions, there are at most 9 of them. -/
private theorem orientedChord_card_bound (B : Fin 6 → Finset (Fin 6))
    (hsub : ∀ i, B i ⊆ chordAllowed i)
    (hno : ∀ i j, j ∈ B i → i ∉ B j) :
    (∑ i : Fin 6, (B i).card) ≤ 9 := by
  classical
  let inside : Finset (Fin 6 × Fin 6) :=
    ((Finset.univ : Finset (Fin 6)).sigma B).image
      (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2))
  have hinside (p : Fin 6 × Fin 6) : p ∈ inside ↔ p.2 ∈ B p.1 := by
    change p ∈ ((Finset.univ : Finset (Fin 6)).sigma B).image
      (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2)) ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨i,j⟩, hij, hEq⟩
      have hi : i = p.1 := congrArg Prod.fst hEq
      have hj : j = p.2 := congrArg Prod.snd hEq
      subst i
      subst j
      exact (Finset.mem_sigma.mp hij).2
    · intro hp
      exact ⟨⟨p.1,p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hp⟩, rfl⟩
  have hcard : inside.card = ∑ i : Fin 6, (B i).card := by
    have hinj : Function.Injective
        (fun x : Σ _i : Fin 6, Fin 6 => (x.1, x.2)) := by
      rintro ⟨i,j⟩ ⟨k,l⟩ h
      simp only [Prod.mk.injEq] at h
      simp [h]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  have hsubset : inside ⊆ directedChords := by
    intro p hp
    exact (mem_directedChords p).2 (hsub p.1 ((hinside p).mp hp))
  have hswap (p : Fin 6 × Fin 6) (hp : p ∈ directedChords) :
      Prod.swap p ∈ directedChords := by
    apply (mem_directedChords (Prod.swap p)).2
    exact chordAllowed_symm p.1 p.2 ((mem_directedChords p).mp hp)
  have hdisj : Disjoint inside (inside.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpi
    obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp hpi
    have hqeq : q = Prod.swap p := by
      simpa [Prod.swap] using congrArg Prod.swap hqp
    rw [hqeq] at hq
    have hpB := (hinside p).mp hp
    have hqB := (hinside (Prod.swap p)).mp hq
    exact hno _ _ hpB (by simpa [Prod.swap] using hqB)
  have hunion : inside ∪ inside.image Prod.swap ⊆ directedChords := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hsubset hp
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact hswap q (hsubset hq)
  have hbound := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective inside Prod.swap_injective, directedChords_card] at hbound
  rw [hcard] at hbound
  omega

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

/-- The two ring neighbors and one chord obstruction improve the six-cycle
leaf threshold to eight neighbors of each tagged color. -/
theorem six_cycle_with_leaves_of_eight
    {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (hd : 8 ≤ d) (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 d c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1)) :
    ∃ g : Fin 6 → V,
      Function.Injective (Sum.elim f g) ∧
      (∀ i, c (Sym2.mk (f i) (g i)) =
        ((c (Sym2.mk (f i) (f (i + 1)))).1,
          !((c (Sym2.mk (f i) (f (i + 1)))).2))) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (i + 1))))
        (fun i => c (Sym2.mk (f i) (g i)))) := by
  classical
  let ringColor : Fin 6 → Fin 6 × Bool := fun i =>
    c (Sym2.mk (f i) (f (i + 1)))
  let core : Finset V := Finset.univ.image f
  let candidates : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun w => w ≠ f i ∧
      c (Sym2.mk (f i) w) = ((ringColor i).1, !((ringColor i).2)))
  let available : Fin 6 → Finset V := fun i => candidates i \ core
  let allowed : Fin 6 → Finset (Fin 6) := fun i =>
    Finset.univ.filter (fun j => j ≠ i ∧ j ≠ i + 1 ∧ j ≠ i + 5)
  have hallowed : ∀ i, (allowed i).card = 3 := by
    intro i
    fin_cases i <;> decide
  have hcandidates : ∀ i, (candidates i).card = d := by
    intro i
    exact hc (f i) (ringColor i).1 (!((ringColor i).2))
  have hbasic : ∀ i j, f j ∈ candidates i → j ∈ allowed i := by
    intro i j hj
    have hm := (Finset.mem_filter.mp hj).2
    have hself : j ≠ i := by
      intro h
      exact hm.1 (congrArg f h)
    have hnext : j ≠ i + 1 := by
      intro h
      subst j
      have hb : (ringColor i).2 = !((ringColor i).2) := congrArg Prod.snd hm.2
      cases ht : (ringColor i).2 <;> simp [ht] at hb
    have hprev : j ≠ i + 5 := by
      intro h
      subst j
      have hp : (i + 5 : Fin 6) + 1 = i := by fin_cases i <;> decide
      have hcol : c (Sym2.mk (f i) (f (i + 5))) = ringColor (i + 5) := by
        dsimp [ringColor]
        rw [hp, Sym2.eq_swap]
      have heq : (ringColor (i + 5)).1 = (ringColor i).1 := by
        rw [← hcol]
        have hp := congrArg Prod.fst hm.2
        exact hp
      have hidx := hcycle heq
      have hne : (i + 5 : Fin 6) ≠ i := by fin_cases i <;> decide
      exact hne hidx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself, hnext, hprev⟩
  have hsub : ∀ i, candidates i ∩ core ⊆ (allowed i).image f := by
    intro i w hw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    subst w
    exact Finset.mem_image.mpr ⟨j, hbasic i j (Finset.mem_inter.mp hw).1, rfl⟩
  have havailable : ∀ i, 5 ≤ (available i).card := by
    intro i
    have hcount := (Finset.card_le_card (hsub i)).trans (Finset.card_image_le)
    rw [hallowed] at hcount
    have hcard := Finset.card_sdiff_add_card_inter (candidates i) core
    rw [hcandidates] at hcard
    change 5 ≤ (candidates i \ core).card
    omega
  have hextra : ∃ i j : Fin 6, j ∈ allowed i ∧ f j ∉ candidates i := by
    by_cases h02 : f 2 ∈ candidates 0
    · refine ⟨2, 0, by decide, ?_⟩
      intro h20
      have hm02 := (Finset.mem_filter.mp h02).2.2
      have hm20 := (Finset.mem_filter.mp h20).2.2
      have hswap : c (Sym2.mk (f 2) (f 0)) = c (Sym2.mk (f 0) (f 2)) := by
        rw [Sym2.eq_swap]
      have heq : (ringColor 0).1 = (ringColor 2).1 := by
        have h0 := congrArg Prod.fst hm02
        have h2 := congrArg Prod.fst hm20
        have hs := congrArg Prod.fst hswap
        exact h0.symm.trans (hs.symm.trans h2)
      have hbad : (0 : Fin 6) = 2 := hcycle heq
      exact (by decide : (0 : Fin 6) ≠ 2) hbad
    · exact ⟨0, 2, by decide, h02⟩
  have hlarge : ∃ i, 6 ≤ (available i).card := by
    obtain ⟨i, j, hj, hnot⟩ := hextra
    refine ⟨i, ?_⟩
    have hsub' : candidates i ∩ core ⊆ ((allowed i).erase j).image f := by
      intro w hw
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      subst w
      have hlc := (Finset.mem_inter.mp hw).1
      have hne : l ≠ j := by
        intro h
        subst l
        exact hnot hlc
      exact Finset.mem_image.mpr ⟨l,
        Finset.mem_erase.mpr ⟨hne, hbasic i l hlc⟩, rfl⟩
    have hcount := (Finset.card_le_card hsub').trans (Finset.card_image_le)
    rw [Finset.card_erase_of_mem hj, hallowed] at hcount
    have hcard := Finset.card_sdiff_add_card_inter (candidates i) core
    rw [hcandidates] at hcard
    change 6 ≤ (candidates i \ core).card
    omega
  have hhall : ∀ s : Finset (Fin 6), s.card ≤ (s.biUnion available).card := by
    intro s
    by_cases hempty : s = ∅
    · simp [hempty]
    by_cases hfull : s = Finset.univ
    · obtain ⟨i, hi⟩ := hlarge
      have hsub' : available i ⊆ s.biUnion available := by
        intro w hw
        exact Finset.mem_biUnion.mpr ⟨i, by simp [hfull], hw⟩
      have hbig := hi.trans (Finset.card_le_card hsub')
      simpa [hfull] using hbig
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hsub' : available i ⊆ s.biUnion available := by
        intro w hw
        exact Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
      have hbig := (havailable i).trans (Finset.card_le_card hsub')
      have hsmall : s.card < 6 := by
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ s, hfull⟩)
        simpa using hlt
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
        exact (hgoutside j (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)).elim
    | inr i =>
      cases y with
      | inl j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact (hgoutside i (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)).elim
      | inr j =>
        simp only [Sum.elim_inr] at h
        exact congrArg Sum.inr (hg h)
  have hcolors : Function.Injective (Sum.elim
      (fun i => c (Sym2.mk (f i) (f (i + 1))))
      (fun i => c (Sym2.mk (f i) (g i)))) := by
    have h := injective_sum_complement
      (fun i : Fin 6 => (ringColor i).1) (fun i => (ringColor i).2) hcycle
    simpa [ringColor, hgleaf] using h
  exact ⟨g, hvertex, hgleaf, hcolors⟩

/-- Given a projected-color-rainbow six-cycle, seven neighbors of each tagged
color suffice to choose six distinct complementary leaves. The cycle's nine
undirected chords support at most nine directed core-candidate incidences. -/
theorem six_cycle_with_leaves_of_seven
    {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (hd : 7 ≤ d) (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 d c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1)) :
    ∃ g : Fin 6 → V,
      Function.Injective (Sum.elim f g) ∧
      (∀ i, c (Sym2.mk (f i) (g i)) =
        ((c (Sym2.mk (f i) (f (i + 1)))).1,
          !((c (Sym2.mk (f i) (f (i + 1)))).2))) ∧
      Function.Injective (Sum.elim
        (fun i => c (Sym2.mk (f i) (f (i + 1))))
        (fun i => c (Sym2.mk (f i) (g i)))) := by
  classical
  let ringColor : Fin 6 → Fin 6 × Bool := fun i =>
    c (Sym2.mk (f i) (f (i + 1)))
  let core : Finset V := Finset.univ.image f
  let candidates : Fin 6 → Finset V := fun i =>
    Finset.univ.filter (fun w => w ≠ f i ∧
      c (Sym2.mk (f i) w) = ((ringColor i).1, !((ringColor i).2)))
  let available : Fin 6 → Finset V := fun i => candidates i \ core
  let allowed : Fin 6 → Finset (Fin 6) := chordAllowed
  have hallowed : ∀ i, (allowed i).card = 3 := by
    intro i
    exact chordAllowed_card i
  have hcandidates : ∀ i, (candidates i).card = d := by
    intro i
    exact hc (f i) (ringColor i).1 (!((ringColor i).2))
  have hbasic : ∀ i j, f j ∈ candidates i → j ∈ allowed i := by
    intro i j hj
    have hm := (Finset.mem_filter.mp hj).2
    have hself : j ≠ i := by
      intro h
      exact hm.1 (congrArg f h)
    have hnext : j ≠ i + 1 := by
      intro h
      subst j
      have hb : (ringColor i).2 = !((ringColor i).2) := congrArg Prod.snd hm.2
      cases ht : (ringColor i).2 <;> simp [ht] at hb
    have hprev : j ≠ i + 5 := by
      intro h
      subst j
      have hp : (i + 5 : Fin 6) + 1 = i := by fin_cases i <;> decide
      have hcol : c (Sym2.mk (f i) (f (i + 5))) = ringColor (i + 5) := by
        dsimp [ringColor]
        rw [hp, Sym2.eq_swap]
      have heq : (ringColor (i + 5)).1 = (ringColor i).1 := by
        rw [← hcol]
        have hp := congrArg Prod.fst hm.2
        exact hp
      have hidx := hcycle heq
      have hne : (i + 5 : Fin 6) ≠ i := by fin_cases i <;> decide
      exact hne hidx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself, hnext, hprev⟩
  have hsub : ∀ i, candidates i ∩ core ⊆ (allowed i).image f := by
    intro i w hw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    subst w
    exact Finset.mem_image.mpr ⟨j, hbasic i j (Finset.mem_inter.mp hw).1, rfl⟩
  have havailable : ∀ i, 4 ≤ (available i).card := by
    intro i
    have hcount := (Finset.card_le_card (hsub i)).trans (Finset.card_image_le)
    rw [hallowed] at hcount
    have hcard := Finset.card_sdiff_add_card_inter (candidates i) core
    rw [hcandidates] at hcard
    change 4 ≤ (candidates i \ core).card
    omega
  let coreChoices : Fin 6 → Finset (Fin 6) := fun i =>
    Finset.univ.filter (fun j => f j ∈ candidates i)
  have hcoreChoices_sub : ∀ i, coreChoices i ⊆ allowed i := by
    intro i j hj
    exact hbasic i j (Finset.mem_filter.mp hj).2
  have hcoreChoices_image : ∀ i,
      (coreChoices i).image f = candidates i ∩ core := by
    intro i
    ext w
    constructor
    · intro hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hj).2,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    · intro hw
      obtain ⟨j, _, hjw⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
      subst w
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_inter.mp hw).1⟩, rfl⟩
  have hcoreChoices_card (i : Fin 6) :
      (coreChoices i).card = (candidates i ∩ core).card := by
    rw [← hcoreChoices_image i, Finset.card_image_of_injective _ hf]
  have hcoreChoices_no_two_directions : ∀ i j, j ∈ coreChoices i →
      i ∉ coreChoices j := by
    intro i j hji hij
    have hmij : f j ∈ candidates i := (Finset.mem_filter.mp hji).2
    have hmji : f i ∈ candidates j := (Finset.mem_filter.mp hij).2
    have hcolij := (Finset.mem_filter.mp hmij).2.2
    have hcolji := (Finset.mem_filter.mp hmji).2.2
    have hswap : c (Sym2.mk (f j) (f i)) =
        c (Sym2.mk (f i) (f j)) := by
      rw [Sym2.eq_swap]
    have heq : (ringColor i).1 = (ringColor j).1 := by
      have h1 := congrArg Prod.fst hcolij
      have h2 := congrArg Prod.fst hcolji
      have hs := congrArg Prod.fst hswap
      exact h1.symm.trans (hs.symm.trans h2)
    have hidx : i = j := hcycle heq
    have hne : j ≠ i := by
      exact (Finset.mem_filter.mp (hbasic i j hmij)).2.1
    exact hne hidx.symm
  have hcoreChoices_card_bound :=
    orientedChord_card_bound coreChoices hcoreChoices_sub
      hcoreChoices_no_two_directions
  have hpartition (i : Fin 6) :
      (available i).card + (coreChoices i).card = d := by
    have hcount := Finset.card_sdiff_add_card_inter (candidates i) core
    rw [hcandidates i, ← hcoreChoices_card i] at hcount
    omega
  have hhall : ∀ s : Finset (Fin 6), s.card ≤ (s.biUnion available).card := by
    intro s
    by_cases hempty : s = ∅
    · simp [hempty]
    by_cases hsmall : s.card ≤ 4
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hsub' : available i ⊆ s.biUnion available := by
        intro w hw
        exact Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
      have hbig := (havailable i).trans (Finset.card_le_card hsub')
      omega
    · have hlarge : 5 ≤ s.card := by omega
      have hmax : s.card ≤ 6 := by simpa using Finset.card_le_univ s
      by_contra hfail
      have hcase : s.card = 5 ∨ s.card = 6 := by omega
      have hU : (s.biUnion available).card < s.card := by omega
      have havsub (i : Fin 6) (hi : i ∈ s) :
          available i ⊆ s.biUnion available := by
        intro w hw
        exact Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
      rcases hcase with h5 | h6
      · have hU4 : (s.biUnion available).card ≤ 4 := by omega
        have hrow : ∀ i, i ∈ s → 3 ≤ (coreChoices i).card := by
          intro i hi
          have hav := Finset.card_le_card (havsub i hi)
          have hp := hpartition i
          omega
        have hsumLower : s.card * 3 ≤
            ∑ i ∈ s, (coreChoices i).card := by
          calc
            s.card * 3 = ∑ _i ∈ s, (3 : ℕ) := by simp [mul_comm]
            _ ≤ ∑ i ∈ s, (coreChoices i).card :=
              Finset.sum_le_sum (fun i hi => hrow i hi)
        have hsumUpper : (∑ i ∈ s, (coreChoices i).card) ≤
            ∑ i : Fin 6, (coreChoices i).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (by intro i hi hnot; exact Nat.zero_le _)
        have hcontra : 15 ≤ 9 := by
          have h := hsumLower.trans (hsumUpper.trans hcoreChoices_card_bound)
          omega
        omega
      · have hU5 : (s.biUnion available).card ≤ 5 := by omega
        have hrow : ∀ i, i ∈ s → 2 ≤ (coreChoices i).card := by
          intro i hi
          have hav := Finset.card_le_card (havsub i hi)
          have hp := hpartition i
          omega
        have hsumLower : s.card * 2 ≤
            ∑ i ∈ s, (coreChoices i).card := by
          calc
            s.card * 2 = ∑ _i ∈ s, (2 : ℕ) := by simp [mul_comm]
            _ ≤ ∑ i ∈ s, (coreChoices i).card :=
              Finset.sum_le_sum (fun i hi => hrow i hi)
        have hsumUpper : (∑ i ∈ s, (coreChoices i).card) ≤
            ∑ i : Fin 6, (coreChoices i).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
            (by intro i hi hnot; exact Nat.zero_le _)
        have hcontra : 12 ≤ 9 := by
          have h := hsumLower.trans (hsumUpper.trans hcoreChoices_card_bound)
          omega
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
        exact (hgoutside j (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)).elim
    | inr i =>
      cases y with
      | inl j =>
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        exact (hgoutside i (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)).elim
      | inr j =>
        simp only [Sum.elim_inr] at h
        exact congrArg Sum.inr (hg h)
  have hcolors : Function.Injective (Sum.elim
      (fun i => c (Sym2.mk (f i) (f (i + 1))))
      (fun i => c (Sym2.mk (f i) (g i)))) := by
    have h := injective_sum_complement
      (fun i : Fin 6 => (ringColor i).1)
      (fun i : Fin 6 => (ringColor i).2) hcycle
    simpa [ringColor, hgleaf] using h
  exact ⟨g, hvertex, hgleaf, hcolors⟩

end GoldbachCircleToolkit.PairBalancedLeaf
