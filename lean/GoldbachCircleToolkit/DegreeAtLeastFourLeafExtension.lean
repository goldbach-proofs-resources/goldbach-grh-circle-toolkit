/-
Copyright (c) 2026 xsyg490423. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.

For every exact degree d >= 4, a given projected-rainbow six-cycle extends
to six distinct outside leaves after reassigning complementary colors.
The core cycle remains an explicit hypothesis; this does not solve the full
Erdos #811 problem.
-/

import GoldbachCircleToolkit.DegreeFourLeafExtension

namespace GoldbachCircleToolkit.DegreeAtLeastFour

open Finset GoldbachCircleToolkit.SixPermutationCounts
  GoldbachCircleToolkit.DegreeFourHall

variable {α : Type*} [DecidableEq α]

/-- Two candidate rows have at most 6 d cross-incidences. -/
lemma cross_row_overlap_le_six_mul (d : ℕ) (A B : Fin 6 → Finset α)
    (hB : ∀ i k, i ≠ k → Disjoint (B i) (B k))
    (hA : ∀ i, (A i).card ≤ d) :
    (∑ i : Fin 6, ∑ k : Fin 6, (A i ∩ B k).card) ≤ 6 * d := by
  classical
  have hrow (i : Fin 6) : (∑ k : Fin 6, (A i ∩ B k).card) ≤ d := by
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
      _ ≤ d := hA i
  calc
    (∑ i : Fin 6, ∑ k : Fin 6, (A i ∩ B k).card) ≤
        ∑ _i : Fin 6, d := Finset.sum_le_sum (fun i _ => hrow i)
    _ = 6 * d := by simp

/-- The full matrix of row pairs has at most 90 d cross-incidences. -/
lemma total_cross_overlap_le_ninety_mul (d : ℕ)
    (A : Fin 6 → Fin 6 → Finset α)
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hcard : ∀ j i, (A j i).card ≤ d) :
    (∑ j : Fin 6, ∑ k : Fin 6,
      if j < k then ∑ i : Fin 6, ∑ l : Fin 6,
        (A j i ∩ A k l).card else 0) ≤ 90 * d := by
  have hcount : (∑ j : Fin 6, ∑ k : Fin 6,
      if j < k then (6 : ℕ) else 0) = 90 := by decide
  have hfactor (j : Fin 6) :
      (∑ k : Fin 6, if j < k then 6 * d else 0) =
        (∑ k : Fin 6, if j < k then (6 : ℕ) else 0) * d := by
    calc
      (∑ k : Fin 6, if j < k then 6 * d else 0) =
          ∑ k : Fin 6, (if j < k then 6 else 0) * d := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases h : j < k <;> simp [h]
      _ = _ := (Finset.sum_mul ..).symm
  calc
    _ ≤ ∑ j : Fin 6, ∑ k : Fin 6, if j < k then 6 * d else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : j < k
      · simp only [h, ite_true]
        exact cross_row_overlap_le_six_mul d (A j) (A k)
          (hdisj k) (hcard j)
      · simp [h]
    _ = (∑ j : Fin 6, ∑ k : Fin 6,
        if j < k then (6 : ℕ) else 0) * d := by
      calc
        _ = ∑ j : Fin 6,
            ((∑ k : Fin 6, if j < k then (6 : ℕ) else 0) * d) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hfactor j
        _ = _ := (Finset.sum_mul ..).symm
    _ = 90 * d := by rw [hcount]

/-- Averaging bounds total overlap across all 720 assignments by 2160 d. -/
lemma sum_assignment_overlap_le_2160_mul (d : ℕ)
    (A : Fin 6 → Fin 6 → Finset α)
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hcard : ∀ j i, (A j i).card ≤ d) :
    (∑ p ∈ allPerms, pairOverlap (fun j => A j (p j)) univ) ≤ 2160 * d := by
  classical
  have ht := total_cross_overlap_le_ninety_mul d A hdisj hcard
  calc
    _ = ∑ j : Fin 6, ∑ k : Fin 6, ∑ p ∈ allPerms,
        if j < k then (A j (p j) ∩ A k (p k)).card else 0 := by
      simp only [pairOverlap]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_comm]
    _ ≤ ∑ j : Fin 6, ∑ k : Fin 6,
        if j < k then 24 * ∑ i : Fin 6, ∑ l : Fin 6,
          (A j i ∩ A k l).card else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro k hk
      by_cases h : j < k
      · simp only [h, ite_true]
        exact DegreeFourHall.sum_two_cells_le j k (ne_of_lt h)
          (fun i l => (A j i ∩ A k l).card)
      · simp [h]
    _ = 24 * (∑ j : Fin 6, ∑ k : Fin 6,
        if j < k then ∑ i : Fin 6, ∑ l : Fin 6,
          (A j i ∩ A k l).card else 0) := by
      simp only [Finset.mul_sum, mul_ite, mul_zero]
    _ ≤ 24 * (90 * d) := Nat.mul_le_mul_left 24 ht
    _ = 2160 * d := by omega

/-- The overlap-defect score has average at most 6 d. -/
theorem exists_assignment_score_le_six_mul (d : ℕ)
    (A : Fin 6 → Fin 6 → Finset α) (b : Fin 6 → Fin 6 → ℕ)
    (hdisj : ∀ j i k, i ≠ k → Disjoint (A j i) (A j k))
    (hcard : ∀ j i, (A j i).card ≤ d)
    (hb : (∑ j : Fin 6, ∑ i : Fin 6, b j i) ≤ 18) :
    ∃ p : Equiv.Perm (Fin 6),
      pairOverlap (fun j => A j (p j)) univ +
        d * (∑ j, b j (p j)) ≤ 6 * d := by
  classical
  have hB : (∑ p ∈ allPerms, ∑ j : Fin 6, b j (p j)) ≤ 2160 := by
    calc
      _ = ∑ j : Fin 6, ∑ p ∈ allPerms, b j (p j) := Finset.sum_comm
      _ = ∑ j : Fin 6, 120 * ∑ i : Fin 6, b j i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact DegreeFourHall.sum_single_cell j (b j)
      _ = 120 * (∑ j : Fin 6, ∑ i : Fin 6, b j i) :=
        (Finset.mul_sum ..).symm
      _ ≤ 2160 := by omega
  have hT := sum_assignment_overlap_le_2160_mul d A hdisj hcard
  have hBmul := Nat.mul_le_mul_left d hB
  have hscore : (∑ p ∈ allPerms,
      (pairOverlap (fun j => A j (p j)) univ + d * ∑ j, b j (p j))) ≤
        ∑ _p ∈ allPerms, (6 * d) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, allPerms_card, nsmul_eq_mul]
    omega
  have hnonempty : allPerms.Nonempty := ⟨Equiv.refl _, mem_allPerms _⟩
  obtain ⟨p, hp, hle⟩ := Finset.exists_le_of_sum_le hnonempty hscore
  exact ⟨p, hle⟩

/-- Hall's theorem follows from score at most 6 d when each defect is at most
three and each list has size d minus its defect. -/
theorem exists_sdr_of_score_le_six_mul
    (d : ℕ) (hd : 4 ≤ d) (A : Fin 6 → Finset α) (b : Fin 6 → ℕ)
    (hb : ∀ i, b i ≤ 3)
    (hcard : ∀ i, (A i).card = d - b i)
    (hscore : pairOverlap A univ + d * (∑ i, b i) ≤ 6 * d) :
    ∃ f : Fin 6 → α, Function.Injective f ∧ ∀ i, f i ∈ A i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro s
  by_contra! hfail
  have hs6 : s.card ≤ 6 := by simpa using s.card_le_univ
  have hsub : s ⊆ (Finset.univ : Finset (Fin 6)) := Finset.subset_univ _
  have hp := pairOverlap_mono A hsub
  have ht : (∑ i ∈ s, b i) ≤ ∑ i, b i := Finset.sum_le_sum_of_subset hsub
  have hscoreS : pairOverlap A s + d * (∑ i ∈ s, b i) ≤ 6 * d := by
    calc
      pairOverlap A s + d * (∑ i ∈ s, b i) ≤
          pairOverlap A univ + d * (∑ i, b i) :=
        Nat.add_le_add hp (Nat.mul_le_mul_left d ht)
      _ ≤ 6 * d := hscore
  have hsum : (∑ i ∈ s, (A i).card) + (∑ i ∈ s, b i) =
      d * s.card := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i ∈ s, ((A i).card + b i)) = ∑ i ∈ s, d := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcard i]
        have hbd : b i ≤ d := by
          have hbi := hb i
          omega
        omega
      _ = d * s.card := by simp [Nat.mul_comm]
  have htwo := twice_sum_card_le_pairOverlap_add_three_card_biUnion A s
  have hsize (i : Fin 6) (hi : i ∈ s) :
      (A i).card ≤ (s.biUnion A).card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  have hsmall : s.card * (d + 1 - s.card) ≤ ∑ i ∈ s, b i := by
    calc
      s.card * (d + 1 - s.card) = ∑ _i ∈ s, (d + 1 - s.card) := by
        simp
      _ ≤ ∑ i ∈ s, b i := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := hcard i
        have hs := hsize i hi
        have hbi := hb i
        omega
  have hbSum : (∑ i ∈ s, b i) ≤ 3 * s.card := by
    calc
      (∑ i ∈ s, b i) ≤ ∑ i ∈ s, 3 := Finset.sum_le_sum fun i _ => hb i
      _ = 3 * s.card := by simp [Nat.mul_comm]
  have hspos : 0 < s.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hspos
  have hdle8 : d ≤ 8 := by
    have hc := hcard i
    have hs := hsize i hi
    have hb' := hb i
    omega
  interval_cases d <;> interval_cases hk : s.card <;> simp_all <;> omega

end GoldbachCircleToolkit.DegreeAtLeastFour

namespace GoldbachCircleToolkit.PairBalancedLeaf

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact degree d partitions each candidate list into outside candidates and
core vertices. -/
lemma complementaryAvailable_card_add_defect_eq_degree
    (d : ℕ) (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 d c) (f : Fin 6 → V) (j i : Fin 6) :
    (complementaryAvailable c f j i).card + complementaryDefect c f j i = d := by
  have hcard : (complementaryCandidates c f j i).card = d := by
    simpa only [complementaryCandidates] using hc (f j)
      (c (Sym2.mk (f i) (f (i + 1)))).1
      (!((c (Sym2.mk (f i) (f (i + 1)))).2))
  simpa only [complementaryAvailable, complementaryDefect, hcard] using
    Finset.card_sdiff_add_card_inter (complementaryCandidates c f j i)
      (Finset.univ.image f)

/-- The degree-weighted score for a reassignment of complementary colors. -/
def complementaryAssignmentScoreAtDegree (d : ℕ)
    (c : Sym2 V → Fin 6 × Bool) (f : Fin 6 → V)
    (pi : Equiv.Perm (Fin 6)) : ℕ :=
  DegreeFourHall.pairOverlap (fun j => complementaryAvailable c f j (pi j))
    Finset.univ + d * ∑ j, complementaryDefect c f j (pi j)

/-- A projected-rainbow six-cycle extends at every exact degree d >= 4,
assuming a permutation with score at most 6 d. -/
theorem six_cycle_with_reassigned_leaves_of_degree_of_score
    (d : ℕ) (hd : 4 ≤ d) (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 d c)
    (f : Fin 6 → V) (hf : Function.Injective f)
    (hcycle : Function.Injective
      (fun i : Fin 6 => (c (Sym2.mk (f i) (f (i + 1)))).1))
    (pi : Equiv.Perm (Fin 6))
    (hscore : complementaryAssignmentScoreAtDegree d c f pi ≤ 6 * d) :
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
  let cand : Fin 6 → Fin 6 → Finset V := complementaryCandidates c f
  have hcand : ∀ j i, (cand j i).card = d := by
    intro j i
    simpa [cand, complementaryCandidates] using
      hc (f j) (missingColor i).1 (missingColor i).2
  let core : Finset V := Finset.univ.image f
  let available : Fin 6 → Finset V := fun j => cand j (pi j) \ core
  let coreChoices : Fin 6 → Finset (Fin 6) := fun j =>
    Finset.univ.filter (fun l => f l ∈ cand j (pi j))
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
        ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_inter.mp hw).1⟩, rfl⟩
  have hcoreChoices_card (j : Fin 6) :
      (coreChoices j).card = (cand j (pi j) ∩ core).card := by
    rw [← hcoreChoices_image j, Finset.card_image_of_injective _ hf]
  have hpartition (j : Fin 6) :
      (available j).card + (coreChoices j).card = d := by
    have hcount := Finset.card_sdiff_add_card_inter (cand j (pi j)) core
    rw [hcand j (pi j), ← hcoreChoices_card j] at hcount
    simpa [available] using hcount
  have havailableDef :
      available = fun j => complementaryAvailable c f j (pi j) := by
    funext j
    simp [available, complementaryAvailable, cand, core]
  have hdefect (j : Fin 6) :
      (coreChoices j).card = complementaryDefect c f j (pi j) := by
    simpa [complementaryDefect, cand, core] using hcoreChoices_card j
  have hcoreChoices_le_three (j : Fin 6) : (coreChoices j).card ≤ 3 := by
    rw [hdefect]
    exact complementaryDefect_le_three c f hcycle j (pi j)
  have hscore' : DegreeFourHall.pairOverlap available Finset.univ +
      d * (∑ j, (coreChoices j).card) ≤ 6 * d := by
    simpa [complementaryAssignmentScoreAtDegree, havailableDef, hdefect] using hscore
  have hcard (j : Fin 6) :
      (available j).card = d - (coreChoices j).card := by
    have h := hpartition j
    omega
  obtain ⟨g, hg, hgm⟩ :=
    DegreeAtLeastFour.exists_sdr_of_score_le_six_mul d hd
      available (fun j => (coreChoices j).card)
      hcoreChoices_le_three hcard hscore'
  have hgm' (j : Fin 6) :
      g j ∈ cand j (pi j) \ core := by
    simpa [available] using hgm j
  have hgoutside : ∀ j, g j ∉ core := by
    intro j hj
    exact (Finset.mem_sdiff.mp (hgm' j)).2 hj
  have hgleaf : ∀ j, c (Sym2.mk (f j) (g j)) = missingColor (pi j) := by
    intro j
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hgm' j)).1).2.2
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

/-- Every exact degree d >= 4 projected-rainbow core extends by six distinct
leaves after reassigning complementary colors. -/
theorem six_cycle_with_reassigned_leaves_of_degree_at_least_four
    (d : ℕ) (hd : 4 ≤ d) (c : Sym2 V → Fin 6 × Bool)
    (hc : twoTagBalanced 6 d c)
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
  have hcard (j i : Fin 6) : (complementaryAvailable c f j i).card ≤ d := by
    have h := complementaryAvailable_card_add_defect_eq_degree d c hc f j i
    omega
  obtain ⟨pi, hscore⟩ := DegreeAtLeastFour.exists_assignment_score_le_six_mul d
    (complementaryAvailable c f) (complementaryDefect c f)
    (complementaryAvailable_disjoint c f hcycle) hcard
    (complementaryDefect_sum_le_eighteen c f hcycle)
  exact ⟨pi, six_cycle_with_reassigned_leaves_of_degree_of_score
    d hd c hc f hf hcycle pi (by
      simpa [complementaryAssignmentScoreAtDegree] using hscore)⟩

end GoldbachCircleToolkit.PairBalancedLeaf
