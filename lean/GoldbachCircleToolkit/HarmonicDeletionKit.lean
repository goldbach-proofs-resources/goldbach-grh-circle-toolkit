import Mathlib

/-!
# Harmonic bounds for deletion from finite families

For a monotone integer count, the fraction lost in a deletion is at most the
drop of its harmonic number. Summing this inequality over counts gives a
single bound even when several counts decrease at once.

* `exists_stable_subset` applies to any real objective on subsets.
* `exists_incidence_subset` retains a weighted family in which each covered
  point carries more weight than the sum of the shares due on all its sets.

Original contribution by catouse with OpenAI Codex, Apache-2.0.
-/

namespace GoldbachCircleToolkit.HarmonicDeletion

open Finset

/-- If `n` drops to `m`, each removed unit contributes at least `1 / n`.
The zero count case is included. -/
theorem fraction_le_harmonic_sub {m n : ℕ} (h : m ≤ n) :
    ((n - m : ℕ) : ℝ) / n ≤ (harmonic n : ℝ) - harmonic m := by
  have sub : range m ⊆ range n := range_mono h
  rw [harmonic, harmonic, Rat.cast_sum, Rat.cast_sum, ← sum_sdiff_eq_sub sub]
  calc
    _ = ∑ _ ∈ range n \ range m, (n : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset sub, card_range, card_range, div_eq_mul_inv]
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [Rat.cast_inv, Rat.cast_natCast]
      exact inv_anti₀ (by positivity) (Nat.cast_le.mpr (mem_range.mp (mem_sdiff.mp hj).1))

variable {ι α β : Type*}

/-- Pay for the relative losses of every count with one decrease in potential. -/
theorem sum_fraction_le_sub (I : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i)
    (m n : ι → ℕ) (hmn : ∀ i ∈ I, m i ≤ n i) :
    (∑ i ∈ I, p i * (((n i - m i : ℕ) : ℝ) / n i)) ≤
      (∑ i ∈ I, p i * harmonic (n i)) - ∑ i ∈ I, p i * harmonic (m i) := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (fraction_le_harmonic_sub (hmn i hi)) (hp i hi)

/-- From any finite set select a subset where *every* proper deletion strictly
decreases the objective by more than the sum of the weighted fractional losses.
The initial cost is reduced by the potential still present at the end. -/
theorem exists_stable_subset (U : Finset α) (f : Finset α → ℝ)
    (I : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i)
    (c : ι → Finset α → ℕ) (hc : ∀ i ∈ I, Monotone (c i)) :
    ∃ F ⊆ U, f U - f F ≤
        (∑ i ∈ I, p i * harmonic (c i U)) - ∑ i ∈ I, p i * harmonic (c i F) ∧
      ∀ A ⊂ F, (∑ i ∈ I, p i * (((c i F - c i A : ℕ) : ℝ) / c i F)) < f F - f A := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : ∀ A ⊂ U,
        (∑ i ∈ I, p i * (((c i U - c i A : ℕ) : ℝ) / c i U)) < f U - f A
    · exact ⟨U, Subset.rfl, by simp, h⟩
    push Not at h
    obtain ⟨A, hA, hcost⟩ := h
    obtain ⟨F, hF, hfee, stable⟩ := ih A hA
    have step := hcost.trans (sum_fraction_le_sub I p hp (fun i => c i A) (fun i => c i U)
      (fun i hi => hc i hi hA.subset))
    exact ⟨F, hF.trans hA.subset, by linarith only [step, hfee], stable⟩

/-- Each object `a` covers the points in `R a`. Distribute price `p i` equally
among the covered points of `S i`. A point may belong to many sets, and an
object may cover many points. Removing all objects through a point loses at
least that point's share of each incident count. -/
theorem exists_incidence_subset [DecidableEq β] (U : Finset α) (w : α → ℝ)
    (R : α → Finset β) (I : Finset ι) (S : ι → Finset β)
    (p : ι → ℝ) (hp : ∀ i ∈ I, 0 ≤ p i) :
    ∃ F ⊆ U, (∑ a ∈ U, w a) - (∑ a ∈ F, w a) ≤
        ∑ i ∈ I, p i * harmonic (U.biUnion R ∩ S i).card ∧
      ∀ x ∈ F.biUnion R, (∑ i ∈ I with x ∈ S i, p i / (F.biUnion R ∩ S i).card) <
        ∑ a ∈ F with x ∈ R a, w a := by
  classical
  let c (i : ι) (F : Finset α) := (F.biUnion R ∩ S i).card
  have mono {A F : Finset α} (h : A ⊆ F) (i : ι) : A.biUnion R ∩ S i ⊆ F.biUnion R ∩ S i :=
    inter_subset_inter (biUnion_subset_biUnion_of_subset_left R h) Subset.rfl
  obtain ⟨F, hF, fee, stable⟩ := exists_stable_subset U (fun A => ∑ a ∈ A, w a)
    I p hp c (fun i _ _ _ h => card_le_card (mono h i))
  refine ⟨F, hF, fee.trans (sub_le_self _ (sum_nonneg fun i hi =>
    mul_nonneg (hp i hi) (by unfold harmonic; positivity))), ?_⟩
  intro x hx
  let A := F.filter fun a => x ∉ R a
  have gone : x ∉ A.biUnion R := by
    intro h
    obtain ⟨a, ha, hax⟩ := mem_biUnion.mp h
    exact (mem_filter.mp ha).2 hax
  have hA : A ⊂ F :=
    ⟨filter_subset .., fun rev => gone (biUnion_subset_biUnion_of_subset_left R rev hx)⟩
  have lost : F.filter (fun a => x ∈ R a) = F \ A := by ext; simp [A]; tauto
  rw [lost, sum_sdiff_eq_sub hA.subset, sum_filter]
  apply lt_of_le_of_lt _ (stable A hA)
  refine sum_le_sum fun i hi => ?_
  split
  · next hxi =>
      have lt : c i A < c i F := card_lt_card ⟨mono hA.subset i,
        fun rev => gone (mem_inter.mp (rev (mem_inter.mpr ⟨hx, hxi⟩))).1⟩
      have one : (1 : ℝ) ≤ ((c i F - c i A : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt lt
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (hp i hi) one) (Nat.cast_nonneg (c i F))
  · exact mul_nonneg (hp i hi) (by positivity)

end GoldbachCircleToolkit.HarmonicDeletion
