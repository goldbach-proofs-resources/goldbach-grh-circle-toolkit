import GoldbachCircleToolkit.FinitePackingsKit

namespace GoldbachCircleToolkitExamples

open Finset GoldbachCircleToolkit.FinitePackings

/-- A four-cycle has two unordered pairs of disjoint edges. There are four
choices of a first edge and exactly one choice of a second edge. -/
theorem finitePackingsDemo :
    (packings ({{0, 1}, {1, 2}, {2, 3}, {3, 0}} : Finset (Finset ℕ)) 2).card = 2 := by
  let A : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {2, 3}, {3, 0}}
  let b (i : ℕ) : ℝ := if i = 0 then 4 else 1
  have hb (i : ℕ) (_ : i < 2) : 0 ≤ b i := by unfold b; split <;> norm_num
  have step (i : ℕ) (hi : i < 2) (T : Finset (Finset ℕ)) (hT : T ∈ packings A i) :
      ((extensions A T).card : ℝ) = b i := by
    obtain ⟨hsub, hc, _⟩ := mem_packings.mp hT
    interval_cases i
    · have h : T = ∅ := card_eq_zero.mp hc
      subst T
      have h : (extensions A ∅).card = 4 := by unfold A; decide
      simp [h, b]
    · obtain ⟨s, rfl⟩ := card_eq_one.mp hc
      have hs := singleton_subset_iff.mp hsub
      simp only [A, mem_insert, mem_singleton] at hs
      have h : (extensions A {s}).card = 1 := by
        rcases hs with rfl | rfl | rfl | rfl <;> unfold A <;> decide
      simp [h, b]
  have h := packings_card_prod_bounds A b b 2 hb hb
    (fun i hi T hT ↦ ⟨(step i hi T hT).ge, (step i hi T hT).le⟩)
  have he : (↑(Nat.factorial 2) : ℝ) * (packings A 2).card = ∏ i ∈ range 2, b i :=
    le_antisymm h.2 h.1
  norm_num [Nat.factorial, prod_range_succ, b] at he
  change (packings A 2).card = 2
  exact_mod_cast (show ((packings A 2).card : ℝ) = 2 by linarith)

/-- Disjointness alone would incorrectly permit the empty set a second time. -/
theorem usedEmptySetDemo :
    extensions ({∅, {0}} : Finset (Finset ℕ)) {∅} = {{0}} := by decide

end GoldbachCircleToolkitExamples
