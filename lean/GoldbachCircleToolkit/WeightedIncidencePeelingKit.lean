import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simultaneous peeling with overlapping rows

Theorem exists_stable_preserving charges the removed signed sum to a sum of row
thresholds, even with overlap. Theorem exists_greatest_stable gives the greatest
surviving set when all initial edge weights are nonnegative. Empty rows are allowed.

Independent Mathlib implementation by ZanyDReam with OpenAI Codex assistance.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.WeightedIncidencePeelingKit

open Finset

variable {Edge Row : Type*} [DecidableEq Edge]
  (hit : Row → Edge → Prop) [∀ v, DecidablePred (hit v)]
  (w : Edge → ℝ) (T : Row → ℝ)

/-- Every surviving incidence lies on a row strictly above threshold. -/
def Stable (E : Finset Edge) (V : Finset Row) : Prop :=
  ∀ v ∈ V, (E.filter (hit v)).Nonempty → T v < ∑ e ∈ E.filter (hit v), w e

/-- Remove the currently light row, then reconsider all other rows.
The accounting even allows signed edge weights. -/
theorem exists_stable_preserving (E : Finset Edge) (V : Finset Row) (hT : ∀ v ∈ V, 0 ≤ T v) :
    ∃ K ⊆ E, Stable hit w T K V ∧ (∑ e ∈ E \ K, w e) ≤ (∑ v ∈ V, T v) ∧
      ((∀ e ∈ E, 0 ≤ w e) → ∀ A ⊆ E, Stable hit w T A V → A ⊆ K) := by
  classical
  induction V using Finset.strongInductionOn generalizing E with
  | _ V ih =>
    by_cases done : Stable hit w T E V
    · exact ⟨E, Subset.rfl, done, by simpa using (sum_nonneg hT), fun _ _ h _ => h⟩
    unfold Stable at done
    push Not at done
    obtain ⟨v, hv, _, light⟩ := done
    let F := E \ E.filter (hit v)
    have hFE : F ⊆ E := sdiff_subset
    obtain ⟨K, hK, stable, budget, keep⟩ := ih (V.erase v) (erase_ssubset hv) F
      (fun i hi => hT i (mem_of_mem_erase hi))
    have hKE := hK.trans hFE
    refine ⟨K, hKE, ?_, ?_, ?_⟩
    · intro i hi hn
      by_cases eq : i = v
      · subst i
        obtain ⟨e, he⟩ := hn
        obtain ⟨hek, hev⟩ := mem_filter.mp he
        exact ((mem_sdiff.mp (hK hek)).2 (mem_filter.mpr ⟨hKE hek, hev⟩)).elim
      exact stable i (mem_erase.mpr ⟨eq, hi⟩) hn
    · have split : (∑ e ∈ F, w e) + (∑ e ∈ E.filter (hit v), w e) = ∑ e ∈ E, w e :=
        sum_sdiff (filter_subset _ _)
      rw [sum_sdiff_eq_sub hK] at budget
      rw [sum_sdiff_eq_sub hKE, ← split, add_sub_right_comm, ← sum_erase_add V T hv]
      exact add_le_add budget light

    · intro hw A hA hstable
      have hAF : A ⊆ F := by
        intro e he
        refine mem_sdiff.mpr ⟨hA he, fun hv' => ?_⟩
        have large := hstable v hv ⟨e, mem_filter.mpr ⟨he, (mem_filter.mp hv').2⟩⟩
        have mono : (∑ x ∈ A.filter (hit v), w x) ≤ ∑ x ∈ E.filter (hit v), w x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hA)
            (fun x hx _ => hw x (mem_filter.mp hx).1)
        exact (not_lt_of_ge light) (large.trans_le mono)
      exact keep (fun e he => hw e (hFE he)) A hAF
        (fun i hi => hstable i (mem_of_mem_erase hi))

/-- Under nonnegative edge weights the remaining set is the greatest stable
subset, so it is independent of which light rows were chosen. -/
theorem exists_greatest_stable (E : Finset Edge) (V : Finset Row)
    (hw : ∀ e ∈ E, 0 ≤ w e) (hT : ∀ v ∈ V, 0 ≤ T v) :
    ∃ K ⊆ E, Stable hit w T K V ∧ (∑ e ∈ E \ K, w e) ≤ (∑ v ∈ V, T v) ∧
      ∀ A ⊆ E, Stable hit w T A V → A ⊆ K := by
  obtain ⟨K, hK, stable, budget, keep⟩ := exists_stable_preserving hit w T E V hT
  exact ⟨K, hK, stable, budget, keep hw⟩

end GoldbachCircleToolkit.WeightedIncidencePeelingKit
