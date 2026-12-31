import GoldbachCircleToolkit.ResidueBudgetKit

/-!
# Exact cutoff from unequal bounds

The generators are the five integers from 11 to 15. Modulo 11, two copies
of the list ending at 15 contribute four new residues each, and one list
ending at 13 contributes two more. The combined cost is 43. Repeating
only the longer list three times would cost 45.
-/

namespace GoldbachCircleToolkit.Examples

open GoldbachCircleToolkit.ResidueBudgetKit

/-- Every natural number from 33 on is representable, and 32 is missing. -/
theorem residueBudgetKitDemo : FrobeniusNumber 32 (Set.Icc 11 15) := by
  rw [frobeniusNumber_iff]
  constructor
  · intro h
    have bounds : ∃ k : ℕ, 11 * k ≤ 32 ∧ 32 ≤ 15 * k := by
      generalize 32 = m at h ⊢
      induction h using AddSubmonoid.closure_induction with
      | mem x hx => exact ⟨1, by simpa using hx.1, by simpa using hx.2⟩
      | zero => exact ⟨0, by decide⟩
      | add x y _ _ hx hy =>
        obtain ⟨i, hi, hi'⟩ := hx
        obtain ⟨j, hj, hj'⟩ := hy
        exact ⟨i + j, by omega⟩
    omega
  · intro n hn
    have h11 : 11 ∈ AddSubmonoid.closure (Set.Icc 11 15 : Set ℕ) :=
      AddSubmonoid.subset_closure (Set.mem_Icc.mpr ⟨le_rfl, by decide⟩)
    let B : Fin 3 → ℕ := fun i => if i = 2 then 13 else 15
    let W : Fin 3 → Finset ℕ := fun i => Finset.Icc 12 (B i)
    refine mem_of_lists (by decide : Nat.Prime 11) h11 Finset.univ B W ?_ ?_ ?_
    · intro i _ m hm
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
      have hb : B i ≤ 15 := by unfold B; split <;> decide
      exact ⟨AddSubmonoid.subset_closure (Set.mem_Icc.mpr ⟨by omega, hu.trans hb⟩), hu⟩
    · decide +kernel
    · have hs : ∑ i : Fin 3, B i = 43 := by decide +kernel
      omega

end GoldbachCircleToolkit.Examples
