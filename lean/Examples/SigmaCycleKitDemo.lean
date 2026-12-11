import GoldbachCircleToolkit.SigmaCycleKit

/-!
End-to-end demo for `SigmaCycleKit`: the three concrete `Φ₃`-cycles found in the platform
data, the two-cycle produced by the abstract closed-set argument, the modular constraint on
edge targets, and the `C₃` / excess arithmetic.
-/

namespace GoldbachCircleToolkitExamples.SigmaCycle

open GoldbachCircleToolkit.SigmaCycleKit

/-- The mixed 4-cycle `3 → 13 → 61 → 97 → 3` (the only 4-cycle of the `Φ₃`-graph below `10⁷`;
it contains the prime `3`). -/
theorem fourCycleDemo : isCycle [3, 13, 61, 97] := by
  unfold isCycle
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    norm_num at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · intro e he
    unfold rotate at he
    norm_num at he
    rcases he with rfl | rfl | rfl | rfl <;> norm_num [edge, phi3]

/-- The pure 5-cycle `151 → 1093 → 398581 → 1621 → 9631 → 151`. -/
theorem fiveCycleDemo : isCycle [151, 1093, 398581, 1621, 9631] := by
  unfold isCycle
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    norm_num at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro e he
    unfold rotate at he
    norm_num at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> norm_num [edge, phi3]

/-- The pure 6-cycle `7 → 19 → 127 → 5419 → 1009 → 9181 → 7`. -/
theorem sixCycleDemo : isCycle [7, 19, 127, 5419, 1009, 9181] := by
  unfold isCycle
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    norm_num at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro e he
    unfold rotate at he
    norm_num at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [edge, phi3]

/-- The abstract closed-set argument instantiated at `S = {3, 13}`: the `Φ₃`-edges
`3 → 13` and `13 → 3` close up, so `closed_set_has_cycle` produces a directed cycle. -/
theorem closedSetDemo :
    ∃ n : ℕ, ∃ hn : 0 < n, ∃ p : Fin n → ℕ,
      Function.Injective p ∧ (∀ i : Fin n, p i ∈ ({3, 13} : Finset ℕ)) ∧
        ∀ i : Fin n, edge (p i) (p (finSucc hn i)) := by
  refine closed_set_has_cycle {3, 13} edge ⟨3, by simp⟩ ?_
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact ⟨13, by simp, by decide, by norm_num [phi3]⟩
  · exact ⟨3, by simp, by decide, by norm_num [phi3]⟩

/-- The periodic-orbit form of the same argument, at `f = id` (whose only period is `1`). -/
theorem periodicDemo (y : ℕ) :
    ∃ n : ℕ, ∃ hn : 0 < n,
      Function.Injective (fun i : Fin n => ((id : ℕ → ℕ)^[i.1]) y) ∧
        ∀ i : Fin n,
          (id : ℕ → ℕ) (((id : ℕ → ℕ)^[i.1]) y) = ((id : ℕ → ℕ)^[(finSucc hn i).1]) y := by
  exact exists_cycle_of_periodic (id : ℕ → ℕ) y ⟨1, by norm_num, rfl⟩

/-- Modular constraint on edge targets: `3 ∣ phi3 7`, the target `19` of `7 → 19` is
`≡ 1 (mod 3)`, and `7` is not a target of itself. -/
theorem targetModThreeDemo :
    (3 ∣ phi3 7 ↔ 7 % 3 = 1) ∧ (edge 7 19 → 19 % 3 = 1) ∧ ¬ edge 7 7 := by
  refine ⟨phi3_three_dvd_iff 7, ?_, edge_irrefl (by decide : Nat.Prime 7)⟩
  intro h
  exact edge_target_mod_three h (by norm_num)

/-- `C₃` and excess arithmetic on the edge `7 → 19`: `C₃(7) = 19`, `C₃` grew past its input,
`excess 7 19 = 1`, and the excess-`1` edge is strictly increasing. -/
theorem C3ExcessDemo :
    C3 7 = 19 ∧ 7 < C3 7 ∧ excess 7 19 = 1 ∧ 7 < 19 := by
  refine ⟨?_, C3_gt (by norm_num : 2 ≤ 7), ?_, ?_⟩
  · rw [C3, phi3]
    norm_num
  · rw [excess, phi3]
    norm_num
  · exact excess_one_gt (by decide : Nat.Prime 7) (by decide : Nat.Prime 19)
      (by norm_num) (by norm_num) (by norm_num [phi3]) (by norm_num [excess, phi3])

/-- Abstract chain termination: a strictly increasing sequence with finite range does not
exist. -/
theorem chainTerminationDemo {S : Finset ℕ} (f : ℕ → ℕ) (hmem : ∀ k, f k ∈ S)
    (hstrict : ∀ k, f k < f (k + 1)) : False :=
  no_infinite_strict_chain_in_finite_set f hmem hstrict

end GoldbachCircleToolkitExamples.SigmaCycle
