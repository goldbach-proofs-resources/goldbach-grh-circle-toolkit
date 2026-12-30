import GoldbachCircleToolkit.ReachDelayKit

/-!
# Equality on directed cycles

Each vertex can either report its own label or move one step clockwise.
All targets have a vertex still waiting at time `n - 1`, and every miss
budget is exhausted. This attains the delay bound for arbitrary cycle size.
-/

namespace GoldbachCircleToolkit.ReachDelayKit

open Finset
open scoped Classical

variable {n : ℕ} [NeZero n]

private theorem cycle_sinks (z : ZMod n) :
    HasSinks univ (fun x => {x + 1}) Eq z := by
  intro U _ hu hm
  by_contra! he
  obtain ⟨x, hx⟩ := hu
  have all (i : ℕ) : x + (i : ZMod n) ∈ U := by
    induction i with
    | zero => simpa
    | succ i ih =>
      obtain ⟨y, hy, hu⟩ := he _ ih
      rw [mem_singleton] at hy
      simpa only [hy, Nat.cast_succ, ← add_assoc] using hu
  have h := all (z - x).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at h
  exact hm z h rfl

private theorem cycle_late (z : ZMod n) :
    (waiting univ (fun x => {x + 1}) Eq z (n - 1)).Nonempty := by
  have bound (t : ℕ) (x : ZMod n) (h : Reaches (fun y => {y + 1}) Eq z t x) :
      ∃ i : ℕ, i < t ∧ x + (i : ZMod n) = z := by
    induction t generalizing x with
    | zero => exact False.elim h
    | succ t ih =>
      rcases h with h | ⟨y, hy, h⟩
      · exact ⟨0, Nat.zero_lt_succ _, by simpa⟩
      · obtain ⟨i, hi, h⟩ := ih y h
        rw [mem_singleton] at hy
        exact ⟨i + 1, Nat.succ_lt_succ hi, by
          simpa only [hy, Nat.cast_succ, add_assoc, add_comm (1 : ZMod n)] using h⟩
  refine ⟨z + 1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro h
  obtain ⟨i, hi, he⟩ := bound _ _ h
  have eq : ((i + 1 : ℕ) : ZMod n) = 0 := by
    apply add_left_cancel (a := z)
    simpa only [Nat.cast_succ, add_assoc, add_comm (1 : ZMod n), add_zero] using he
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega : i + 1 < n)
    ((CharP.cast_eq_zero_iff (ZMod n) n _).mp eq)

/-- The cardinality inequality is attained with an allowance of `n - 1`. -/
theorem cycleEquality (n : ℕ) [NeZero n] :
    let G : Finset (ZMod n) := univ
    let out := fun x : ZMod n => ({x + 1} : Finset (ZMod n))
    (∀ z ∈ G, HasSinks G out Eq z) ∧
    (∀ x ∈ G, (G.filter fun z => ¬ x = z).card = (n - 1) * (out x).card) ∧
    (G.filter fun z => (waiting G out Eq z (n - 1)).Nonempty).card * (n - 1) ^ 2 =
      (G.card - 1) * (G.card * (n - 1)) := by
  intro G out
  refine ⟨fun z _ => cycle_sinks z, ?_, ?_⟩
  · intro x _
    change (G.filter fun z => x ≠ z).card = _
    rw [filter_ne, card_erase_of_mem (mem_univ _)]
    simp [out, ZMod.card]
  · rw [filter_true_of_mem (fun z _ => cycle_late z)]
    simp only [G, card_univ, ZMod.card]
    ring

end GoldbachCircleToolkit.ReachDelayKit
