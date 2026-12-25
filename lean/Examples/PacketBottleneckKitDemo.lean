/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.PacketBottleneckKit

/-!
# Omitting one branch changes the optimum

A unit-capacity packet satisfies exactly the true row. The one query permits
both Boolean rows. Removing the true row produces a different problem, even
though the dual certificate on the remaining leaf is valid.
-/

namespace GoldbachCircleToolkit.PacketBottleneck.Demo

private def reward (r : Bool) (_ : Unit) : ℝ := if r then 1 else 0

private def load (_ _ : Unit) : ℝ := 1

private def capacity (_ : Unit) : ℝ := 1

/-- The full disjunction has value one. Its two children can use different
prices, and the zero-reward child can use twice the required dual mass. -/
theorem two_row_optimum :
    IsGreatest (achievable (fun _ : Unit => (Finset.univ : Finset Bool))
      reward load capacity) 1 := by
  apply branch_optimal
  · apply Certified.split [] ()
    intro r _
    cases r with
    | false =>
      apply Certified.leaf [false] (fun _ => 0) (fun _ => 1 + 1)
      · simp
      · exact fun _ => add_nonneg zero_le_one zero_le_one
      · simp
      · simp [reward]
      · simp
    | true =>
      apply Certified.leaf [true] (fun _ => 1) (fun _ => 1)
      all_goals simp [reward, load, capacity]
  · refine ⟨zero_le_one, fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩
    · simp [load, capacity]
    · exact fun _ => ⟨true, Finset.mem_univ _, by simp [reward]⟩

/-- Retaining only the false row gives a certified value of zero. -/
theorem missing_branch_optimum :
    IsGreatest (achievable (fun _ : Unit => ({false} : Finset Bool))
      reward load capacity) 0 := by
  apply branch_optimal
  · apply Certified.split [] ()
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    apply Certified.leaf [false] (fun _ => 0) (fun _ => 1)
    all_goals simp [reward]
  · refine ⟨le_rfl, fun _ => 0, fun _ => le_rfl, ?_, ?_⟩
    · simp [capacity]
    · exact fun _ => ⟨false, Finset.mem_singleton_self _, by simp⟩

end GoldbachCircleToolkit.PacketBottleneck.Demo
