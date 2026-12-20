/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ClippedAllocationKit

/-! Three unit caps with a partially filled middle coordinate. -/

open GoldbachCircleToolkit.ClippedAllocation

namespace GoldbachCircleToolkit.ClippedAllocationDemo

/-- At rates 1, 2, 3 and budget 2, filling 1, 1/2, 0 is optimal.
The comparison permits arbitrary nonnegative allocations above the caps. -/
theorem threeRatesDemo (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : x + 2 * y + 3 * z ≤ 2) :
    min x 1 + min y 1 + min z 1 ≤ 3 / 2 := by
  let triple (a b c : ℝ) : Option Bool → ℝ
    | none => a
    | some true => b
    | some false => c
  let rate := triple 1 2 3
  let a := triple 1 (1 / 2) 0
  have cert : Certificate rate (fun _ => 1) a 2 (1 / 2) := by
    constructor
    · rintro (_ | (_ | _)) <;> norm_num [a, triple]
    · rintro (_ | (_ | _)) <;> norm_num [a, triple]
    · norm_num [Fintype.sum_option, Fintype.sum_bool, rate, a, triple]
    · norm_num
    · norm_num [Fintype.sum_option, Fintype.sum_bool, rate, a, triple]
    · rintro (_ | (_ | _)) <;> norm_num [rate, a, triple]
    · rintro (_ | (_ | _)) <;> norm_num [rate, a, triple]
  have hr : ∀ i, 0 ≤ rate i := by rintro (_ | (_ | _)) <;> norm_num [rate, triple]
  have hb : ∀ i, 0 ≤ triple x y z i := by
    rintro (_ | (_ | _)) <;> assumption
  have hc : ∑ i, rate i * triple x y z i ≤ 2 := by
    simpa [Fintype.sum_option, Fintype.sum_bool, rate, triple, add_assoc] using he
  have h := certified_optimal cert hr hb hc
  simp_rw [min_eq_left (cert.capped _)] at h
  simp only [Fintype.sum_option, Fintype.sum_bool, a, triple] at h
  linarith

end GoldbachCircleToolkit.ClippedAllocationDemo
