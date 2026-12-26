/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.HeldoutCapacityKit

/-! A prediction learned under approximate column caps still witnesses
the true response. Its comparison with every control is simultaneous. -/
namespace GoldbachCircleToolkit.HeldoutCapacity.Examples
open Finset

/-- The same attenuation retains a response and bounds its correlation with a control. -/
theorem retainedControlDemo {I : Type*} {s : Finset I} {f g E T X G : I → ℝ}
    (hf : ∀ b ∈ s, f b ≤ E b) (hg : ∀ b ∈ s, 0 ≤ g b)
    (ht : ∀ b ∈ s, g b ≤ T b)
    (ho : (∑ b ∈ s, min (f b) (T b)) ≤ ∑ b ∈ s, g b)
    (he : ∀ b ∈ s, 0 ≤ E b) (hn : ∀ b ∈ s, 0 ≤ G b)
    (hx : ∀ b ∈ s, X b ^ 2 ≤ E b * G b) :
    let r := Retained.ratio g T
    (∑ b ∈ s, f b) ≤ (∑ b ∈ s, r b * E b) + ∑ b ∈ s, |E b - T b| ∧
    |∑ b ∈ s, r b * X b| ^ 2 ≤ (∑ b ∈ s, r b * E b) * ∑ b ∈ s, G b := by
  let r := Retained.ratio g T
  refine ⟨CapacityTransfer.transfer_sharp hf hg ht ho, ?_⟩
  have hr (b) (hb : b ∈ s) := Retained.slot (hg b hb) (ht b hb)
  have h0 (b) (hb : b ∈ s) : 0 ≤ r b * E b := mul_nonneg (hr b hb).1 (he b hb)
  have h1 (b) (hb : b ∈ s) : r b * E b ≤ E b :=
    mul_le_of_le_one_left (he b hb) (hr b hb).2.1
  have eq : (∑ b ∈ s, r b * X b) =
      ∑ b ∈ s, Retained.ratio (fun i => r i * E i) E b * X b := by
    refine sum_congr rfl fun b hb => ?_
    rcases (he b hb).eq_or_lt with h | h
    · have hh := hx b hb
      rw [← h, zero_mul] at hh
      have hz : X b = 0 := by nlinarith
      simp [hz]
    · simp [Retained.ratio, mul_div_cancel_right₀ _ h.ne']
  change |∑ b ∈ s, r b * X b| ^ 2 ≤ _
  rw [eq]
  exact Retained.reading (f := fun i => r i * E i) h0 h1 hn hx

end GoldbachCircleToolkit.HeldoutCapacity.Examples
