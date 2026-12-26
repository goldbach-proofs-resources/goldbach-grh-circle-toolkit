/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CyclicSupportEnergyKit

namespace GoldbachCircleToolkit.CyclicSupportEnergy

open Finset FrequencyGrid

/-- Periods four and six in order twelve give a squared bound of eight.
Their off-diagonal overlap has size two. -/
theorem twoPeriodsDemo (F : ZMod 12 → Bool → ℂ) (x : Bool → ℂ)
    (hs : ∀ b r, r ∉ grid 12 (if b then 4 else 6) → F r b = 0)
    (hf : ∀ b r, ‖F r b‖ ≤ 1) :
    (∑ r, ‖∑ b, F r b * x b‖ ^ 2) ≤ 8 * ∑ b, ‖x b‖ ^ 2 := by
  apply SupportBound.synthesis F (fun b => grid 12 (if b then 4 else 6))
    (fun _ => 1) (fun _ => zero_le_one) hs (fun b r _ => hf b r)
    (fun _ => 1) 8 (fun _ => zero_lt_one) _ x
  intro b
  have h44 : Nat.gcd (Nat.gcd 4 4) 12 = 4 := by decide
  have h46 : Nat.gcd (Nat.gcd 4 6) 12 = 2 := by decide
  have h64 : Nat.gcd (Nat.gcd 6 4) 12 = 2 := by decide
  have h66 : Nat.gcd (Nat.gcd 6 6) 12 = 6 := by decide
  cases b <;> norm_num [Fintype.sum_bool, card_inter_gcd, h44, h46, h64, h66]

end GoldbachCircleToolkit.CyclicSupportEnergy
