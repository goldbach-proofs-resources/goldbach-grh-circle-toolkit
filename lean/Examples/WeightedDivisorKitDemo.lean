/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.WeightedDivisorKit

namespace GoldbachCircleToolkit.WeightedDivisor
open Finset
open scoped ArithmeticFunction.Moebius

/-- If the frequency is a multiple of the entire block, the transformed sum is
controlled by variation of the amplitudes, even when they share a large offset. -/
theorem multipleDemo {b d k : ℕ} (hb : 1 < b) (hd : d.Coprime b) (hk : b ∣ k)
    (F : ℕ → ℂ) (C : ℂ) :
    ‖∑ r ∈ b.divisors, (∑ a ∈ b.divisors with r ∣ a,
      (μ (d * a) : ℂ) * F a / (a : ℂ)) *
      ∑ t ∈ r.divisors with t ∣ k, (μ (r / t) : ℂ) * (t : ℂ)‖ ≤
      ∑ a ∈ b.divisors, ‖F a - C‖ := by
  have hp : ∀ a ∈ b.divisors, 0 < a := fun _ ha => Nat.pos_of_mem_divisors ha
  have hcov : ∀ a ∈ b.divisors, a.divisors ⊆ b.divisors := by
    intro a ha t ht
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors ht)
      (Nat.dvd_of_mem_divisors ha), (zero_lt_one.trans hb).ne'⟩
  rw [← ramanujan b.divisors b.divisors (fun a => (μ (d * a) : ℂ) * F a) k hp hcov,
    filter_true_of_mem (fun a ha => dvd_trans (Nat.dvd_of_mem_divisors ha) hk)]
  exact Block.norm_le_sum hb hd F C

end GoldbachCircleToolkit.WeightedDivisor
