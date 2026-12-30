/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.DivisorProfileKit

namespace GoldbachCircleToolkit.DivisorProfile.Examples
open Finset
open scoped ComplexConjugate

/-- The untwisted lcm kernel is the totient instance. -/
theorem totient_entryDemo {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) / Nat.lcm a b =
       (1 / (a : ℝ)) * (1 / (b : ℝ)) * ∑ d ∈ (Nat.gcd a b).divisors, (Nat.totient d : ℝ) := by
  refine DivisorKernel.kernel_eq (fun _ => 1) (fun d => (Nat.totient d : ℝ))
    (fun _ _ => zero_lt_one) (fun _ _ _ _ => rfl) ?_ ha hb
  intro n _
  rw [← Nat.cast_sum, Nat.sum_totient, div_one]

/-- One choice meets a target after paying for all tests in a finite net. -/
theorem net_witnessDemo {Ω I X : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]
    [DecidableEq I] [Fintype X] (σ : Ω → I → ℝ)
    (orth : ∀ i j, ∑ ω, σ ω i * σ ω j = if i = j then (Fintype.card Ω : ℝ) else 0)
    (cap : ∀ ω i, |σ ω i| ≤ 1) (m : X → I → ℝ) (r : X → I) (cost : Ω → ℝ)
    (target : ℝ)
    (h : target + (∑ u, cost u) / (Fintype.card Ω : ℝ) ≤ ∑ x, m x (r x)) :
    ∃ ω, target + cost ω ≤ ∑ x, |∑ i, σ ω i * m x i| := by
  obtain ⟨ω, hω⟩ := SignWitness.exists_net σ orth cap m r cost
  exact ⟨ω, le_sub_iff_add_le.mp ((le_sub_iff_add_le.mpr h).trans hω)⟩

end GoldbachCircleToolkit.DivisorProfile.Examples
