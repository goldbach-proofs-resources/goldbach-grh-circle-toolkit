import GoldbachCircleToolkit.ResidueEnergyTransferKit

/-! A different mask on each row of a grid with more rows than columns. -/

open Finset GoldbachCircleToolkit.ResidueEnergyTransferKit

namespace GoldbachCircleToolkit.ResidueEnergyTransferKit.Examples

theorem masked_rows (q : ℕ) (hq : 2 ≤ q) (keep : ℕ → Finset ℕ) (b : ℕ → ℕ → ℂ)
    (hb : ∀ a ≤ q, ∀ h ∈ Ico 1 q, h ∈ keep a → ‖b a h‖ ^ 2 ≤ (Nat.gcd h q : ℝ)) :
    (∑ a ∈ range (q + 1),
      ‖∑ h ∈ (Ico 1 q).filter (· ∈ keep a), weight q (q + 1) a h • b a h‖ ^ 2) ≤
      4 * q.divisors.card * (1 + Real.log q) * Real.log (1 + (q : ℝ)) / (q + 1 : ℕ) := by
  let z (a h : ℕ) := if h ∈ keep a then weight q (q + 1) a h • b a h else 0
  let c (a h : ℕ) := if h ∈ keep a then ‖b a h‖ else 0
  have hc : (q + 1).Coprime q := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left q)
  simp_rw [sum_filter]
  have bound := energy_le q (q + 1) hq (Nat.succ_pos _) hc z c (C := 1) zero_le_one
  rw [show (4 : ℝ) = 4 * 1 by ring]
  apply bound
  · intro a _ h _
    by_cases hkeep : h ∈ keep a
    · simp [z, c, hkeep, Real.norm_of_nonneg (weight_nonneg q (q + 1) a h)]
    · simp [z, c, hkeep]
  · intro a ha h hh
    by_cases hkeep : h ∈ keep a
    · simpa [c, hkeep] using hb a (Nat.le_of_lt_succ ha) h hh hkeep
    · simp [c, hkeep]

end GoldbachCircleToolkit.ResidueEnergyTransferKit.Examples
