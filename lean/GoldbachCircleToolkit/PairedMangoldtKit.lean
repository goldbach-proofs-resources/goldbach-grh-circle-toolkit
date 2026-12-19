/-
Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

half_mangoldt sums over unordered factor pairs d < k with d * k = n.
The proof pairs the two standard logarithmic Moebius identities from Mathlib.
Original formalization by AstrumNya. Only the standard axioms are used.
-/
import Mathlib

namespace GoldbachCircleToolkit.PairedMangoldtKit

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable def twist (x : ℕ × ℕ) : ℝ :=
  (μ x.1 : ℝ) * (Real.log x.2 - Real.log x.1)

noncomputable def half (x : ℕ × ℕ) : ℝ :=
  if x.1 < x.2 then
    ((μ x.1 : ℝ) - (μ x.2 : ℝ)) * (Real.log x.2 - Real.log x.1)
  else 0

theorem sum_swap (n : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ x ∈ n.divisorsAntidiagonal, f x.swap =
      ∑ x ∈ n.divisorsAntidiagonal, f x := by
  refine sum_bij (fun x _ => x.swap) ?_ ?_ ?_ ?_
  · exact fun x hx => Nat.swap_mem_divisorsAntidiagonal.mpr hx
  · exact fun x _ y _ h => Prod.swap_injective h
  · exact fun x hx => ⟨x.swap, Nat.swap_mem_divisorsAntidiagonal.mpr hx, Prod.swap_swap x⟩
  · exact fun _ _ => rfl

theorem twist_sum (n : ℕ) : ∑ x ∈ n.divisorsAntidiagonal, twist x = 2 * vonMangoldt n := by
  have h1 : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log x.2 = vonMangoldt n := by
    simpa only [ArithmeticFunction.mul_apply, log_apply, intCoe_apply] using
      DFunLike.congr_fun moebius_mul_log_eq_vonMangoldt n
  have h2 : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * Real.log x.1 = -vonMangoldt n := by
    rw [Nat.sum_divisorsAntidiagonal (fun i _ => (μ i : ℝ) * Real.log i)]
    exact sum_moebius_mul_log_eq
  simp only [twist, mul_sub, sum_sub_distrib, h1, h2]
  ring

theorem pair_eq (x : ℕ × ℕ) : half x + half x.swap = twist x + twist x.swap := by
  rcases x with ⟨d, k⟩
  rcases lt_trichotomy d k with h|h|h
  · simp [half, twist, h, not_lt.mpr h.le]; ring
  · subst k; simp [half, twist]
  · simp [half, twist, h, not_lt.mpr h.le]; ring

/-- Exact on all positive integers, including nonsquarefree integers. -/
theorem half_mangoldt (n : ℕ) :
    2 * vonMangoldt n =
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x => x.1 < x.2),
      ((μ x.1 : ℝ) - (μ x.2 : ℝ)) * (Real.log x.2 - Real.log x.1) := by
  have h := sum_congr (s₁ := n.divisorsAntidiagonal) rfl fun x _ => pair_eq x
  rw [sum_add_distrib, sum_add_distrib, sum_swap n half, sum_swap n twist, twist_sum] at h
  rw [Finset.sum_filter]
  change 2 * vonMangoldt n = ∑ x ∈ n.divisorsAntidiagonal, half x
  linarith

end GoldbachCircleToolkit.PairedMangoldtKit
