/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.TwoRootSelbergLocalKit

/-!
# Examples for TwoRootSelbergLocalKit

Concrete instantiations of the two-linear-form local root count at `ℓ = 5`, the odd-prime
local ratio at `p = 5`, and the Rankin–Markov truncated Euler-product lower bound.
-/

open GoldbachCircleToolkit.TwoRootSelbergLocal

namespace GoldbachCircleToolkit.TwoRootSelbergLocalDemo

/-- Exact root count modulo `5` for `(1 + 2k)(3 - k) ≡ 0 (mod 5)` (`2 * 3 + 1 * 1 = 7`,
so `5 ∤ 1` and `5 ∤ 7`, giving exactly `2` roots). -/
theorem twoLinearFormRootCountModFiveDemo :
    (Finset.univ.filter fun k : ZMod 5 =>
      ((1 : ZMod 5) + (2 : ZMod 5) * k) * ((3 : ZMod 5) - (1 : ZMod 5) * k) = 0).card = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := two_linear_form_root_count 5 7 2 1 1 3 (by norm_num) (by decide)
  simpa using h

/-- Odd-prime two-root vs one-root local Selberg ratio at `p = 5`: `(1 + 1/4)/(1 + 2/3) = 3/4`. -/
theorem oddPrimeLocalRatioFiveDemo :
    (1 + (1 : ℝ) / ((5 : ℝ) - 1)) / (1 + (2 : ℝ) / ((5 : ℝ) - 2)) =
      ((5 : ℝ) - 2) / ((5 : ℝ) - 1) :=
  odd_prime_two_root_local_ratio 5 (by omega)

/-- Rankin–Markov truncated Euler-product lower bound instantiated on `{2, 3}` with `D = 5`. -/
theorem eulerTruncationDemo (h : ℕ → ℝ) (hh : ∀ p ∈ ({2, 3} : Finset ℕ), 0 ≤ h p) :
    (∏ p ∈ ({2, 3} : Finset ℕ), (1 + h p)) -
        (5 : ℝ) ^ (-(1 / 2 : ℝ)) * (∏ p ∈ ({2, 3} : Finset ℕ), (1 + h p * (p : ℝ) ^ (1 / 2 : ℝ))) ≤
      ∑ S ∈ ({2, 3} : Finset ℕ).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ 5),
        ∏ p ∈ S, h p := by
  refine euler_truncation_lower_bound {2, 3} ?_ h hh 5 (1 / 2) (by norm_num) (by norm_num)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  omega

end GoldbachCircleToolkit.TwoRootSelbergLocalDemo
