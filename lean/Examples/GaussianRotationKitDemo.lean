/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 dhw1225.

Original Lean development by dhw1225 with OpenAI GPT-6 in Codex.
-/
import GoldbachCircleToolkit.GaussianRotationKit

namespace GoldbachCircleToolkit.GaussianRotationDemo

open GaussianRotation

/-- If roots exist to every precision, powers in the identity class
occur with arbitrarily large exponents. The roots need not be compatible. -/
theorem unboundedPowersDemo {S D k : GaussianInt}
    (hS : S ≠ 0) (hu : ¬ IsUnit S) (hD : ¬ IsSquare D)
    (hk : k ≠ 0) (hc : IsCoprime S k)
    (hr : ∀ n : ℕ, ∃ t : GaussianInt, IsCoprime k (2*t) ∧ k^n ∣ t^2-D) (m : ℕ) :
    ∃ h : ℕ, m < h ∧ ∃ u v : GaussianInt,
      S ∣ u-1 ∧ S ∣ v ∧ u^2-D*v^2=k^h := by
  obtain ⟨N,hN⟩ := principal_power hS hu hD
  obtain ⟨t,ht,he⟩ := hr ((m+1)*N)
  rw [pow_mul] at he
  obtain ⟨h,hh,_,u,v,h₁,h₂,h₃,_⟩ :=
    hN _ t (pow_ne_zero (m+1) hk) hc.pow_right ht.pow_left he
  refine ⟨(m+1)*h,?_,u,v,h₁,h₂,by rw [pow_mul]; exact h₃⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hh)

end GoldbachCircleToolkit.GaussianRotationDemo
