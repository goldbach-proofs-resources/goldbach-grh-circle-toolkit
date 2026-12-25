import Mathlib.Tactic.Ring
import GoldbachCircleToolkit.QuadraticSignSumKit

/-!
The constant term changes the sign, but not the square. A linear term in
the third coordinate switches between two distinct magnitudes.
-/

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.QuadraticSignSum
open scoped Classical

/-- On three bits the polar form of x₁x₂ + t x₃ + c has a two-element
radical. The two values of t exhibit both branches of the square formula. -/
theorem quadraticSignSumDemo (t c : ZMod 2) :
    bias (fun x : ZMod 2 × ZMod 2 × ZMod 2 => x.1 * x.2.1 + t * x.2.2 + c) ^ 2 =
      if t = 0 then (16 : ℤ) else 0 := by
  let q := fun x : ZMod 2 × ZMod 2 × ZMod 2 => x.1 * x.2.1 + t * x.2.2 + c
  have hp (h x) : polar q h x = x.1 * h.2.1 + h.1 * x.2.1 := by
    simp only [polar, q, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring
  have ha (h x y) : polar q h (x + y) = polar q h x + polar q h y := by
    simp only [hp, Prod.fst_add, Prod.snd_add]
    ring
  have hr : radical q = {(0, 0, 0), (0, 0, 1)} := by
    ext h
    rw [radical, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro he
      have h₁ := he (0, 1, 0)
      have h₂ := he (1, 0, 0)
      rw [hp] at h₁ h₂
      simp only [zero_mul, mul_one, one_mul, mul_zero, zero_add, add_zero] at h₁ h₂
      rcases h with ⟨a, b, d⟩
      change a = 0 at h₁
      change b = 0 at h₂
      subst a b
      have hd : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases hd d with rfl | rfl <;> simp
    · intro hm x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp [hp]
  rw [bias_sq q ha, hr]
  have hc : ({(0, 0, 0), (0, 0, 1)} : Finset (ZMod 2 × ZMod 2 × ZMod 2)).card = 2 := by
    decide
  rw [hc]
  simp [q, Fintype.card_prod, ZMod.card]

end GoldbachCircleToolkitExamples
