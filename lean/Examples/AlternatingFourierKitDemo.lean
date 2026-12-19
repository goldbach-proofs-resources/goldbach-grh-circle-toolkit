import GoldbachCircleToolkit.AlternatingFourierKit
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The determinant sign on the binary plane has trivial radical. -/

namespace GoldbachCircleToolkit.AlternatingFourierKit.Examples

abbrev Plane := ZMod 2 × ZMod 2

noncomputable def sign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  rcases cases₂ a with rfl | rfl <;> rcases cases₂ b with rfl | rfl <;> simp [sign, two]

noncomputable def phase (x y : Plane) := sign (x.1 * y.2 - x.2 * y.1)

theorem phase_alt : Alternating phase := by
  constructor
  · intro x y z
    simp only [phase, Prod.fst_add, Prod.snd_add, ← sign_add]
    congr 1
    ring
  · intro x y z
    simp only [phase, Prod.fst_add, Prod.snd_add, ← sign_add]
    congr 1
    ring
  · intro x
    simp [phase, mul_comm, sign]

theorem sign_eq_one {a : ZMod 2} (h : sign a = 1) : a = 0 := by
  by_contra hn
  norm_num [sign, hn] at h

theorem planeSquareDemo : H phase ^ 2 = (4 : ℂ) • (1 : Matrix Plane Plane ℂ) := by
  have hn : ∀ x, Radical phase x → x = 0 := by
    intro x h
    apply Prod.ext
    · simpa using sign_eq_one (h (0, 1))
    · simpa using sign_eq_one (h (1, 0))
  simpa [Plane, Fintype.card_prod, ZMod.card] using phase_alt.square hn

end GoldbachCircleToolkit.AlternatingFourierKit.Examples
