import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Fourier matrices with a possibly degenerate alternating bicharacter

Alternating.square_apply detects cosets of the radical, and Alternating.cube
gives a matrix identity without any nondegeneracy requirement. For a trivial
radical use Alternating.square. The entries are complex-valued.

Independent Mathlib implementation by ZanyDReam with OpenAI Codex assistance.
Released under Apache-2.0.
-/

namespace GoldbachCircleToolkit.AlternatingFourierKit

variable {G : Type*} [AddCommGroup G]

structure Alternating (b : G → G → ℂ) : Prop where
  left : ∀ x y z, b (x + y) z = b x z * b y z
  right : ∀ x y z, b x (y + z) = b x y * b x z
  diag : ∀ x, b x x = 1

def Radical (b : G → G → ℂ) (x : G) : Prop := ∀ y, b x y = 1

def H (b : G → G → ℂ) : Matrix G G ℂ := Matrix.of b

variable {b : G → G → ℂ}

theorem Alternating.flip (h : Alternating b) (x y : G) : b x y * b y x = 1 := by
  have e := h.diag (x + y)
  rwa [h.left, h.right, h.right, h.diag, h.diag, one_mul, mul_one] at e

theorem Alternating.diff (h : Alternating b) (x y z : G) :
    b x y * b y z = b (x - z) y := by
  calc
    _ = b (x - z + z) y * b y z := by rw [sub_add_cancel]
    _ = _ := by rw [h.left, mul_assoc, h.flip, mul_one]

variable [Fintype G]

theorem sum_zero_of_nontrivial {f : G → ℂ} (hf : ∀ x y, f (x + y) = f x * f y)
    (hn : ¬ ∀ x, f x = 1) : ∑ y, f y = 0 := by
  by_contra hs
  apply hn
  intro x
  apply mul_right_cancel₀ hs
  rw [one_mul, Finset.mul_sum]
  simp_rw [← hf]
  exact Equiv.sum_comp (Equiv.addLeft x) f

variable [DecidableEq G]

open scoped Classical in
theorem Alternating.square_apply (h : Alternating b) (x z : G) :
    (H b ^ 2) x z = if Radical b (x - z) then (Fintype.card G : ℂ) else 0 := by
  rw [pow_two, Matrix.mul_apply]
  change ∑ y, b x y * b y z = _
  simp_rw [h.diff]
  split
  · next hr => simp [show ∀ y, b (x - z) y = 1 from hr]
  · next hn => exact sum_zero_of_nontrivial (h.right _) hn

open scoped Classical in
noncomputable def radCard (b : G → G → ℂ) : ℕ :=
  (Finset.univ.filter (Radical b)).card

theorem Alternating.cube (h : Alternating b) :
    H b ^ 3 = ((Fintype.card G : ℂ) * radCard b) • H b := by
  classical
  ext x z
  rw [pow_succ, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∑ r : G, if Radical b r then (Fintype.card G : ℂ) * b x z else 0 := by
      apply Finset.sum_equiv (Equiv.subLeft x) (by simp)
      intro y _
      rw [h.square_apply, Equiv.subLeft_apply]
      by_cases hr : Radical b (x - y)
      · have e : b x z = b y z := by
          calc
            _ = b (x - y + y) z := by rw [sub_add_cancel]
            _ = _ := by rw [h.left, hr z, one_mul]
        simp [hr, H, e]
      · simp [hr]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem Alternating.square (h : Alternating b)
    (hn : ∀ x, Radical b x → x = 0) : H b ^ 2 = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
  ext x z
  have h0 : Radical b 0 := by
    intro y
    simpa only [sub_self] using (h.diff 0 y 0).symm.trans (h.flip 0 y)
  have iff' : Radical b (x - z) ↔ x = z :=
    ⟨fun hr => sub_eq_zero.mp (hn _ hr), fun e => by rwa [e, sub_self]⟩
  rw [h.square_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases e : x = z <;> simp [iff', e, h0]

end GoldbachCircleToolkit.AlternatingFourierKit
