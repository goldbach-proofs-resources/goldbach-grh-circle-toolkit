/- Copyright (c) 2026 hongwei-2026. Released under Apache-2.0. -/
import GoldbachCircleToolkit.LinearPrefixAbelTwistKit

open Finset
open GoldbachCircleToolkit.LinearPrefixAbelTwist

namespace Examples.LinearPrefixAbelTwist

/-- An extra B powers of logarithmic prefix saving absorb both a Mellin
height at most L^B and additive variation at most L^B over the whole sum. -/
theorem mixed_phase_log_saving (a : ℕ → ℂ) (X A B : ℕ) (C L t θ : ℝ)
    (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hp : ∀ y : ℕ, y ≤ X → ‖∑ m ∈ Ioc 0 y, a m‖ ≤ C*(y : ℝ)/L^(A+B))
    (ht : |t| ≤ L^B) (hθ : |θ| * (X : ℝ) ≤ L^B) :
    ‖∑ m ∈ Ioc 0 X, a m*twist t θ m‖ ≤ (3*C)*(X : ℝ)/L^A := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have h1 : 1 ≤ L^B := one_le_pow₀ hL
  apply (linear_prefix_twist a X C (L^(A+B)) t θ hC (pow_pos hLp _) hp).trans
  calc
    _ ≤ C*(X : ℝ)*(3*L^B)/L^(A+B) := by
      gcongr
      linarith
    _ = _ := by rw [pow_add]; field_simp [hLp.ne']

/-- The estimated phase is literally the usual complex-power Mellin
factor times the additive exponential at every summation index. -/
theorem mixed_phase_literal (a : ℕ → ℂ) (X : ℕ) (t θ : ℝ) :
    (∑ m ∈ Ioc 0 X, a m*twist t θ m) =
      ∑ m ∈ Ioc 0 X, a m*(m : ℂ)^(Complex.I*(t : ℂ))*
        Complex.exp (Complex.I*((θ*(m : ℝ) : ℝ) : ℂ)) := by
  apply sum_congr rfl
  intro m hm
  rw [twist_eq_cpow t θ m (mem_Ioc.mp hm).1]
  ring

end Examples.LinearPrefixAbelTwist
