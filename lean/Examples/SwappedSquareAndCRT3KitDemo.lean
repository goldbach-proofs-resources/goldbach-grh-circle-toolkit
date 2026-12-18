/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SwappedSquareAndCRT3Kit

/-!
# Examples for SwappedSquareAndCRT3Kit

Concrete instantiations of `three_term_reciprocity_rat` at `(a, m₁, m₂) = (2, 3, 5)`
and `am_gm_factorized_bound` on `Fin 2`.
-/

open GoldbachCircleToolkit.SwappedSquareAndCRT3

namespace GoldbachCircleToolkit.SwappedSquareAndCRT3Demo

/-- 3-term CRT reciprocity on the pairwise coprime triple `(a, m₁, m₂) = (2, 3, 5)` with
unit modular inverses `u₁ = u₂ = u₃ = 1`: `1/3 + 1/5 + 1/2 - 1/30 ∈ ℤ`. -/
theorem crt3ConcreteDemo :
    ∃ k : ℤ,
      (1 : ℚ) / 3 + (1 : ℚ) / 5 + (1 : ℚ) / 2 - 1 / ((2 : ℚ) * 3 * 5) = (k : ℚ) := by
  exact three_term_reciprocity_rat 2 3 5 1 1 1
    (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- Weighted AM-GM separation on `Fin 2` with unit weights. -/
theorem amGmFin2Demo (Φ₁ Φ₂ : Fin 2 → ℂ) :
    ‖∑ i : Fin 2, ((1 : ℝ) : ℂ) * (Φ₁ i * Φ₂ i)‖ ≤
      (1 / 2 : ℝ) * (∑ i : Fin 2, (1 : ℝ) * ‖Φ₁ i‖ ^ 2 + ∑ i : Fin 2, (1 : ℝ) * ‖Φ₂ i‖ ^ 2) :=
  am_gm_factorized_bound (fun _ : Fin 2 => (1 : ℝ)) (fun _ => zero_le_one) Φ₁ Φ₂

end GoldbachCircleToolkit.SwappedSquareAndCRT3Demo
