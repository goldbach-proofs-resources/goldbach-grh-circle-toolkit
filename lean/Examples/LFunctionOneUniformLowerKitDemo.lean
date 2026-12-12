import GoldbachCircleToolkit.LFunctionOneUniformLowerKit

/-!
# Consumers of `LFunctionOneUniformLowerKit`

Four independent uses of the uniform lower bound for `‖χ.LFunction 1‖`:

* `bound_at_one`: the degenerate case `N = 1`.
* `bounds_at_two_and_three`: one constant covering the moduli `2` and `3`.
* `bound_mod_seven`: the fixed-modulus interface at `q = 7`.
* `bound_of_le`: the `obtain` pattern, specialised to one character.

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.
-/

noncomputable section

namespace GoldbachCircleToolkitExamples.LFunctionOneUniformLowerKitDemo

open GoldbachCircleToolkit.LFunctionOneUniformLower

/-- The degenerate case `N = 1`: the uniform bound still produces a positive constant, and the
range `q ≤ 1` with `[NeZero q]` is empty, so the statement is vacuously true. -/
theorem bound_at_one :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ 1 → χ ≠ 1 → c ≤ ‖χ.LFunction 1‖ :=
  exists_uniform_lower_bound 1

/-- At `N = 3` a single constant works simultaneously for the moduli `2` and `3`. -/
theorem bounds_at_two_and_three :
    ∃ c : ℝ, 0 < c ∧ (∀ χ : DirichletCharacter ℂ 2, χ ≠ 1 → c ≤ ‖χ.LFunction 1‖) ∧
      (∀ χ : DirichletCharacter ℂ 3, χ ≠ 1 → c ≤ ‖χ.LFunction 1‖) := by
  obtain ⟨c, hcpos, hc⟩ := exists_uniform_lower_bound 3
  exact ⟨c, hcpos, fun χ hχ => hc 2 χ (by norm_num) hχ, fun χ hχ => hc 3 χ (by norm_num) hχ⟩

/-- The fixed-modulus interface at `q = 7`. -/
theorem bound_mod_seven :
    ∃ c : ℝ, 0 < c ∧ ∀ χ : DirichletCharacter ℂ 7, χ ≠ 1 → c ≤ ‖χ.LFunction 1‖ :=
  exists_pos_le_norm_LFunction_one 7

/-- The `obtain` pattern: extract the uniform constant for `N`, then specialise it to a single
non-principal character of a modulus `q ≤ N`. -/
theorem bound_of_le {N q : ℕ} [NeZero q] (hq : q ≤ N) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : ∃ c : ℝ, 0 < c ∧ c ≤ ‖χ.LFunction 1‖ := by
  obtain ⟨c, hcpos, hc⟩ := exists_uniform_lower_bound N
  exact ⟨c, hcpos, hc q χ hq hχ⟩

end GoldbachCircleToolkitExamples.LFunctionOneUniformLowerKitDemo
