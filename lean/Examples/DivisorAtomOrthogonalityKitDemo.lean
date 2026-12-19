/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.DivisorAtomOrthogonalityKit

/-!
# Examples for DivisorAtomOrthogonalityKit

Concrete instantiations of `atom_hit`, `mixed_cost_optimal`, and `alt_ignoresOne`.
-/

open GoldbachCircleToolkit.DivisorAtomOrthogonality

namespace GoldbachCircleToolkit.DivisorAtomOrthogonalityDemo

/-- Concrete 5-point divisor atom on primes `5 < 7 < 11` with cutoff `Q = 30 < 5 * 7`
and replacement primes `31, 37, 41, 43 > 30`: every divisibility indicator `hit d`
with `0 < d ≤ 30` is annihilated. -/
theorem atomHitConcreteDemo {d : ℕ} (hpos : 0 < d) (hd : d ≤ 30) :
    atom 5 7 11 31 37 41 43 (hit d) = 0 := by
  exact atom_hit (Q := 30)
    (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    hpos hd

/-- Minimax lower bound `error ≥ 1 / 2` applied to any order-blind detector response `x`. -/
theorem mixedCostOptimalDemo (x error : ℝ)
    (h1 : 1 ≤ x + error) (h2 : 0 ≤ -x + error) : (1 : ℝ) / 2 ≤ error :=
  mixed_cost_optimal x error h1 h2

/-- A 3-bit function depending only on its first two Boolean arguments is annihilated by `alt`. -/
theorem altIgnoresThirdDemo (g : Bool → Bool → ℝ) :
    alt (fun i j _ => g i j) = 0 := by
  exact alt_ignoresOne (Or.inr (Or.inr fun _ _ => rfl))

end GoldbachCircleToolkit.DivisorAtomOrthogonalityDemo
