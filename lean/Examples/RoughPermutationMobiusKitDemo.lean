/- Copyright (c) 2026 Asaiuta. Released under Apache-2.0. -/
import GoldbachCircleToolkit.RoughPermutationMobiusKit

/-!
# Examples for RoughPermutationMobiusKit

Concrete instantiations of the exact signed rough-permutation identity and strict negativity
at `(n, d) = (6, 1)` (`a_5(1) = -e_3(1)/5 < 0`) and `(n, d) = (10, 2)`.
-/

open GoldbachCircleToolkit.RoughPermutationMobius

namespace GoldbachCircleToolkit.RoughPermutationMobiusDemo

/-- Exact closed form at `m = 5, d = 1`: `a_5(1) = -e_3(1) / 5`. -/
theorem roughMobiusAtFiveDemo :
    roughMobiusDensity 1 5 = -(discreteDickman 1 3) / (5 : ℝ) :=
  roughMobiusDensity_eq_neg_discreteDickman_div 1 5 (by omega) (by omega)

/-- Strict negative per-fibre drift at `n = 6, d = 1` and `n = 10, d = 2`. -/
theorem perFibreDriftNegDemo :
    roughMobiusDensity 1 (6 - 1) < 0 ∧ roughMobiusDensity 2 (10 - 2) < 0 :=
  ⟨perFibreDrift_strictly_neg 6 1 (by omega) (by omega),
   perFibreDrift_strictly_neg 10 2 (by omega) (by omega)⟩

/-- Exact formal power series factorization at `d = 2`: `A_2(X) = (1 - X) * E_2(X)`. -/
theorem roughMobiusSeriesFactorDemo :
    roughMobiusSeries 2 = (1 - PowerSeries.X) * discreteDickmanSeries 2 :=
  roughMobiusSeries_eq_one_sub_X_mul 2 (by omega)

end GoldbachCircleToolkit.RoughPermutationMobiusDemo
