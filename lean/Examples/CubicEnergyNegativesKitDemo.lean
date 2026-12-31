/- Copyright (c) 2026 tfdbwv565-hash. Released under Apache-2.0. -/
import GoldbachCircleToolkit.CubicEnergyNegativesKit

open Finset Polynomial
open GoldbachCircleToolkit.CubicEnergyNegatives

namespace GoldbachCircleToolkit.CubicEnergyNegativesKitDemo

/-- The cube fails the sub-polynomial two-term slice hypothesis. -/
theorem not_hEnergyCubeDemo :
    ¬ hEnergy ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) :=
  not_hEnergy_X3

/-- Every translate and constant shift `(X - m)^3 + z` fails the hypothesis. -/
theorem not_hEnergyShiftedCubeDemo (m : ℕ) (z : ℤ) :
    ¬ hEnergy (((Polynomial.X : Polynomial ℤ) - Polynomial.C (m : ℤ)) ^ (3 : ℕ)
      + Polynomial.C z) :=
  not_hEnergy_X3_shift m z

/-- The taxicab-line identity behind the linear slice growth. -/
theorem linearFamilyC126Demo (s : ℤ) :
    (6 * s - 5) ^ (3 : ℕ) + (3 * s + 2) ^ (3 : ℕ) =
      (6 * s - 3) ^ (3 : ℕ) + (3 * s - 6) ^ (3 : ℕ) + 126 :=
  linear_family_c126 s

/-- Symmetric shifted cubics have at least `(m-1)(m-2)` cross-distinct slice pairs at level zero. -/
theorem symmetricCubicSliceCardDemo (m : ℕ) (hm : 2 ≤ m) (z : ℤ) :
    (m - 1) * (m - 2) ≤
      (slice2Off (shiftPoly ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) (m : ℤ) z)
        (Icc 1 (2 * m - 1)) (0 : ℤ)).card :=
  card_slice2Off_odd_shift ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) odd_X3 m hm z

end GoldbachCircleToolkit.CubicEnergyNegativesKitDemo
