/-
Copyright (c) 2026 YZ-YZ-1995. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GoldbachCircleToolkit.PrimitivePowerRelationKit

open GoldbachCircleToolkit.PrimitivePowerRelation

namespace GoldbachCircleToolkitExamples

/-- Every element has the same number of representations as a square times a cube. -/
theorem primitivePowerRelationSquareCubeDemo {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (b : G) :
    (Finset.univ.filter (fun p : G × G => p.1 ^ (2 : ℤ) * p.2 ^ (3 : ℤ) = b)).card =
      Fintype.card G := by
  change (Finset.univ.filter (fun p : G × G => relation 2 3 p = b)).card = Fintype.card G
  simpa only [Finset.mem_singleton, Finset.card_singleton, Nat.mul_one] using
    (card_preimage 2 3 (-1) 1 (by decide) ({b} : Finset G))

end GoldbachCircleToolkitExamples
