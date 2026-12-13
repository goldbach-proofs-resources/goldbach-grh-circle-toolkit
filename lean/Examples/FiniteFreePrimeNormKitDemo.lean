/-
Copyright (c) 2026 zhuasen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import GoldbachCircleToolkit.FiniteFreePrimeNormKit

namespace GoldbachCircleToolkitExamples

open GoldbachCircleToolkit.FiniteFreePrimeNorm

/-- Multiplication by the pair (−5, 1) has determinant −5 in the split ring ℤ × ℤ. -/
theorem splitPairPrimeDemo : Prime (![-5, 1] : Fin 2 → ℤ) := by
  apply prime_of_prime_norm
  have h := Algebra.norm_eq_matrix_det (Pi.basisFun ℤ (Fin 2)) (![-5, 1] : Fin 2 → ℤ)
  refine (congrArg (fun n : ℤ => n.natAbs.Prime) h).mpr ?_
  rw [Algebra.leftMulMatrix_apply, Matrix.det_fin_two]
  norm_num [LinearMap.toMatrix_apply, Pi.single_apply]

end GoldbachCircleToolkitExamples
