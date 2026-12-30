/- Worked example for HaarMatrixKit by ZanyDReam with OpenAI Codex. Apache-2.0. -/
import GoldbachCircleToolkit.HaarMatrixKit
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! # An area-preserving triangular substitution -/

namespace GoldbachCircleToolkit.HaarMatrixExamples
open HaarMatrix
open MeasureTheory Matrix

/-- A shear combined with reciprocal dilations preserves the integral for
every additive Haar measure on the plane over the field. -/
theorem triangularSubstitutionDemo {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure (Fin 2 → K)) [μ.IsAddHaarMeasure]
    {b : K} (hb : b ≠ 0) (c : K) (F : (Fin 2 → K) → ℝ) :
    (∫ x, F ((!![b, c; 0, b⁻¹] : Matrix (Fin 2) (Fin 2) K).mulVec x) ∂μ) = ∫ x, F x ∂μ := by
  let d : Matrix (Fin 2) (Fin 2) K := !![b, c; 0, b⁻¹]
  have hd : d.det = 1 := by simp [d, det_fin_two, hb]
  rw [integral_mulVec μ d (hd.symm ▸ one_ne_zero) F, hd, map_one, inv_one, one_smul]

end GoldbachCircleToolkit.HaarMatrixExamples
