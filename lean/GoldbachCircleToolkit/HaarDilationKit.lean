/-
Compute volume ratios and integral change of variables for additive automorphisms and nonzero field dilations.
Main results include HaarDilation.modulus, HaarDilation.modulus_eq, HaarDilation.volume_ratio, HaarDilation.integral_equiv, HaarDilation.integral_mul_left.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# The modulus of a field element

The modulus is the factor by which multiplication scales the volumes of sets.
In a change of variables inside an integral its reciprocal occurs. The bundled
map allows products, inverses and powers to be simplified by the usual map laws.
-/

noncomputable section
namespace GoldbachCircleToolkit.HaarDilation
open MeasureTheory
open scoped NNReal ENNReal

/-- Change variables by any continuous additive automorphism. -/
theorem integral_equiv {G E : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure G)
    [μ.IsAddHaarMeasure] [μ.Regular] (e : G ≃ₜ+ G) (F : G → E) :
    (∫ x, F (e x) ∂μ) = (addEquivAddHaarChar e)⁻¹ • ∫ x, F x ∂μ := by
  let u := e.symm.toHomeomorph.toMeasurableEquiv
  have hm : μ.map u.symm = addEquivAddHaarChar e.symm • μ := by
    rw [MeasurableEquiv.map_symm, addEquivAddHaarChar_smul_eq_comap]
    rfl
  change (∫ x, F (u.symm x) ∂μ) = _
  rw [← integral_map_equiv u.symm, hm, integral_smul_nnreal_measure, addEquivAddHaarChar_symm]

variable (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Additive Haar modulus of a scalar, extended by zero. -/
def modulus : K →*₀ ℝ≥0 := by
  classical
  let m (x : K) := if h : x ≠ 0 then
    addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (Units.mk0 x h)) else 0
  refine { toFun := m, map_one' := ?_, map_mul' := ?_, map_zero' := ?_ }
  · simp [m]
  · simp only [m, dite_eq_left one_ne_zero]
    rw [← addEquivAddHaarChar_refl (G := K)]
    congr 1
    apply ContinuousAddEquiv.ext
    exact fun z => one_mul z
  · intro x y
    by_cases hx : x = 0
    · simp [hx,m]
    by_cases hy : y = 0
    · simp [hy,m]
    simp only [m, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy)]
    rw [← addEquivAddHaarChar_trans]
    congr 1
    apply ContinuousAddEquiv.ext
    intro z
    change (x*y)*z = y*(x*z)
    rw [mul_comm x y,mul_assoc]

variable {K}

/-- Identify the modulus at a nonzero point with the additive Haar character. -/
theorem modulus_eq {x : K} (hx : x ≠ 0) :
    modulus K x = addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (Units.mk0 x hx)) := by
  simp [modulus, hx]

variable (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]

/-- The ratio can be computed on any set of positive finite Haar measure. -/
theorem volume_ratio {U : Set K} (hu : μ U ≠ 0) (hf : μ U ≠ ⊤) {b : K} (hb : b ≠ 0) :
    μ.real ((fun x => b*x) '' U) / μ.real U = modulus K b := by
  let e := ContinuousAddEquiv.mulLeft (Units.mk0 b hb)
  have h := addEquivAddHaarChar_smul_preimage μ (X := e '' U) e
  rw [Set.preimage_image_eq _ e.injective, Measure.nnreal_smul_coe_apply] at h
  rw [modulus_eq hb]
  change (μ (e '' U)).toReal / (μ U).toReal = _
  rw [← h, ENNReal.toReal_mul, ENNReal.coe_toReal,
    mul_div_cancel_right₀ _ (ENNReal.toReal_pos hu hf).ne']

/-- Scalar substitution for functions with values in a real normed space. -/
theorem integral_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : K} (hb : b ≠ 0) (F : K → E) :
    (∫ x, F (b*x) ∂μ) = (modulus K b)⁻¹ • ∫ x, F x ∂μ := by
  rw [modulus_eq hb]
  exact integral_equiv μ (ContinuousAddEquiv.mulLeft (Units.mk0 b hb)) F

end GoldbachCircleToolkit.HaarDilation
end
