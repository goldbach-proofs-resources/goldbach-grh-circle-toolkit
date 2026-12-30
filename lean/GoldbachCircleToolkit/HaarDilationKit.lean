/-
Extend the distributive Haar character by zero and change variables in vector-valued integrals.
Main results include HaarDilation.modulus, HaarDilation.modulus_eq, HaarDilation.character_mulLeft, HaarDilation.integral_equiv, HaarDilation.integral_mul_left.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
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
    [LocallyCompactSpace K]

/-- Extend Mathlib's character on the units by zero, retaining the map laws. -/
def modulus : K →*₀ ℝ≥0 := by
  classical
  let m (x : K) := if h : x ≠ 0 then distribHaarChar K (Units.mk0 x h) else 0
  refine { toFun := m, map_zero' := by simp [m], map_one' := ?_, map_mul' := ?_ }
  · change m 1 = 1
    simp only [m, dite_eq_left one_ne_zero]
    rw [show Units.mk0 (1 : K) one_ne_zero = 1 from Units.ext rfl, map_one]
  · intro x y
    by_cases hx : x = 0
    · simp [hx, m]
    by_cases hy : y = 0
    · simp [hy, m]
    simp only [m, dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy)]
    rw [← map_mul]
    congr 1
    exact Units.ext rfl

variable {K}

/-- On nonzero scalars the modulus is the distributive Haar character. -/
theorem modulus_eq {x : K} (hx : x ≠ 0) :
    modulus K x = distribHaarChar K (Units.mk0 x hx) := by
  simp [modulus, hx]

/-- Compare the character of a unit action with that of its additive automorphism. -/
theorem character_mulLeft [MeasurableSpace K] [BorelSpace K] (u : Kˣ) :
    distribHaarChar K u = addEquivAddHaarChar (ContinuousAddEquiv.mulLeft u) := by
  let μ : Measure K := Measure.addHaar
  let e := ContinuousAddEquiv.mulLeft u
  obtain ⟨U,hc,hU⟩ := exists_compact_mem_nhds (0 : K)
  have h₀ := (μ.measure_pos_of_mem_nhds hU).ne'
  have hfin := (hc.measure_lt_top (μ := μ)).ne
  have h := addEquivAddHaarChar_smul_preimage μ (X := e '' U) e
  rw [Set.preimage_image_eq _ e.injective, Measure.nnreal_smul_coe_apply] at h
  apply ENNReal.coe_injective
  rw [distribHaarChar_eq_div h₀ hfin]
  change μ (e '' U) / μ U = _
  rw [← h, ENNReal.mul_div_cancel_right h₀ hfin]

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]

/-- Scalar substitution for functions with values in a real normed space. -/
theorem integral_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : K} (hb : b ≠ 0) (F : K → E) :
    (∫ x, F (b*x) ∂μ) = (modulus K b)⁻¹ • ∫ x, F x ∂μ := by
  rw [modulus_eq hb, character_mulLeft]
  exact integral_equiv μ (ContinuousAddEquiv.mulLeft (Units.mk0 b hb)) F

end GoldbachCircleToolkit.HaarDilation
end
