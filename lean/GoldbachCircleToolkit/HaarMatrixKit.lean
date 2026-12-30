/-
Compute the Haar multiplier of an invertible matrix on a finite coordinate space via its determinant.
Main results include HaarMatrix.mulVecEquiv, HaarMatrix.character_eq, HaarMatrix.integral_mulVec.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import GoldbachCircleToolkit.HaarDilationKit
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix

/-!
# Haar substitution by invertible matrices

Elementary shears preserve volume since each factors as two involutions.
A product neighborhood computes the volume factor for a diagonal matrix.
Transvection induction then gives the determinant formula for any finite
coordinate set, including the empty one.
-/

noncomputable section
namespace GoldbachCircleToolkit.HaarMatrix
open MeasureTheory Matrix HaarDilation
open scoped NNReal ENNReal Topology

variable {K ι : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] [Fintype ι] [DecidableEq ι]

omit [T2Space K] [DecidableEq ι] in
private lemma char_invol (e : (ι → K) ≃ₜ+ (ι → K)) (he : ∀ x, e (e x) = x) :
    addEquivAddHaarChar e = 1 := by
  have h : e.trans e = ContinuousAddEquiv.refl _ := ContinuousAddEquiv.ext he
  have hm : addEquivAddHaarChar e * addEquivAddHaarChar e = 1 := by
    rw [← addEquivAddHaarChar_trans, h, addEquivAddHaarChar_refl]
  apply NNReal.coe_injective
  apply (mul_self_inj_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).mp
  rw [← NNReal.coe_mul, hm, NNReal.coe_one, one_mul]

omit [T2Space K] in
private lemma shear_char (i j : ι) (hij : i ≠ j) (c : K)
    (e : (ι → K) ≃ₜ+ (ι → K)) (he : ∀ x, e x = (transvection i j c).mulVec x) :
    addEquivAddHaarChar e = 1 := by
  let f : (ι → K) → (ι → K) := fun x l => if l = i then -x l else x l
  have hc : Continuous f := by
    apply continuous_pi
    intro l
    by_cases h : l = i
    · simpa [f,h] using (continuous_apply (A := fun _ : ι => K) l).neg
    · simpa [f,h] using (continuous_apply (A := fun _ : ι => K) l)
  have hf (x : (ι → K)) : f (f x) = x := by
    funext l
    by_cases h : l = i <;> simp [f,h]
  let F : (ι → K) ≃ₜ+ (ι → K) :=
    { toFun := f
      invFun := f
      left_inv := hf
      right_inv := hf
      map_add' := by
        intro x y
        funext l
        by_cases h : l = i <;> simp [f,h,add_comm]
      continuous_toFun := hc
      continuous_invFun := hc }
  have he' (x : (ι → K)) (l : ι) : e x l = x l + (if l = i then c * x j else 0) := by
    simp [he, transvection, add_mulVec, single_mulVec, Function.update_apply]
  have hcomp (x : (ι → K)) : (e.trans F) ((e.trans F) x) = x := by
    change f (e (f (e x))) = x
    funext l
    by_cases h : l = i <;> simp [f,h,he',hij.symm]
  have ht := char_invol (e.trans F) hcomp
  rwa [addEquivAddHaarChar_trans, char_invol F hf, mul_one] at ht

omit [T2Space K] [SecondCountableTopology K] [Fintype ι] [MeasurableSpace K] [BorelSpace K] in
private lemma prod_scale (w : ι → K) (s : Finset ι) :
    (modulus K (∏ i ∈ s, w i) : ℝ≥0∞) = ∏ i ∈ s, (modulus K (w i) : ℝ≥0∞) := by
  induction s using Finset.induction_on with
  | empty => simp [map_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, ENNReal.coe_mul, ih]

private lemma diagonal_char (w : ι → K) (hd : (diagonal w).det ≠ 0)
    (e : (ι → K) ≃ₜ+ (ι → K)) (he : ∀ x, e x = (diagonal w).mulVec x) :
    addEquivAddHaarChar e = modulus K (diagonal w).det := by
  let μ : Measure K := Measure.addHaar
  have : μ.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure K).IsAddHaarMeasure
  obtain ⟨U,hc,hU⟩ := exists_compact_mem_nhds (0 : K)
  rw [det_diagonal] at hd ⊢
  have hw (i) := Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)
  let f (i : ι) := ContinuousAddEquiv.mulLeft (Units.mk0 (w i) (hw i))
  let ν : Measure (ι → K) := Measure.pi fun _ => μ
  have hν : ν.IsAddHaarMeasure := by unfold ν; infer_instance
  let S : Set (ι → K) := Set.univ.pi fun _ => U
  have h2 : IsCompact S := isCompact_univ_pi (fun _ => hc)
  have hp : e ⁻¹' S = Set.univ.pi (fun i => f i ⁻¹' U) := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_univ_pi, he, mulVec_diagonal]
    rfl
  apply ENNReal.coe_injective
  have hne : 0 < ν (e ⁻¹' S) := by
    let V : Set (ι → K) := Set.univ.pi fun _ => interior U
    have ho : IsOpen V := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_interior)
    have hn : V.Nonempty := ⟨0, Set.mem_univ_pi.mpr fun _ => mem_interior_iff_mem_nhds.mpr hU⟩
    apply lt_of_lt_of_le ((ho.preimage e.continuous).measure_pos ν (hn.preimage e.surjective))
    apply measure_mono (Set.preimage_mono _)
    exact fun _ hx => Set.mem_univ_pi.mpr fun i => interior_subset (Set.mem_univ_pi.mp hx i)
  have hlt : ν (e ⁻¹' S) < ⊤ := (e.toHomeomorph.isCompact_preimage.mpr h2).measure_lt_top
  apply (ENNReal.mul_left_inj hne.ne' hlt.ne).mp
  have hreg : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have hνe := addEquivAddHaarChar_smul_preimage ν (X := S) e
  rw [Measure.nnreal_smul_coe_apply] at hνe
  rw [hνe, hp]
  unfold ν S
  rw [Measure.pi_pi, Measure.pi_pi, prod_scale w, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [modulus_eq (hw i), character_mulLeft]
  exact (addEquivAddHaarChar_smul_preimage μ (X := U) (f i)).symm

/-- An invertible matrix acting on column vectors as a continuous additive equivalence. -/
def mulVecEquiv (d : Matrix ι ι K) (hd : d.det ≠ 0) : (ι → K) ≃ₜ+ (ι → K) where
  toFun := d.mulVec
  invFun := d⁻¹.mulVec
  left_inv x := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  right_inv x := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  map_add' := d.mulVec_add
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

/-- The Haar character of a linear automorphism is the modulus of its determinant. -/
theorem character_eq (d : Matrix ι ι K) (hd : d.det ≠ 0)
    (e : (ι → K) ≃ₜ+ (ι → K)) (he : ∀ x, e x = d.mulVec x) :
    addEquivAddHaarChar e = modulus K d.det := by
  revert e
  apply diagonal_transvection_induction_of_det_ne_zero
    (fun m : Matrix ι ι K => ∀ e : (ι → K) ≃ₜ+ (ι → K), (∀ x, e x = m.mulVec x) →
      addEquivAddHaarChar e = modulus K m.det) d hd
  · exact diagonal_char
  · intro t e he
    rw [t.det, map_one]
    exact shear_char t.i t.j t.hij t.c e he
  · intro a b ha hb ha' hb' e he
    have eq : e = (mulVecEquiv b hb).trans (mulVecEquiv a ha) := by
      apply ContinuousAddEquiv.ext
      intro x
      change e x = a.mulVec (b.mulVec x)
      rw [he, mulVec_mulVec]
    rw [eq, addEquivAddHaarChar_trans, hb' _ (fun _ => rfl), ha' _ (fun _ => rfl),
      det_mul, map_mul, mul_comm]

/-- Substitute a matrix in a vector-valued Haar integral, with any Haar normalization. -/
theorem integral_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (ι → K)) [μ.IsAddHaarMeasure] (d : Matrix ι ι K) (hd : d.det ≠ 0)
    (F : (ι → K) → E) :
    (∫ x, F (d.mulVec x) ∂μ) = (modulus K d.det)⁻¹ • ∫ x, F x ∂μ := by
  rw [← character_eq d hd (mulVecEquiv d hd) (fun _ => rfl)]
  exact integral_equiv μ (mulVecEquiv d hd) F

end GoldbachCircleToolkit.HaarMatrix
end
