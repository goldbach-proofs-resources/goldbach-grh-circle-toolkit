/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.ClippedPotentialKit
import GoldbachCircleToolkit.HolomorphicContactKit
import GoldbachCircleToolkit.ProjectionCostKit
import GoldbachCircleToolkit.SchurSupportKit
import GoldbachCircleToolkit.SingularComparisonKit

/-! Cut exactly at the first strictly low squared singular value. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- All ties are kept on the high side. The first strictly low index exists even
if the matrix is injective, since singular values are extended by zero. -/
theorem pivot_cut (M : E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z) :
    ∃ r ≤ finrank ℂ E, (∀ i < r, z ≤ sqv M i) ∧ (∀ i ≥ r, sqv M i < z) ∧
      (r : ℝ) * z ≤ mass z M := by
  have hend : sqv M (finrank ℂ E) < z := by
    simpa [sqv, M.singularValues_of_finrank_le le_rfl] using hz
  have hex : ∃ i, sqv M i < z := ⟨_, hend⟩
  let r := Nat.find hex
  have hr : r ≤ finrank ℂ E := Nat.find_min' hex hend
  have hh : ∀ i < r, z ≤ sqv M i := fun _ hi => le_of_not_gt (Nat.find_min hex hi)
  refine ⟨r, hr, hh, fun i hi => ?_, ?_⟩
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (M.singularValues_nonneg i)
      (M.singularValues_antitone hi) 2) (Nat.find_spec hex)
  · calc
      _ = ∑ _i ∈ Finset.range r, z := by simp
      _ ≤ ∑ i ∈ Finset.range r, min (sqv M i) z :=
        Finset.sum_le_sum fun i hi => le_min (hh i (Finset.mem_range.mp hi)) le_rfl
      _ ≤ mass z M := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hr) (fun _ _ _ => le_min (sq_nonneg _) hz.le)

/-- Equality in the logarithmic minor bound at a singular frame. -/
theorem pivot_touch (M : E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z)
    {r : ℕ} (hr : r ≤ finrank ℂ E) (hh : ∀ i < r, z ≤ sqv M i)
    (ht : ∀ i ≥ r, sqv M i < z) {u : Fin r → E} {v : Fin r → F}
    (hv : Orthonormal ℂ v) (huM : ∀ i, M (u i) = (M.singularValues i : ℂ) • v i) :
    (block u v M).det ≠ 0 ∧
    pot z M = z * Real.log (‖(block u v M).det‖ ^ 2) +
      (∑ i ∈ Finset.Ico r (finrank ℂ E), sqv M i) + (r : ℝ) * (z - z * Real.log z) := by
  have pos : ∀ i ∈ Finset.range r, 0 < sqv M i := fun i hi =>
    hz.trans_le (hh i (Finset.mem_range.mp hi))
  have hd := pivot_product M hv huM
  constructor
  · intro he
    have hp := Finset.prod_pos pos
    rw [← hd, he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hp
    exact lt_irrefl _ hp
  · have high : ∀ i ∈ Finset.range r, phi z (sqv M i) =
        z * Real.log (sqv M i) + (z - z * Real.log z) := by
      intro i hi
      unfold phi
      split
      next h =>
        rw [le_antisymm h (hh i (Finset.mem_range.mp hi))]
        ring
      next =>
        rw [Real.log_div (pos i hi).ne' hz.ne']
        ring
    have low : ∀ i ∈ Finset.Ico r (finrank ℂ E), phi z (sqv M i) = sqv M i :=
      fun i hi => ite_eq_left (ht i (Finset.mem_Ico.mp hi).1).le
    unfold pot spectral
    rw [← Finset.sum_range_add_sum_Ico _ hr, Finset.sum_congr rfl high,
      Finset.sum_congr rfl low, hd, Real.log_prod (fun i hi => (pos i hi).ne'),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    ring

end
end GoldbachCircleToolkit.TripleCompression

/-! A single maximizing input controls every complex direction. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open Filter Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- At a global maximum of the penalized potential, the corner determined by
all high singular directions is small on the entire input space. -/
theorem corner_at_max (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z s : ℝ} (hz : 0 < z)
    (x : V) (hm : ∀ t : V, pot z (A t) - s * ‖t‖ ^ 2 ≤ pot z (A x) - s * ‖x‖ ^ 2)
    {r : ℕ} (hr : r ≤ finrank ℂ E) (hh : ∀ i < r, z ≤ sqv (A x) i)
    (ht : ∀ i ≥ r, sqv (A x) i < z) {u : Fin r → E} {v : Fin r → F}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (huM : ∀ i, A x (u i) = ((A x).singularValues i : ℂ) • v i)
    (hvM : ∀ i, (A x).adjoint (v i) = ((A x).singularValues i : ℂ) • u i)
    (hstd : ∀ i : Fin r, ∃ hi : i.val < finrank ℂ E, u i = stdFrame (A x) ⟨i.val, hi⟩)
    (y : V) : hs2 (corner u v (A y)) ≤ s * ‖y‖ ^ 2 := by
  obtain ⟨hd, htch⟩ := pivot_touch (A x) hz hr hh ht hv huM
  obtain ⟨hsmall, htail⟩ := highTail (A x) hz ht hu hvM hstd
  have ha := analyticAt_block_det u v (A x) (A y)
  have hd0 : (block u v (A x + (0 : ℂ) • A y)).det ≠ 0 := by simpa using hd
  have hR := pack_analytic (analyticR u v (A x) (A y)) (analyticAt_analyticR u v (A x) (A y) hd)
  rw [← pack_sq]
  apply HolomorphicContact.norm_sq_le_of_log_contact
    (P := fun w => pot z (A x + w • A y)) (x := x) (z := z)
    (a := pack (corner u v (A x))) (k := (r : ℝ) * (z - z * Real.log z)) ha hd0 hR
  · filter_upwards [ha.continuousAt.eventually_ne hd0,
      residual_sqv_eventually u v (A x) (A y) hu hv huM hvM hd hsmall] with w hw hs
    have h := schur_support u v (A x + w • A y) hu hv hw hz hs
    rw [residual_curve u v (A x) (A y) hu hv huM hvM w (isUnit_iff_ne_zero.mpr hw),
      ← pack_sq, pack_sub, pack_add, pack_smul, pack_smul, add_right_comm] at h
    exact h
  · simpa only [zero_smul, add_zero, pack_sq, htail] using htch
  · filter_upwards with w
    simpa only [map_add, map_smul, zero_smul, add_zero] using hm (x + w • y)

/-- A simultaneous spectral cut from one witness in the closed ball.
The cutoff uses the entire high singular space, including ties. -/
theorem common_cut (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z s : ℝ} (hz : 0 < z)
    (hs : ∀ x, ‖x‖ ≤ 1 → mass z (A x) ≤ s) :
    ∃ (x : V) (r : ℕ) (u : Fin r → E) (v : Fin r → F),
      ‖x‖ ≤ 1 ∧ Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (∀ i, A x (u i) = ((A x).singularValues i : ℂ) • v i) ∧
      (∀ i, (A x).adjoint (v i) = ((A x).singularValues i : ℂ) • u i) ∧
      (∀ i < r, z ≤ sqv (A x) i) ∧ (∀ i ≥ r, sqv (A x) i < z) ∧
      (r : ℝ) * z ≤ s ∧ ∀ y, hs2 (corner u v (A y)) ≤ s * ‖y‖ ^ 2 := by
  obtain ⟨x, hx, hm⟩ := pot_max A hz hs
  obtain ⟨r, hr, hh, ht, hcost⟩ := pivot_cut (A x) hz
  obtain ⟨u, v, hu, hv, huM, hvM, hstd⟩ :=
    singular_frames_std (A x) r (fun i hi => hz.trans_le (hh i hi))
  exact ⟨x, r, u, v, hx, hu, hv, huM, hvM, hh, ht, hcost.trans (hs x hx),
    corner_at_max A hz x hm hr hh ht hu hv huM hvM hstd⟩

end
end GoldbachCircleToolkit.TripleCompression

/-! Reduction of a continuous operator family on a Hilbert space to finite-dimensional inputs. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Projection onto the orthogonal complement of the kernel preserves the entire operator
and does not increase the input norm. Its range embeds into the finite-dimensional target. -/
theorem finite_input {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (A : X →ₗ[ℂ] E →ₗ[ℂ] F) (hc : Continuous (fun x => (A x).toContinuousLinearMap)) :
    ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧
      ∀ x : X, ∃ y : U, ‖y‖ ≤ ‖x‖ ∧ A (y : X) = A x := by
  have hclosed : IsClosed (A.ker : Set X) := by
    have heq : (A.ker : Set X) = {x | (A x).toContinuousLinearMap = 0} := by
      ext x
      simp
    rw [heq]
    exact isClosed_eq hc continuous_const
  have : CompleteSpace A.ker := hclosed.completeSpace_coe
  refine ⟨A.kerᗮ, FiniteDimensional.of_injective (A.domRestrict A.kerᗮ)
    (injective_domRestrict_iff.mpr A.ker.orthogonal_disjoint.symm), fun x => ?_⟩
  refine ⟨A.kerᗮ.orthogonalProjectionOnto x, A.kerᗮ.norm_orthogonalProjectionOnto_apply_le x, ?_⟩
  have hk : A (A.ker.starProjection x) = 0 := mem_ker.mp (A.ker.starProjection_apply_mem x)
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
    map_sub, hk, sub_zero]

end
end GoldbachCircleToolkit.TripleCompression

/-! Two-sided compression at most three times the clipped spectral peak. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- One pair of equal-rank projections controls all directions. The two
rank charges and the residual are each bounded by the same peak. -/
theorem compression_witness (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z) :
    ∃ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsStarProjection L ∧ IsStarProjection R ∧
      finrank ℂ L.range = finrank ℂ R.range ∧ (finrank ℂ L.range : ℝ) * z ≤ peak z A ∧
      (∀ y, hs2 ((LinearMap.id - L) ∘ₗ (A y) ∘ₗ (LinearMap.id - R)) ≤ peak z A * ‖y‖ ^ 2) ∧
      cost z A L R ≤ 3 * peak z A := by
  obtain ⟨_, r, u, v, _, hu, hv, _, _, _, _, hr, hall⟩ := common_cut A hz (mass_le_peak z A)
  have hL : finrank ℂ (proj v).range = r := (proj_finrank hv).trans (Fintype.card_fin r)
  have hR : finrank ℂ (proj u).range = r := (proj_finrank hu).trans (Fintype.card_fin r)
  refine ⟨proj v, proj u, isStarProjection_proj hv, isStarProjection_proj hu,
    hL.trans hR.symm, by rwa [hL], hall, ?_⟩
  have hs : 0 ≤ peak z A := le_trans (mul_nonneg (Nat.cast_nonneg _) hz.le) hr
  have : Nonempty (Metric.closedBall (0 : V) 1) := ⟨⟨0, by simp⟩⟩
  have hb : (⨆ y : Metric.closedBall (0 : V) 1, hs2 (corner u v (A y.val))) ≤ peak z A := by
    refine ciSup_le fun y => (hall y.val).trans (mul_le_of_le_one_right hs ?_)
    have hy : ‖y.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using y.property
    exact pow_le_one₀ (norm_nonneg _) hy
  unfold cost
  rw [hL, hR]
  exact (add_le_add le_rfl hb).trans (by linarith only [hr])

/-- The minimum is attained. The minimizing projections need not be the
equal-rank pair produced by the singular-value construction. -/
theorem triple_compression (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z) :
    ∃ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsStarProjection L ∧ IsStarProjection R ∧
      peak z A ≤ cost z A L R ∧ cost z A L R ≤ 3 * peak z A ∧
      ∀ (L' : F →ₗ[ℂ] F) (R' : E →ₗ[ℂ] E), IsStarProjection L' → IsStarProjection R' →
        cost z A L R ≤ cost z A L' R' := by
  obtain ⟨L, R, hL, hR, hm⟩ := cost_min z A
  obtain ⟨P, Q, hP, hQ, _, _, _, h⟩ := compression_witness A hz
  exact ⟨L, R, hL, hR, peak_le_cost A hz L R, (hm P Q hP hQ).trans h, hm⟩

/-- The input need only be a Hilbert space if the family is continuous.
The two matrix spaces are still finite dimensional. -/
theorem triple_compression_hilbert {X : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (A : X →ₗ[ℂ] E →ₗ[ℂ] F)
    (hc : Continuous (fun x => (A x).toContinuousLinearMap)) {z : ℝ} (hz : 0 < z) :
    ∃ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsStarProjection L ∧ IsStarProjection R ∧
      peak z A ≤ cost z A L R ∧ cost z A L R ≤ 3 * peak z A ∧
      ∀ (L' : F →ₗ[ℂ] F) (R' : E →ₗ[ℂ] E), IsStarProjection L' → IsStarProjection R' →
        cost z A L R ≤ cost z A L' R' := by
  obtain ⟨U, hU, hrep⟩ := finite_input A hc
  let B := A.domRestrict U
  have hsup (f : (E →ₗ[ℂ] F) → ℝ) :
      (⨆ x : Metric.closedBall (0 : X) 1, f (A x.val)) =
      ⨆ y : Metric.closedBall (0 : U) 1, f (B y.val) := by
    unfold iSup
    apply congrArg sSup
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, he⟩ := hrep x.val
      have hy' : ‖y‖ ≤ 1 := hy.trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property)
      exact ⟨⟨y, by simpa using hy'⟩, congrArg f he⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨(y.val : X), by
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖y.val‖ ≤ 1
        simpa only [Metric.mem_closedBall, dist_zero_right] using y.property⟩, rfl⟩
  have hp : peak z A = peak z B := hsup (mass z)
  have he (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E) : cost z A L R = cost z B L R :=
    congrArg (_ + ·) (hsup (fun M => hs2 ((LinearMap.id - L) ∘ₗ M ∘ₗ (LinearMap.id - R))))
  simp only [hp, he]
  exact triple_compression B hz

end
end GoldbachCircleToolkit.TripleCompression
