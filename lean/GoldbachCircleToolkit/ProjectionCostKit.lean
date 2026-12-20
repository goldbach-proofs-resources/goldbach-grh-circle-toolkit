/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.LinearAlgebra.Trace
import GoldbachCircleToolkit.ClippedPotentialKit
import GoldbachCircleToolkit.SingularComparisonKit

/-! The rank cost of a two-sided compression and orthogonal projections from frames. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

section Frames

variable {ι : Type} [Fintype ι]

private theorem proj_eval_sum (u : ι → E) (x : E) :
    proj u x = ∑ i, ⟪u i, x⟫ • u i := by
  simp [proj, LinearMap.sum_apply]

/-- The frame operator is self-adjoint even before imposing orthonormality. -/
theorem proj_adjoint [FiniteDimensional ℂ E] (u : ι → E) : (proj u).adjoint = proj u := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, proj_eval_sum, proj_eval_sum, inner_sum, sum_inner]
  simp only [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

private theorem proj_fix_frame {u : ι → E} (hu : Orthonormal ℂ u) (j : ι) :
    proj u (u j) = u j := by
  classical
  simp [proj_eval_sum, orthonormal_iff_ite.mp hu, ite_smul]

/-- An orthonormal frame gives an idempotent. -/
theorem proj_idem {u : ι → E} (hu : Orthonormal ℂ u) : proj u ∘ₗ proj u = proj u := by
  apply LinearMap.ext
  intro x
  rw [comp_apply, proj_eval_sum u x, map_sum]
  simp only [map_smul, proj_fix_frame hu]

/-- The projection rank is exactly the number of frame vectors. -/
theorem proj_finrank {u : ι → E} (hu : Orthonormal ℂ u) :
    finrank ℂ (proj u).range = Fintype.card ι := by
  have h : (proj u).range = Submodule.span ℂ (Set.range u) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [proj_eval_sum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨u i, proj_fix_frame hu i⟩
  rw [h, finrank_span_eq_card hu.linearIndependent]

end Frames

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Rank-k perturbations can pay z for each of the first k terms, then use the
uncapped spectrum of the remainder. Padding the sum also covers k above the dimension. -/
theorem mass_le_rank_add_hs2 (A B : E →ₗ[ℂ] F) (k : ℕ)
    (hk : finrank ℂ (LinearMap.range (A - B)) ≤ k) {z : ℝ} (hz : 0 < z) :
    mass z A ≤ z * k + hs2 B := by
  let f (i : ℕ) := min (sqv A i) z
  let n := finrank ℂ E
  calc
    mass z A ≤ ∑ i ∈ Finset.range (k + n), f i := by
      change (∑ i ∈ Finset.range n, f i) ≤ _
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_left n k))
        (fun _ _ _ => le_min (sq_nonneg _) hz.le)
    _ = (∑ i ∈ Finset.range k, f i) + ∑ i ∈ Finset.range n, f (k + i) :=
      Finset.sum_range_add f k n
    _ ≤ z * k + hs2 B := by
      apply add_le_add
      · calc
          _ ≤ ∑ _i ∈ Finset.range k, z := Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ = z * k := by simp [mul_comm]
      · change _ ≤ ∑ i ∈ Finset.range n, sqv B i
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Nat.add_comm k i]
        exact (min_le_left _ _).trans (sqv_le_of_rank_sub_le A B i k hk)

/-- Any two linear maps pay at most their ranks for the discarded part. -/
theorem rank_discarded_le (A : E →ₗ[ℂ] F) (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E) :
    finrank ℂ (LinearMap.range (A - (LinearMap.id - L) ∘ₗ A ∘ₗ (LinearMap.id - R))) ≤
      finrank ℂ L.range + finrank ℂ R.range := by
  let T := (LinearMap.id - L) ∘ₗ A
  have he : A - (LinearMap.id - L) ∘ₗ A ∘ₗ (LinearMap.id - R) = L ∘ₗ A + T ∘ₗ R := by
    simp only [T, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_id]
    abel
  rw [he]
  refine (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans ?_
  have hL := Submodule.finrank_mono (LinearMap.range_comp_le_range A L)
  have hR : finrank ℂ (T ∘ₗ R).range ≤ finrank ℂ R.range := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have := (L ∘ₗ A).range.finrank_sup_add_finrank_inf_eq (T ∘ₗ R).range
  omega

/-- Lower half of the two-sided compression inequality, pointwise in the input.
The estimate needs neither self-adjointness nor idempotence of the two maps. -/
theorem mass_le_cost (A : E →ₗ[ℂ] F) (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E)
    {z : ℝ} (hz : 0 < z) :
    mass z A ≤ z * ((finrank ℂ L.range : ℝ) + (finrank ℂ R.range : ℝ)) +
      hs2 ((LinearMap.id - L) ∘ₗ A ∘ₗ (LinearMap.id - R)) := by
  rw [← Nat.cast_add]
  exact mass_le_rank_add_hs2 A _ _ (rank_discarded_le A L R) hz

end
end GoldbachCircleToolkit.TripleCompression

/-! Orthogonal projections form a compact set on which rank varies continuously. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A self-adjoint idempotent on the original Hilbert space. -/
def IsOrth (P : E →ₗ[ℂ] E) : Prop := P.adjoint = P ∧ P ∘ₗ P = P

/-- All orthogonal projections, with the operator norm topology. -/
def orthSet (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Set (E →L[ℂ] E) := {P | IsOrth P.toLinearMap}

theorem mem_orthSet_iff (P : E →L[ℂ] E) :
    have := FiniteDimensional.completeSpace ℂ E
    P ∈ orthSet E ↔ P.adjoint = P ∧ P * P = P := by
  have := FiniteDimensional.completeSpace ℂ E
  change (P.toLinearMap.adjoint = P.toLinearMap ∧
    (P.comp P).toLinearMap = P.toLinearMap) ↔ _
  rw [ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.coe_inj,
    ContinuousLinearMap.coe_inj]
  rfl

theorem norm_le_one_of_mem_orthSet {P : E →L[ℂ] E} (h : P ∈ orthSet E) : ‖P‖ ≤ 1 := by
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨hs, hi⟩ := (mem_orthSet_iff P).mp h
  have hnorm := P.norm_adjoint_comp_self
  change P.comp P = P at hi
  rw [hs, hi] at hnorm
  by_contra! h'
  exact (lt_mul_of_one_lt_right (zero_lt_one.trans h') h').ne hnorm

variable (E)

theorem isCompact_orthSet : IsCompact (orthSet E) := by
  have := FiniteDimensional.completeSpace ℂ E
  have := FiniteDimensional.proper ℂ (E →L[ℂ] E)
  have he : orthSet E = {P : E →L[ℂ] E | P.adjoint = P} ∩ {P | P * P = P} :=
    Set.ext mem_orthSet_iff
  have hc : IsClosed (orthSet E) := by
    rw [he]
    exact (isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
  apply (isCompact_closedBall (0 : E →L[ℂ] E) 1).of_isClosed_subset hc
  intro P hP
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one_of_mem_orthSet hP

/-- On projections, the real part of the trace computes the rank. -/
theorem continuousOn_rank :
    ContinuousOn (fun P : E →L[ℂ] E => (finrank ℂ P.toLinearMap.range : ℝ)) (orthSet E) := by
  let t : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ)
  refine (Complex.continuous_re.comp t.continuous_of_finiteDimensional).continuousOn.congr ?_
  intro P hP
  have hi : IsIdempotentElem P.toLinearMap := (show IsOrth P.toLinearMap from hP).2
  change _ = (LinearMap.trace ℂ E P.toLinearMap).re
  rw [hi.isProj_range.trace, Complex.natCast_re]

end
end GoldbachCircleToolkit.TripleCompression

/-! Unit-ball suprema and the lower bound for the two-sided compression cost. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The largest clipped spectral mass on the closed unit ball. -/
def peak (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) : ℝ :=
  ⨆ x : Metric.closedBall (0 : V) 1, mass z (A x.val)

/-- Rank charge plus the worst squared Hilbert-Schmidt norm of the residual. -/
def cost (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E) : ℝ :=
  z * ((finrank ℂ L.range : ℝ) + (finrank ℂ R.range : ℝ)) +
    ⨆ x : Metric.closedBall (0 : V) 1, hs2 ((LinearMap.id - L) ∘ₗ (A x.val) ∘ₗ (LinearMap.id - R))

private theorem le_ball_sup {f : V → ℝ} (hf : Continuous f) (x : V) (hx : ‖x‖ ≤ 1) :
    f x ≤ ⨆ y : Metric.closedBall (0 : V) 1, f y.val := by
  let := FiniteDimensional.proper ℂ V
  have hb : BddAbove (Set.range fun y : Metric.closedBall (0 : V) 1 => f y.val) := by
    refine ((isCompact_closedBall (0 : V) 1).bddAbove_image hf.continuousOn).mono ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨y.val, y.property, rfl⟩
  exact le_ciSup hb ⟨x, by simpa using hx⟩

theorem continuous_mass_comp (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) :
    Continuous (fun x => mass z (A x)) :=
  continuous_finsetSum (Finset.range (finrank ℂ E)) fun i _ =>
    (continuous_sqv_comp A i).min continuous_const

theorem continuous_hs2 : Continuous (fun A : E →L[ℂ] F => hs2 A.toLinearMap) :=
  continuous_finsetSum (Finset.range (finrank ℂ E)) fun i _ => continuous_sqv (E := E) (F := F) i

theorem continuous_hs2_comp (A : V →ₗ[ℂ] E →ₗ[ℂ] F) :
    Continuous (fun x => hs2 (A x)) :=
  continuous_finsetSum (Finset.range (finrank ℂ E)) fun i _ => continuous_sqv_comp A i

theorem mass_le_peak (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) (x : V) (hx : ‖x‖ ≤ 1) :
    mass z (A x) ≤ peak z A :=
  le_ball_sup (continuous_mass_comp z A) x hx

theorem hs2_corner_le (A : V →ₗ[ℂ] E →ₗ[ℂ] F) (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E)
    (x : V) (hx : ‖x‖ ≤ 1) :
    hs2 ((LinearMap.id - L) ∘ₗ (A x) ∘ₗ (LinearMap.id - R)) ≤
      ⨆ y : Metric.closedBall (0 : V) 1, hs2 ((LinearMap.id - L) ∘ₗ (A y.val) ∘ₗ (LinearMap.id - R)) := by
  let B : V →ₗ[ℂ] E →ₗ[ℂ] F :=
    { toFun := fun y => (LinearMap.id - L) ∘ₗ (A y) ∘ₗ (LinearMap.id - R)
      map_add' := by
        intro y w
        simp only [map_add, LinearMap.comp_add, LinearMap.add_comp]
      map_smul' := by
        intro c y
        simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply] }
  exact le_ball_sup (continuous_hs2_comp B) x hx

/-- The lower estimate holds for every pair of endomorphisms. -/
theorem peak_le_cost (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z)
    (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E) : peak z A ≤ cost z A L R := by
  have : Nonempty (Metric.closedBall (0 : V) 1) := ⟨⟨0, by simp⟩⟩
  refine ciSup_le fun x => (mass_le_cost (A x.val) L R hz).trans ?_
  exact add_le_add le_rfl (hs2_corner_le A L R x.val (by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property))

end
end GoldbachCircleToolkit.TripleCompression

/-! Attainment of the minimum of the two-sided compression cost. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F V : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem continuous_hs2_corner {X : Type} [TopologicalSpace X]
    (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {l : X → F →L[ℂ] F} {r : X → E →L[ℂ] E} {x : X → V}
    (hl : Continuous l) (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun t => hs2 ((LinearMap.id - (l t).toLinearMap) ∘ₗ
      (A (x t)) ∘ₗ (LinearMap.id - (r t).toLinearMap))) := by
  let B : V →ₗ[ℂ] E →L[ℂ] F := LinearMap.toContinuousLinearMap.toLinearMap.comp A
  have hB (v : V) : (B v).toLinearMap = A v := rfl
  have hiE : (ContinuousLinearMap.id ℂ E).toLinearMap = LinearMap.id := rfl
  have hiF : (ContinuousLinearMap.id ℂ F).toLinearMap = LinearMap.id := rfl
  have h := (continuous_hs2 (E := E) (F := F)).comp
    ((continuous_const (y := ContinuousLinearMap.id ℂ F) |>.sub hl).clm_comp
      ((B.continuous_of_finiteDimensional.comp hx).clm_comp
        (continuous_const (y := ContinuousLinearMap.id ℂ E) |>.sub hr)))
  simpa only [Function.comp_def, ContinuousLinearMap.toLinearMap_comp,
    Pi.sub_apply, ContinuousLinearMap.toLinearMap_sub, hB, hiE, hiF] using h

/-- Joint continuity in the two operators and the input gives continuity of the
worst residual on the compact unit ball. -/
theorem continuous_corner_sup (A : V →ₗ[ℂ] E →ₗ[ℂ] F) :
    Continuous (fun p : (F →L[ℂ] F) × (E →L[ℂ] E) =>
      ⨆ x : Metric.closedBall (0 : V) 1, hs2 ((LinearMap.id - p.1.toLinearMap) ∘ₗ
        (A x.val) ∘ₗ (LinearMap.id - p.2.toLinearMap))) := by
  let := FiniteDimensional.proper ℂ V
  let f := fun (p : (F →L[ℂ] F) × (E →L[ℂ] E)) (x : Metric.closedBall (0 : V) 1) =>
    hs2 ((LinearMap.id - p.1.toLinearMap) ∘ₗ (A x.val) ∘ₗ (LinearMap.id - p.2.toLinearMap))
  have hf : Continuous (Function.uncurry f) := by
    exact continuous_hs2_corner A continuous_fst.fst continuous_fst.snd
      (continuous_subtype_val.comp continuous_snd)
  have h := isCompact_univ.continuous_sSup (f := f) hf
  simp only [Set.image_univ] at h
  exact h

/-- The rank charge is continuous on the projection locus, including zero rank. -/
theorem continuousOn_cost (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) :
    ContinuousOn (fun p : (F →L[ℂ] F) × (E →L[ℂ] E) =>
      cost z A p.1.toLinearMap p.2.toLinearMap) (orthSet F ×ˢ orthSet E) := by
  have hl := (continuousOn_rank F).comp continuous_fst.continuousOn
    (show Set.MapsTo Prod.fst (orthSet F ×ˢ orthSet E) (orthSet F) from fun _ h => h.1)
  have hr := (continuousOn_rank E).comp continuous_snd.continuousOn
    (show Set.MapsTo Prod.snd (orthSet F ×ˢ orthSet E) (orthSet E) from fun _ h => h.2)
  exact (continuousOn_const.mul (hl.add hr)).add (continuous_corner_sup A).continuousOn

private theorem orthSet_nonempty : (orthSet E).Nonempty := by
  have := FiniteDimensional.completeSpace ℂ E
  exact ⟨0, (mem_orthSet_iff _).mpr (by simp)⟩

private theorem attained_clm (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) :
    ∃ p ∈ orthSet F ×ˢ orthSet E,
      IsMinOn (fun q : (F →L[ℂ] F) × (E →L[ℂ] E) =>
        cost z A q.1.toLinearMap q.2.toLinearMap) (orthSet F ×ˢ orthSet E) p :=
  ((isCompact_orthSet F).prod (isCompact_orthSet E)).exists_isMinOn
    (orthSet_nonempty.prod orthSet_nonempty) (continuousOn_cost z A)

private theorem lift_orth {T : E →ₗ[ℂ] E} (h : IsOrth T) :
    ∃ P ∈ orthSet E, P.toLinearMap = T := by
  refine ⟨T.toContinuousLinearMap, ?_, rfl⟩
  exact h

private theorem least_of_clm (g : (F →ₗ[ℂ] F) → (E →ₗ[ℂ] E) → ℝ)
    (p : (F →L[ℂ] F) × (E →L[ℂ] E))
    (hm : IsMinOn (fun q : (F →L[ℂ] F) × (E →L[ℂ] E) =>
      g q.1.toLinearMap q.2.toLinearMap) (orthSet F ×ˢ orthSet E) p)
    (L' : F →ₗ[ℂ] F) (R' : E →ₗ[ℂ] E) (hL : IsOrth L') (hR : IsOrth R') :
    g p.1.toLinearMap p.2.toLinearMap ≤ g L' R' := by
  obtain ⟨l, hl, el⟩ := lift_orth hL
  obtain ⟨r, hr, er⟩ := lift_orth hR
  rw [← el, ← er]
  exact isMinOn_iff.mp hm (l, r) ⟨hl, hr⟩

/-- A pair of orthogonal projections realizes the least cost for any real rank price. -/
theorem cost_min (z : ℝ) (A : V →ₗ[ℂ] E →ₗ[ℂ] F) :
    ∃ (L : F →ₗ[ℂ] F) (R : E →ₗ[ℂ] E), IsOrth L ∧ IsOrth R ∧
      ∀ (L' : F →ₗ[ℂ] F) (R' : E →ₗ[ℂ] E), IsOrth L' → IsOrth R' →
        cost z A L R ≤ cost z A L' R' := by
  obtain ⟨p, hp, hm⟩ := attained_clm z A
  exact ⟨p.1.toLinearMap, p.2.toLinearMap, hp.1, hp.2, least_of_clm (cost z A) p hm⟩

end
end GoldbachCircleToolkit.TripleCompression
