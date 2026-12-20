/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import GoldbachCircleToolkit.SingularComparisonKit

/-! A finite summation proof of the potential bound from shifted initial products. -/

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

private theorem log_tangent_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    t + t * (Real.log x - Real.log t) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ht)
  rw [Real.log_div hx.ne' ht.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub t (x / t), mul_div_cancel₀ _ ht.ne'] at h'
  linarith

/-- The affine support of the potential in log coordinates, with slope at most the cutoff. -/
theorem phi_log_support {x t z : ℝ} (hx : 0 < x) (ht : 0 < t) (htz : t ≤ z) :
    t + t * (Real.log x - Real.log t) ≤ phi z x := by
  rw [phi]
  split
  · exact log_tangent_le hx ht
  · rename_i h
    have hz := ht.trans_le htz
    rw [Real.log_div hx.ne' hz.ne']
    have hlog := Real.log_le_log hz (le_of_not_ge h)
    linarith only [log_tangent_le hz ht,
      mul_le_mul_of_nonneg_right htz (sub_nonneg.mpr hlog)]

/-- A shifted initial product bound implies a potential bound. The sequence `a` need
not be sorted. Only strictly positive prefixes of `b`, including the empty product,
enter the product hypothesis. -/
theorem pot_of_products (a b : ℕ → ℝ) (n r : ℕ) (d z : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hbz : ∀ i < n, b i ≤ z)
    (hanti : Antitone b) (hd : 0 < d) (hz : 0 < z)
    (hprod : ∀ k ≤ n, (∀ i < k, 0 < b i) →
      r + k ≤ n ∧ d * (∏ i ∈ Finset.range k, b i) ≤ ∏ i ∈ Finset.range (r+k), a i) :
    z * Real.log d + r * (z - z * Real.log z) + ∑ i ∈ Finset.range n, b i ≤
      ∑ i ∈ Finset.range n, phi z (a i) := by
  let D (k : ℕ) := (∑ i ∈ Finset.range (r+k), Real.log (a i)) -
    (Real.log d + ∑ i ∈ Finset.range k, Real.log (b i))
  have hlog (k : ℕ) (hk : k ≤ n) (hp : ∀ i < k, 0 < b i) :
      (∀ i < r+k, 0 < a i) ∧ 0 ≤ D k := by
    have h := (hprod k hk hp).2
    have hbp : 0 < ∏ i ∈ Finset.range k, b i :=
      Finset.prod_pos fun i hi => hp i (Finset.mem_range.mp hi)
    have hne := Finset.prod_ne_zero_iff.mp ((mul_pos hd hbp).trans_le h).ne'
    refine ⟨fun i hi => lt_of_le_of_ne (ha i) (hne i (Finset.mem_range.mpr hi)).symm, ?_⟩
    have h' := Real.log_le_log (mul_pos hd hbp) h
    rw [Real.log_mul hd.ne' hbp.ne', Real.log_prod (f := b) (s := Finset.range k)
      (fun i hi => (hp i (Finset.mem_range.mp hi)).ne'), Real.log_prod hne] at h'
    exact sub_nonneg.mpr h'
  -- Keep the log surplus at every admissible slope. At the next step use slope b k.
  have hprefix (k : ℕ) (hk : k ≤ n) (hp : ∀ i < k, 0 < b i) (t : ℝ)
      (ht : t ≤ z) (hs : ∀ i < k, t ≤ b i) :
      z * Real.log d + r * (z - z * Real.log z) + (∑ i ∈ Finset.range k, b i) +
        t * D k ≤ ∑ i ∈ Finset.range (r+k), phi z (a i) := by
    induction k generalizing t with
    | zero =>
      obtain ⟨hap, hD⟩ := hlog 0 hk hp
      have hsum := Finset.sum_le_sum (s := Finset.range (r+0))
        (fun i hi => phi_log_support (hap i (Finset.mem_range.mp hi)) hz le_rfl)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_right ht hD
      simp only [D, Finset.range_zero, Finset.sum_empty, add_zero] at hmul hsum ⊢
      linarith only [hmul, hsum]
    | succ k ih =>
      obtain ⟨hap, hD⟩ := hlog (k+1) hk hp
      have hprev := ih (Nat.le_of_succ_le hk)
        (fun i hi => hp i (Nat.lt_succ_of_lt hi)) (b k) (hbz k hk)
        (fun i hi => hanti hi.le)
      have hstep := phi_log_support (hap (r+k) (by omega)) (hp k (by omega)) (hbz k hk)
      have hmul := mul_le_mul_of_nonneg_right (hs k (by omega)) hD
      simp only [D, ← Nat.add_assoc, Finset.sum_range_succ] at hprev hmul ⊢
      linarith only [hmul, hprev, hstep]
  -- Truncate at the first zero. This also covers r = 0 or an empty positive part.
  have hex : ∃ i, n ≤ i ∨ b i = 0 := ⟨n, Or.inl le_rfl⟩
  let k := Nat.find hex
  have hk : k ≤ n := Nat.find_min' hex (Or.inl le_rfl)
  have hp (i : ℕ) (hi : i < k) : 0 < b i :=
    lt_of_le_of_ne (hb i) (fun h => Nat.find_min hex hi (Or.inr h.symm))
  have heq : ∑ i ∈ Finset.range k, b i = ∑ i ∈ Finset.range n, b i := by
    refine Finset.sum_subset (Finset.range_mono hk) ?_
    intro i hi hki
    have hle : k ≤ i := le_of_not_gt (fun h => hki (Finset.mem_range.mpr h))
    have hk0 : b k = 0 := (Nat.find_spec hex).resolve_left
      (not_le.mpr (hle.trans_lt (Finset.mem_range.mp hi)))
    exact le_antisymm ((hanti hle).trans_eq hk0) (hb i)
  have h := hprefix k hk hp 0 hz.le (fun i _ => hb i)
  rw [heq, zero_mul, add_zero] at h
  refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (hprod k hk hp).1) ?_)
  intro i _ _
  rw [phi]
  split
  · exact ha i
  · rename_i h
    exact add_nonneg hz.le (mul_nonneg hz.le
      (Real.log_nonneg ((one_le_div hz).mpr (le_of_not_ge h))))

end
end GoldbachCircleToolkit.TripleCompression

/-! Continuity and global maximization of the penalized spectral potential. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Squared singular values are continuous for the operator norm. -/
theorem continuous_sqv (i : ℕ) :
    Continuous (fun A : E →L[ℂ] F => sqv A.toLinearMap i) := by
  have h : LipschitzWith 1 (fun A : E →L[ℂ] F => A.toLinearMap.singularValues i) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    have hab : A.toLinearMap.singularValues i ≤ B.toLinearMap.singularValues i + ‖A - B‖ :=
      singular_le_add A.toLinearMap B.toLinearMap i
    have hba : B.toLinearMap.singularValues i ≤ A.toLinearMap.singularValues i + ‖B - A‖ :=
      singular_le_add B.toLinearMap A.toLinearMap i
    rw [norm_sub_rev] at hba
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
    constructor <;> linarith
  exact h.continuous.pow 2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Continuity along a linear family, without imposing a topology on algebraic maps. -/
theorem continuous_sqv_comp (A : V →ₗ[ℂ] E →ₗ[ℂ] F) (i : ℕ) :
    Continuous (fun x => sqv (A x) i) := by
  let B : V →ₗ[ℂ] E →L[ℂ] F := LinearMap.toContinuousLinearMap.toLinearMap.comp A
  have h : Continuous (fun x => (A x).toContinuousLinearMap) := B.continuous_of_finiteDimensional
  have he (x : V) : (A x).toContinuousLinearMap.toLinearMap = A x := rfl
  have hc := (continuous_sqv (E := E) (F := F) i).comp h
  simpa only [Function.comp_def, he] using hc

theorem continuous_phi {z : ℝ} (hz : 0 < z) : Continuous (phi z) := by
  have he : phi z = fun x => min x z + z * Real.log (max x z / z) := by
    funext x
    by_cases h : x ≤ z
    · simp [phi, h, div_self hz.ne']
    · simp [phi, h, min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
  rw [he]
  exact (continuous_id.min continuous_const).add (continuous_const.mul
    (((continuous_id.max continuous_const).div_const z).log fun x =>
      (div_pos (hz.trans_le (le_max_right x z)) hz).ne'))

theorem continuous_pot_comp (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z : ℝ} (hz : 0 < z) :
    Continuous (fun x => pot z (A x)) :=
  continuous_finsetSum (Finset.range (finrank ℂ E)) fun i _ => (continuous_phi hz).comp (continuous_sqv_comp A i)

/-- The tangent bound in the radial parameter also covers a crossing of the cutoff. -/
theorem phi_radial {z t x : ℝ} (hz : 0 < z) (ht : 1 ≤ t) :
    phi z (t * x) ≤ phi z x + (t - 1) * min x z := by
  by_cases h : x ≤ z
  · rw [min_eq_left h, phi, phi, ite_eq_left h]
    split
    · exact le_of_eq (by ring)
    · rename_i hx
      have hk := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hz.trans (lt_of_not_ge hx)) hz)) hz.le
      rw [mul_sub, mul_div_cancel₀ _ hz.ne'] at hk
      linarith
  · have hx := lt_of_not_ge h
    have hx0 := hz.trans hx
    have htx := hx.trans_le (le_mul_of_one_le_left hx0.le ht)
    rw [min_eq_right hx.le, phi, phi, ite_eq_right htx.not_ge, ite_eq_right h, mul_div_assoc,
      Real.log_mul (zero_lt_one.trans_le ht).ne' (div_pos hx0 hz).ne']
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (zero_lt_one.trans_le ht)) hz.le]

private theorem sqv_smul_le (A : E →ₗ[ℂ] F) (c : ℂ) (i : ℕ) :
    sqv (c • A) i ≤ ‖c‖ ^ 2 * sqv A i := by
  obtain ⟨S, hd, h⟩ := exists_sqv_bound A i
  refine sqv_bound _ _ S (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hd fun x hx => ?_
  rw [LinearMap.smul_apply, norm_smul, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)

theorem sqv_smul_eq (A : E →ₗ[ℂ] F) (c : ℂ) (i : ℕ) :
    sqv (c • A) i = ‖c‖ ^ 2 * sqv A i := by
  refine le_antisymm (sqv_smul_le A c i) ?_
  by_cases hc : c = 0
  · rw [hc, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact sq_nonneg _
  · have h := sqv_smul_le (c • A) c⁻¹ i
    rw [inv_smul_smul₀ hc, norm_inv, inv_pow] at h
    exact (le_inv_mul_iff₀ (pow_pos (norm_pos_iff.mpr hc) 2)).mp h

theorem pot_radial (A : E →ₗ[ℂ] F) (c : ℂ) {z : ℝ} (hz : 0 < z) (hc : 1 ≤ ‖c‖) :
    pot z (c • A) ≤ pot z A + (‖c‖ ^ 2 - 1) * mass z A := by
  unfold pot mass spectral
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sqv_smul_eq]
  exact phi_radial hz (one_le_pow₀ hc)

/-- A maximum on the closed unit ball is already global. The radial estimate uses
only the clipped mass on the unit sphere, including directions at the cutoff. -/
theorem pot_max (A : V →ₗ[ℂ] E →ₗ[ℂ] F) {z s : ℝ} (hz : 0 < z)
    (hs : ∀ x, ‖x‖ ≤ 1 → mass z (A x) ≤ s) :
    ∃ x : V, ‖x‖ ≤ 1 ∧ ∀ y : V, pot z (A y) - s * ‖y‖^2 ≤ pot z (A x) - s * ‖x‖^2 := by
  let := FiniteDimensional.proper ℂ V
  have hf : Continuous (fun y : V => pot z (A y) - s * ‖y‖^2) :=
    (continuous_pot_comp A hz).sub (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) hf.continuousOn
  have hball (u : V) (hu : ‖u‖ ≤ 1) :
      pot z (A u) - s * ‖u‖^2 ≤ pot z (A x) - s * ‖x‖^2 :=
    hmax (show u ∈ Metric.closedBall (0 : V) 1 by simpa using hu)
  refine ⟨x, by simpa using hx, fun y => ?_⟩
  by_cases hy : ‖y‖ ≤ 1
  · exact hball y hy
  have hy1 := (lt_of_not_ge hy).le
  have hy0 := zero_lt_one.trans_le hy1
  let u := (‖y‖ : ℂ)⁻¹ • y
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.mp hy0)
  have hA : (‖y‖ : ℂ) • A u = A y := by
    rw [← map_smul, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hy0.ne')]
  have hp := pot_radial (A u) (‖y‖ : ℂ) hz (by rwa [Complex.norm_of_nonneg hy0.le])
  rw [hA, Complex.norm_of_nonneg hy0.le] at hp
  refine le_trans ?_ (hball u hu.le)
  rw [hu]
  linarith [mul_le_mul_of_nonneg_left (hs u hu.le)
    (sub_nonneg.mpr (one_le_pow₀ hy1 : 1 ≤ ‖y‖ ^ 2))]

end
end GoldbachCircleToolkit.TripleCompression

/-! Removing an initial segment of paired singular directions leaves exactly the spectral tail. -/

open Module LinearMap
open scoped ComplexInnerProductSpace

namespace GoldbachCircleToolkit.TripleCompression
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] in
private theorem tail_proj {r : ℕ} (u : Fin r → E) (x : E) :
    proj u x = ∑ i, ⟪u i, x⟫ • u i := by
  rw [proj, LinearMap.sum_apply]
  rfl

omit [FiniteDimensional ℂ E] in
private theorem tail_orth {r : ℕ} {u : Fin r → E} {x : E} (h : ∀ i, ⟪u i, x⟫ = 0) :
    (LinearMap.id - proj u : E →ₗ[ℂ] E) x = x ∧ ∀ y, ⟪x, (LinearMap.id - proj u : E →ₗ[ℂ] E) y⟫ = ⟪x, y⟫ := by
  have h' (i) : ⟪x, u i⟫ = 0 := inner_eq_zero_symm.mp (h i)
  simp [tail_proj, h, inner_sub_right, inner_sum, inner_smul_right, h']

/-- In the original right singular basis the corner Gram form is diagonal, with
the deleted eigenvalues replaced by zeros. -/
theorem highTail_inner (M : E →ₗ[ℂ] F) {r : ℕ} {u : Fin r → E} {v : Fin r → F}
    (hu : Orthonormal ℂ u)
    (hvM : ∀ i, M.adjoint (v i) = (M.singularValues i : ℂ) • u i)
    (hstd : ∀ i : Fin r, ∃ hi : i.val < finrank ℂ E, u i = stdFrame M ⟨i.val, hi⟩)
    (j : Fin (finrank ℂ E)) (x : E) :
    ⟪corner u v M (stdFrame M j), corner u v M x⟫ =
      ((if r ≤ j.val then sqv M j else 0 : ℝ) : ℂ) * ⟪stdFrame M j, x⟫ := by
  by_cases hj : r ≤ j.val
  · have hu0 (i : Fin r) : ⟪u i, stdFrame M j⟫ = 0 := by
      obtain ⟨h, hi⟩ := hstd i
      rw [hi]
      exact (stdFrame M).inner_eq_zero (Fin.ne_of_val_ne (ne_of_lt (i.isLt.trans_le hj)))
    have hv0 (i : Fin r) : ⟪v i, M (stdFrame M j)⟫ = 0 := by
      rw [← M.adjoint_inner_left, hvM, inner_smul_left, hu0, mul_zero]
    simp only [corner, comp_apply, hj, ↓reduceIte]
    rw [(tail_orth hu0).1, (tail_orth hv0).1, (tail_orth hv0).2,
      ← M.adjoint_inner_left, stdFrame_eigen, inner_smul_left, Complex.conj_ofReal,
      (tail_orth hu0).2]
  · let i : Fin r := ⟨j.val, lt_of_not_ge hj⟩
    have hi : u i = stdFrame M j := (hstd i).choose_spec
    have hfix : proj u (u i) = u i := by
      simp [tail_proj, orthonormal_iff_ite.mp hu, ite_smul]
    simp [corner, ← hi, hfix, hj]

/-- At a cut with all retained values strictly below the threshold, the corner has
strictly subthreshold squared norm and its squared Hilbert–Schmidt norm is the tail mass.
This includes an empty high block or an empty tail. -/
theorem highTail (M : E →ₗ[ℂ] F) {r : ℕ} {z : ℝ}
    (hz : 0 < z) (ht : ∀ i : ℕ, r ≤ i → sqv M i < z)
    {u : Fin r → E} {v : Fin r → F} (hu : Orthonormal ℂ u)
    (hvM : ∀ i, M.adjoint (v i) = (M.singularValues i : ℂ) • u i)
    (hstd : ∀ i : Fin r, ∃ hi : i.val < finrank ℂ E, u i = stdFrame M ⟨i.val, hi⟩) :
    sqv (corner u v M) 0 < z ∧
      hs2 (corner u v M) = ∑ i ∈ Finset.Ico r (finrank ℂ E), sqv M i := by
  let C := corner u v M
  have hdiag := highTail_inner M hu hvM hstd
  constructor
  · by_cases hd : 0 < finrank ℂ E
    · let x := stdFrame C ⟨0, hd⟩
      have hx : C.adjoint (C x) = (sqv C 0 : ℂ) • x := stdFrame_eigen C ⟨0, hd⟩
      obtain ⟨j, hj⟩ : ∃ j, ⟪stdFrame M j, x⟫ ≠ 0 := by
        by_contra! h
        have hxx := (stdFrame M).sum_inner_mul_inner x x
        have hn : ‖x‖ = 1 := (stdFrame C).orthonormal.norm_eq_one _
        simp [h, inner_self_eq_norm_sq_to_K, hn] at hxx
      have he := C.adjoint_inner_right (stdFrame M j) (C x)
      rw [hx, inner_smul_right, show ⟪C (stdFrame M j), C x⟫ = _ from hdiag j x] at he
      rw [show sqv (corner u v M) 0 = _ from Complex.ofReal_injective (mul_right_cancel₀ hj he)]
      split
      · exact ht j ‹_›
      · exact hz
    · simpa [sqv, C.singularValues_of_finrank_le (le_of_not_gt hd), C] using hz
  · have hf : Finset.Ico r (finrank ℂ E) =
        (Finset.range (finrank ℂ E)).filter (fun j => r ≤ j) := by
      ext j
      simp [and_comm]
    rw [hs_basis _ (stdFrame M), hf, Finset.sum_filter, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he := hdiag j (stdFrame M j)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      (stdFrame M).orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one] at he
    rw [← RCLike.ofReal_inj (K := ℂ), RCLike.ofReal_pow]
    exact he

end
end GoldbachCircleToolkit.TripleCompression
