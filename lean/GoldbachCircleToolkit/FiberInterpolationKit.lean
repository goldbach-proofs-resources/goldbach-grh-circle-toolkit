import GoldbachCircleToolkit.BoundedInterpolationKit
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Multivariate interpolation on a set of positive product measure

Independent reformulation of the fiber argument in OpenAI, *Arithmetic tensor
geometry* (December 2026), Lemma 16.6, p. 82. Apply one-variable interpolation
on a different fiber above each base point. The full set need not contain a
Cartesian grid. We use separate degree and mass budgets for each coordinate.
-/

namespace GoldbachCircleToolkit.FiberInterpolation

open Finset MeasureTheory Metric
open scoped ENNReal

/-- If the budget `u + v` is exceeded, the fibers of relative mass greater than
`u` occupy more than the fraction `v` of the base. Independent quantitative
form of the Fubini step in *Arithmetic tensor geometry*, Lemma 16.6, p. 82. -/
theorem lt_measure_large_fibers {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {A : Set (α × β)}
    {u v : ℝ≥0∞} (hA : MeasurableSet A)
    (h : (u + v) * (μ Set.univ * ν Set.univ) < μ.prod ν A) :
    v * ν Set.univ < ν {y | u * μ Set.univ < μ {x | (x, y) ∈ A}} := by
  let T := {y | u * μ Set.univ < μ {x | (x, y) ∈ A}}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_measure_prodMk_right hA)
  by_contra! hbad
  refine h.not_ge ?_
  rw [Measure.prod_apply_symm hA]
  calc
    _ ≤ ∫⁻ y, u * μ Set.univ + T.indicator (fun _ => μ Set.univ) y ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hy : y ∈ T
      · rw [Set.indicator_of_mem hy]
        exact (measure_mono (Set.subset_univ _)).trans le_add_self
      · rw [Set.indicator_of_notMem hy, add_zero]
        exact le_of_not_gt hy
    _ = u * μ Set.univ * ν Set.univ + μ Set.univ * ν T := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hT]
    _ ≤ u * μ Set.univ * ν Set.univ + μ Set.univ * (v * ν Set.univ) := by
      gcongr
    _ = _ := by rw [add_mul, mul_assoc, mul_left_comm (μ Set.univ)]

variable {𝕜 : Type*} [MeasurableSpace 𝕜]

private theorem split_measure {n : ℕ} (μ : Fin (n + 1) → Measure 𝕜)
    [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun z : 𝕜 × (Fin n → 𝕜) => (Fin.cons z.1 z.2 : Fin (n + 1) → 𝕜))
      ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_zero_apply] at h
  convert h using 1
  funext z
  exact (Fin.insertNth_zero' z.1 z.2).symm

variable [NormedField 𝕜]

/-- Recover all coefficients from a common set of points using coordinate-wise
degree limits `d`. A ball of radius `δ i` costs at most the fraction `V i` of
measure `μ i`. The total budget is additive across coordinates, while the
coefficient bounds multiply. Independent extension of the proof of Lemma 16.6
in *Arithmetic tensor geometry*, p. 82, using Gautschi (1962), Theorem 1, p. 119. -/
theorem exists_coeff_recovery_pi {n : ℕ} (μ : Fin n → Measure 𝕜) [∀ i, SigmaFinite (μ i)]
    (d : Fin n → ℕ) {R δ : Fin n → ℝ} {V : Fin n → ℝ≥0∞} {E : Set (Fin n → 𝕜)}
    (hE : MeasurableSet E) (hR : ∀ z ∈ E, ∀ i, ‖z i‖ ≤ R i)
    (hδ : ∀ i, 0 < δ i)
    (hball : ∀ i x, μ i (closedBall x (δ i)) ≤ V i * μ i Set.univ)
    (hmass : (∑ i, (d i : ℝ≥0∞) * V i) * Measure.pi μ Set.univ < Measure.pi μ E) :
    ∃ (s : Finset (Fin n → 𝕜)) (a : (Fin n → 𝕜) → (Fin n →₀ ℕ) → 𝕜),
      ↑s ⊆ E ∧ #s = ∏ i, (d i + 1) ∧
      (∀ z ∈ s, ∀ k, ‖a z k‖ ≤ ∏ i, ((1 + R i) / δ i) ^ d i) ∧
      ∀ p : MvPolynomial (Fin n) 𝕜, (∀ i, p.degreeOf i ≤ d i) → ∀ k,
        p.coeff k = ∑ z ∈ s, MvPolynomial.eval z p * a z k := by
  classical
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt hmass).ne'
    rw [Subsingleton.elim x 0] at hx
    refine ⟨{0}, fun _ _ => 1, by simpa only [coe_singleton, Set.singleton_subset_iff] using hx,
      by simp, by simp, ?_⟩
    intro p _ k
    have hk : k = 0 := by ext i; exact Fin.elim0 i
    rw [hk, sum_singleton, mul_one, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  | succ n ih =>
    let ν := Measure.pi (fun i : Fin n => μ i.succ)
    let A : Set (𝕜 × (Fin n → 𝕜)) :=
      (fun z => (Fin.cons z.1 z.2 : Fin (n + 1) → 𝕜)) ⁻¹' E
    have hA : MeasurableSet A := hE.preimage (split_measure μ).measurable
    let u : ℝ≥0∞ := d 0 * V 0
    let v := ∑ i : Fin n, (d i.succ : ℝ≥0∞) * V i.succ
    have hgt : (u + v) * (μ 0 Set.univ * ν Set.univ) < (μ 0).prod ν A := by
      dsimp only [u, v, ν, A]
      rw [(split_measure μ).measure_preimage hE.nullMeasurableSet, Measure.pi_univ]
      rwa [Measure.pi_univ, Fin.prod_univ_succ, Fin.sum_univ_succ] at hmass
    -- A base point is usable if its first-coordinate fiber has enough mass.
    let T := {y | u * μ 0 Set.univ < μ 0 {x | (x, y) ∈ A}}
    have hT : MeasurableSet T :=
      measurableSet_lt measurable_const (measurable_measure_prodMk_right hA)
    have hRT (y) (hy : y ∈ T) (i : Fin n) : ‖y i‖ ≤ R i.succ := by
      obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt hy).ne'
      simpa only [Fin.cons_succ] using hR (Fin.cons x y) hx i.succ
    obtain ⟨s, a, hs, hc, ha, hp⟩ := ih (fun i => μ i.succ) (fun i => d i.succ)
      (V := fun i => V i.succ) hT hRT (fun i => hδ i.succ) (fun i => hball i.succ)
      (lt_measure_large_fibers hA hgt)
    have hstep (y) (hy : y ∈ s) := by
      have hsub : {x | (x, y) ∈ A} ⊆ closedBall (0 : 𝕜) (R 0) := by
        intro x hx
        simpa only [mem_closedBall, dist_zero_right, Fin.cons_zero] using hR (Fin.cons x y) hx 0
      have hv : (d 0 : ℝ≥0∞) * (V 0 * μ 0 Set.univ) < μ 0 {x | (x, y) ∈ A} := by
        rw [← mul_assoc]
        exact hs hy
      exact BoundedInterpolation.exists_bounded_coeff_recovery hsub (hδ 0)
        (fun x _ => hball 0 x) hv
    choose! t b ht using hstep
    -- The fiber nodes can vary with the base point. Mapping the dependent sum
    -- injectively keeps both the exact cardinality and the finite sum formula.
    let e : (Σ _ : (Fin n → 𝕜), 𝕜) ↪ (Fin (n + 1) → 𝕜) :=
      ⟨fun z => Fin.cons z.2 z.1, by
        rintro ⟨y, x⟩ ⟨w, u⟩ he
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp he
        rfl⟩
    let c (z : Fin (n + 1) → 𝕜) (k : Fin (n + 1) →₀ ℕ) :=
      b (Fin.tail z) (z 0) (k 0) * a (Fin.tail z) k.tail
    refine ⟨(s.sigma t).map e, c, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨⟨y, x⟩, hyx, rfl⟩ := mem_map.mp hz
      obtain ⟨hy, hx⟩ := mem_sigma.mp hyx
      exact (ht y hy).1 hx
    · rw [card_map, card_sigma, Fin.prod_univ_succ]
      rw [sum_congr rfl (fun y hy => (ht y hy).2.1), sum_const, smul_eq_mul, hc, mul_comm]
    · intro z hz k
      obtain ⟨⟨y, x⟩, hyx, rfl⟩ := mem_map.mp hz
      obtain ⟨hy, hx⟩ := mem_sigma.mp hyx
      change ‖b y x (k 0) * a y k.tail‖ ≤ _
      rw [norm_mul, Fin.prod_univ_succ]
      have hb := (ht y hy).2.2.2.1 x hx (k 0)
      exact mul_le_mul hb (ha y hy k.tail) (norm_nonneg _) ((norm_nonneg _).trans hb)
    · intro p hd k
      -- First recover a coefficient polynomial on the base, then use the
      -- one-dimensional formulas for its values at the selected base points.
      let q := MvPolynomial.finSuccEquiv 𝕜 n p
      have hq (i) : (q.coeff (k 0)).degreeOf i ≤ d i.succ :=
        (MvPolynomial.degreeOf_coeff_finSuccEquiv p i (k 0)).trans (hd i.succ)
      have heq := hp (q.coeff (k 0)) hq k.tail
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail] at heq
      rw [heq, sum_map, sum_sigma]
      refine sum_congr rfl fun y hy => ?_
      have hdeg : (q.map (MvPolynomial.eval y)).natDegree ≤ d 0 := by
        refine Polynomial.natDegree_map_le.trans ?_
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact hd 0
      have hf := (ht y hy).2.2.2.2 (q.map (MvPolynomial.eval y)) hdeg (k 0)
      rw [MvPolynomial.coeff_eval_eq_eval_coeff] at hf
      rw [hf, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      change _ = MvPolynomial.eval (Fin.cons x y) p * (b y x (k 0) * a y k.tail)
      rw [MvPolynomial.eval_eq_eval_mv_eval', mul_assoc]

/-- A measurable subset of relative volume at least `θ > 0` in a complex polydisc
supports exact coefficient recovery. The same points and multipliers work for
all polynomials of total degree at most `D`. Independent explicit bound for
*Arithmetic tensor geometry*, Lemma 16.6, p. 82, including dimension zero. -/
theorem exists_coeff_recovery_polydisc {n : ℕ} (D : ℕ) (c : Fin n → ℂ) (r : Fin n → ℝ)
    {E : Set (Fin n → ℂ)} {θ : ℝ} (hr : ∀ i, 0 < r i) (hθ : 0 < θ)
    (hE : NullMeasurableSet E volume)
    (hsub : E ⊆ Set.univ.pi (fun i => closedBall (c i) (r i)))
    (hvol : ENNReal.ofReal θ * volume (Set.univ.pi (fun i => closedBall (c i) (r i))) ≤
      volume E) :
    ∃ (s : Finset (Fin n → ℂ)) (a : (Fin n → ℂ) → (Fin n →₀ ℕ) → ℂ),
      ↑s ⊆ E ∧ #s = (D + 1) ^ n ∧
      (∀ z ∈ s, ∀ k, ‖a z k‖ ≤
        ∏ i, ((1 + (‖c i‖ + r i)) / (r i * √(θ / (n * D + 1)))) ^ D) ∧
      ∀ p : MvPolynomial (Fin n) ℂ, p.totalDegree ≤ D → ∀ k,
        p.coeff k = ∑ z ∈ s, MvPolynomial.eval z p * a z k := by
  let P := Set.univ.pi (fun i => closedBall (c i) (r i))
  let μ := fun i => volume.restrict (closedBall (c i) (r i))
  let t := θ / (n * D + 1)
  let δ (i) := r i * √t
  have ht : 0 < t := by unfold t; positivity
  have hδ (i) : 0 < δ i := mul_pos (hr i) (Real.sqrt_pos_of_pos ht)
  have hball (i) (x : ℂ) :
      μ i (closedBall x (δ i)) ≤ ENNReal.ofReal t * μ i Set.univ := by
    refine (Measure.restrict_le_self (closedBall x (δ i))).trans ?_
    dsimp only [μ, δ]
    rw [Measure.restrict_apply_univ, Complex.volume_closedBall, Complex.volume_closedBall,
      ENNReal.ofReal_mul (hr i).le, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
      Real.sq_sqrt ht.le, mul_assoc, mul_left_comm]
  have hpi : Measure.pi μ = (volume : Measure (Fin n → ℂ)).restrict P := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hpos : volume P ≠ 0 := by
    rw [volume_pi, Measure.pi_pi]
    exact prod_ne_zero_iff.mpr fun i _ => (measure_closedBall_pos volume (c i) (hr i)).ne'
  have hfin : volume P ≠ ∞ :=
    (isCompact_univ_pi (fun i => isCompact_closedBall (c i) (r i))).measure_lt_top.ne
  have hfrac : (∑ _ : Fin n, (D : ℝ≥0∞) * ENNReal.ofReal t) < ENNReal.ofReal θ := by
    have hlt : (n : ℝ) * D * t < θ := by
      calc
        _ < ((n : ℝ) * D + 1) * t := mul_lt_mul_of_pos_right (lt_add_one _) ht
        _ = θ := mul_div_cancel₀ _ (by positivity)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    simpa only [ENNReal.ofReal_mul (show 0 ≤ (n : ℝ) * D by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      (ENNReal.ofReal_lt_ofReal_iff hθ).mpr hlt
  -- Use a measurable subset so that every chosen sample really belongs to E.
  obtain ⟨F, hFE, hF, hmeas⟩ := hE.exists_measurable_subset_ae_eq
  have hmass : (∑ _ : Fin n, (D : ℝ≥0∞) * ENNReal.ofReal t) * Measure.pi μ Set.univ <
      Measure.pi μ F := by
    rw [hpi, Measure.restrict_apply_univ, Measure.restrict_apply hF,
      Set.inter_eq_self_of_subset_left (hFE.trans hsub), measure_congr hmeas]
    exact (ENNReal.mul_lt_mul_left hpos hfin hfrac).trans_le hvol
  have hR (z) (hz : z ∈ F) (i) : ‖z i‖ ≤ ‖c i‖ + r i := by
    have hzi := mem_closedBall.mp (Set.mem_univ_pi.mp (hsub (hFE hz)) i)
    rw [dist_eq_norm] at hzi
    exact (norm_le_insert' _ _).trans (add_le_add le_rfl hzi)
  obtain ⟨s, a, hs, hc, ha, hp⟩ := exists_coeff_recovery_pi μ (fun _ => D)
    (V := fun _ => ENNReal.ofReal t) hF hR hδ hball hmass
  refine ⟨s, a, hs.trans hFE, by simpa using hc, ha, ?_⟩
  exact fun p h => hp p (fun i => (p.degreeOf_le_totalDegree i).trans h)

end GoldbachCircleToolkit.FiberInterpolation
