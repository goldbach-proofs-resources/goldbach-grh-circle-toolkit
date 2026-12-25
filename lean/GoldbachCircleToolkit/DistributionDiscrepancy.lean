import Mathlib

/-!
# Integrating functions of bounded variation from cumulative counts

Compare two finite measures on a compact real interval using their masses
on closed lower rays. The error is total variation times the discrepancy,
plus an endpoint term proportional to the difference of total masses.
The endpoint term vanishes for measures of equal mass. The product version
replaces one coordinate at a time, so separate variation estimates suffice.

Adapted by @allezgavin with OpenAI Codex from the author's Cumulative.lean
in CGandGameEngineLearner/goldbach-proofs at 8539acdd5242fba985133def60b8c476862336a8.
The original contribution is licensed under Apache-2.0 and has no separate
file-level notice. This version changes the decomposition and product bounds.
See the attribution note for the source link and scope of reuse.
-/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace GoldbachCircleToolkit.DistributionDiscrepancy

section LowerSets

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {δ M : ℝ} {g : ℝ → ℝ}

private lemma ray_limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ} {s : Set ℝ}
    (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hm : Tendsto (fun i => μ (Iic (u i))) l (𝓝 (μ s)))
    (hn : Tendsto (fun i => ν (Iic (u i))) l (𝓝 (ν s))) :
    |μ.real s - ν.real s| ≤ δ := by
  have hm' : Tendsto (fun i => μ.real (Iic (u i))) l (𝓝 (μ.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ s)).comp hm
  have hn' : Tendsto (fun i => ν.real (Iic (u i))) l (𝓝 (ν.real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν s)).comp hn
  exact le_of_tendsto (hm'.sub hn').abs (Eventually.of_forall fun i => hcdf (u i))

/-- Control all lower sets, including open rays and the whole line. -/
theorem lower {s : Set ℝ} (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hs : IsLowerSet s) : |μ.real s - ν.real s| ≤ δ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using (abs_nonneg _).trans (hcdf 0)
  by_cases hb : BddAbove s
  · by_cases hm : sSup s ∈ s
    · have eq : s = Iic (sSup s) :=
        Set.ext fun _ => ⟨fun h => le_csSup hb h, fun h => hs h hm⟩
      rw [eq]
      exact hcdf _
    · have eq : s = Iio (sSup s) := by
        ext x
        constructor
        · intro hx
          exact (le_csSup hb hx).lt_of_ne (ne_of_mem_of_not_mem hx hm)
        · intro hx
          obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hne (show x < sSup s from hx)
          exact hs hxy.le hy
      obtain ⟨u,hu,hl,ht⟩ := exists_seq_strictMono_tendsto (sSup s)
      have heq := eq.trans (iUnion_Iic_eq_Iio_of_lt_of_tendsto hl ht).symm
      rw [heq]
      have hinc : Monotone (fun n => Iic (u n)) := monotone_Iic.comp hu.monotone
      exact ray_limit (u := u) (l := atTop) hcdf (tendsto_measure_iUnion_atTop hinc)
        (tendsto_measure_iUnion_atTop hinc)
  · have eq : s = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp hb x
      exact hs hxy.le hy
    rw [eq]
    exact ray_limit (u := id) (l := atTop) hcdf (tendsto_measure_Iic_atTop μ)
      (tendsto_measure_Iic_atTop ν)

private lemma integrable_antitone (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Antitone g)
    (hb : ∀ x, g x ∈ Icc 0 M) : Integrable g μ := by
  refine (integrable_const M).mono' hg.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2

private lemma layer_int (μ : Measure ℝ) [IsFiniteMeasure μ] (g : ℝ → ℝ) (M : ℝ) :
    IntegrableOn (fun t => μ.real {x | t ≤ g x}) (Ioc 0 M) := by
  have ha : Antitone (fun t => μ.real {x | t ≤ g x}) :=
    fun _ _ h => measureReal_mono fun _ hx => le_trans h hx
  refine (integrable_const (μ.real univ)).mono' ha.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _)

/-- Comparison for a bounded, nonnegative, decreasing test function. -/
theorem antitone_bound (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hg : Antitone g) (hb : ∀ x, g x ∈ Icc 0 M) :
    |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)| ≤ M * δ := by
  have eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      (∫ x, g x ∂ρ) = ∫ t in Ioc 0 M, ρ.real {x | t ≤ g x} :=
    (integrable_antitone ρ hg hb).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun x => (hb x).1) (Eventually.of_forall fun x => (hb x).2)
  rw [eq μ, eq ν, ← integral_sub (layer_int μ g M) (layer_int ν g M), ← Real.norm_eq_abs]
  have hn : 0 ≤ M := (hb 0).1.trans (hb 0).2
  refine le_trans (norm_setIntegral_le_of_norm_le_const (C := δ)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) ?_) ?_
  · intro t _
    rw [Real.norm_eq_abs]
    exact lower hcdf (fun _ _ hxy hx => le_trans hx (hg hxy))
  · rw [Real.volume_real_Ioc, sub_zero, max_eq_left hn, mul_comm]


end LowerSets

section Variation

variable {l h : ℝ} {f : ℝ → ℝ}

private def tail (f : ℝ → ℝ) (l h x : ℝ) : ℝ :=
  (eVariationOn f (Icc l h ∩ Icc x h)).toReal

private lemma tail_gap (hv : BoundedVariationOn f (Icc l h))
    {x y : ℝ} (hx : x ∈ Icc l h) (hy : y ∈ Icc l h) (hxy : x ≤ y) :
    |f x - f y| + tail f l h y ≤ tail f l h x := by
  have ha : BoundedVariationOn f (Icc l h ∩ Icc x y) := hv.mono inter_subset_left
  have hb : BoundedVariationOn f (Icc l h ∩ Icc y h) := hv.mono inter_subset_left
  have hd := ha.dist_le (show x ∈ _ from ⟨hx, le_rfl, hxy⟩)
    (show y ∈ _ from ⟨hy, hxy, le_rfl⟩)
  rw [Real.dist_eq] at hd
  unfold tail
  rw [← eVariationOn.Icc_add_Icc f hxy hy.2 hy, ENNReal.toReal_add ha hb]
  exact add_le_add_left hd _

/-- A Jordan decomposition anchored at the right endpoint. The two nonnegative
antitone functions together have height at most the full variation. -/
theorem split_variation (hlh : l ≤ h) (hv : BoundedVariationOn f (Icc l h)) :
    ∃ g k : ℝ → ℝ, Antitone g ∧ Antitone k ∧
      (∀ x, g x ∈ Icc 0 (g l)) ∧ (∀ x, k x ∈ Icc 0 (k l)) ∧
      g l + k l ≤ (eVariationOn f (Icc l h)).toReal ∧
      ∀ x ∈ Icc l h, f x = f h + (g x - k x) := by
  let w (x : ℝ) := min h (max l x)
  have wm : Monotone w := fun _ _ hxy => min_le_min le_rfl (max_le_max le_rfl hxy)
  have hw (x : ℝ) : w x ∈ Icc l h :=
    ⟨le_min hlh (le_max_left ..), min_le_left ..⟩
  have we {x : ℝ} (hx : x ∈ Icc l h) : w x = x :=
    (min_eq_right (max_le hlh hx.2)).trans (max_eq_right hx.1)
  let v (x : ℝ) := tail f l h (w x)
  let g (x : ℝ) := (v x + (f (w x) - f h)) / 2
  let k (x : ℝ) := (v x - (f (w x) - f h)) / 2
  have gap {x y} (hxy : x ≤ y) : |f (w x) - f (w y)| + v y ≤ v x :=
    tail_gap hv (hw x) (hw y) (wm hxy)
  have hg : Antitone g := by
    intro x y hxy
    unfold g
    linarith only [gap hxy, neg_le_abs (f (w x) - f (w y))]
  have hk : Antitone k := by
    intro x y hxy
    unfold k
    linarith only [gap hxy, le_abs_self (f (w x) - f (w y))]
  have eg (x) : g (w x) = g x := by simp only [g,v,we (hw x)]
  have ek (x) : k (w x) = k x := by simp only [k,v,we (hw x)]
  have eh : w h = h := we (right_mem_Icc.mpr hlh)
  have gh : 0 ≤ g h := by
    rw [show g h = (v h + (f (w h) - f h)) / 2 from rfl,eh,sub_self,add_zero]
    exact div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have kh : 0 ≤ k h := by
    rw [show k h = (v h - (f (w h) - f h)) / 2 from rfl,eh,sub_self,sub_zero]
    exact div_nonneg ENNReal.toReal_nonneg (by norm_num)
  refine ⟨g,k,hg,hk,fun x => ?_,fun x => ?_,?_,fun x hx => ?_⟩
  · rw [← eg x]
    exact ⟨gh.trans (hg (hw x).2),hg (hw x).1⟩
  · rw [← ek x]
    exact ⟨kh.trans (hk (hw x).2),hk (hw x).1⟩
  · have he : g l + k l = v l := by unfold g k; ring
    rw [he]
    exact ENNReal.toReal_mono hv (eVariationOn.mono f inter_subset_left)
  · unfold g k
    rw [we hx]
    ring

/-- The variation term and the mass defect are priced separately. Only
almost-everywhere support on the interval is needed. -/
theorem integral_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hlh : l ≤ h)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc l h) (hν : ∀ᵐ x ∂ν, x ∈ Icc l h)
    (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hv : BoundedVariationOn f (Icc l h)) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤
      |f h| * |μ.real univ - ν.real univ| + (eVariationOn f (Icc l h)).toReal * δ := by
  obtain ⟨g,k,hg,hk,bg,bk,hgk,he⟩ := split_variation hlh hv
  have ev (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc l h) :
      (∫ x, f x ∂ρ) = f h * ρ.real univ + ((∫ x, g x ∂ρ) - ∫ x, k x ∂ρ) := by
    have ig := integrable_antitone ρ hg bg
    have ik := integrable_antitone ρ hk bk
    have igk : Integrable (fun x => g x - k x) ρ := ig.sub ik
    rw [integral_congr_ae (hρ.mono fun x hx => he x hx),
      integral_add (integrable_const (f h)) igk, integral_sub ig ik, integral_const,
      smul_eq_mul, mul_comm]
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hcdf 0)
  rw [ev μ hμ,ev ν hν,add_sub_add_comm,← mul_sub,sub_sub_sub_comm]
  refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
  refine (abs_sub _ _).trans ((add_le_add (antitone_bound hcdf hg bg)
    (antitone_bound hcdf hk bk)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hgk hd

/-- For equal masses, additive constants in the integrand have no cost. -/
theorem integral_bound_of_mass_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hlh : l ≤ h)
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc l h) (hν : ∀ᵐ x ∂ν, x ∈ Icc l h)
    (hm : μ.real univ = ν.real univ)
    (hcdf : ∀ x : ℝ, |μ.real (Iic x) - ν.real (Iic x)| ≤ δ)
    (hv : BoundedVariationOn f (Icc l h)) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ (eVariationOn f (Icc l h)).toReal * δ := by
  simpa only [hm,sub_self,abs_zero,mul_zero,zero_add] using integral_bound hlh hμ hν hcdf hv

end Variation

section Products

open scoped ENNReal

/-- Membership in the coordinate box, including the endpoints. -/
abbrev Box {n : ℕ} (l h : ℝ) (u : Fin n → ℝ) : Prop := ∀ j, u j ∈ Set.Icc l h

private lemma box_pi {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {l h : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) :
    ∀ᵐ u ∂Measure.pi μ, Box l h u := by
  rw [show Box (n:=n) l h = (fun u => ∀ j, u j ∈ Set.Icc l h) from rfl, ae_all_iff]
  exact fun j => (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (hs j)

private lemma box_int {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {l h B : ℝ}
    (hs : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) {f : (Fin n → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B) :
    Integrable f (Measure.pi μ) := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable ?_
  filter_upwards [box_pi μ hs] with u hu
  rw [Real.norm_eq_abs]
  exact hb u hu

private lemma box_tot {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] {M : Fin n → ℝ}
    (hs : ∀ j, (μ j).real Set.univ ≤ M j) :
    (Measure.pi μ).real Set.univ ≤ ∏ j, M j := by
  rw [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) (fun j _ => hs j)

private def put {n : ℕ} (j : Fin (n+1)) (y : Fin n → ℝ) (x : ℝ) : Fin (n+1) → ℝ :=
  j.insertNth (α := fun _ => ℝ) x y

private lemma box_put {n : ℕ} (j : Fin (n+1)) {y : Fin n → ℝ} {l h x : ℝ}
    (hy : Box l h y) (hx : x ∈ Set.Icc l h) : Box l h (put j y x) := by
  unfold Box put
  rw [j.forall_iff_succAbove]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨hx,hy⟩

private lemma slice_int {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (j : Fin (n+1)) {f : (Fin (n+1) → ℝ) → ℝ} (hf : Integrable f (Measure.pi μ)) :
    (∫ u, f u ∂Measure.pi μ) =
      ∫ y, ∫ x, f (put j y x) ∂(μ j) ∂Measure.pi (fun i => μ (j.succAbove i)) ∧
    Integrable (fun y => ∫ x, f (put j y x) ∂(μ j)) (Measure.pi (fun i => μ (j.succAbove i))) := by
  have hp := (measurePreserving_piFinSuccAbove μ j).symm
  have hi := hp.integrable_comp_of_integrable hf
  constructor
  · rw [← hp.integral_comp' f]
    exact integral_prod_symm _ hi
  · exact hi.integral_prod_right

private lemma step_tensor {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    {l h B D : ℝ} {M : Fin (n+1) → ℝ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Set.Icc l h)
    (hm : ∀ j, (μ j).real Set.univ ≤ M j) (hd : 0 ≤ D)
    (j : Fin (n+1)) (same : ∀ t, t ≠ j → ν t = μ t)
    (hs : ∀ y, Box l h y →
      |(∫ x, f (put j y x) ∂(μ j)) - (∫ x, f (put j y x) ∂(ν j))| ≤ D) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤ (∏ i, M (j.succAbove i)) * D := by
  have e : (fun i => ν (j.succAbove i)) = fun i => μ (j.succAbove i) :=
    funext fun i => same _ (j.succAbove_ne i)
  obtain ⟨a,ai⟩ := slice_int μ j (box_int μ hμ hf hb)
  obtain ⟨b,bi⟩ := slice_int ν j (box_int ν hν hf hb)
  rw [e] at b bi
  rw [a,b,← integral_sub ai bi]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (ai.sub bi).abs
    (integrable_const D) ?_).trans ?_)
  · filter_upwards [box_pi (fun i => μ (j.succAbove i)) (fun i => hμ _)] with y hy
    exact hs y hy
  · rw [integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (box_tot _ (fun i => hm (j.succAbove i))) hd

private lemma tensor {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    {l h B : ℝ} {D M : Fin (n+1) → ℝ} {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Set.Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Set.Icc l h)
    (hm : ∀ j, (μ j).real Set.univ ≤ M j) (hm' : ∀ j, (ν j).real Set.univ ≤ M j)
    (hd : ∀ j, 0 ≤ D j)
    (hs : ∀ j y, Box l h y →
      |(∫ x, f (put j y x) ∂(μ j)) - (∫ x, f (put j y x) ∂(ν j))| ≤ D j) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤ ∑ j, (∏ i, M (j.succAbove i)) * D j := by
  let mix := fun (s : Finset (Fin (n+1))) j => if j ∈ s then ν j else μ j
  have fin (s : Finset (Fin (n+1))) (j) : IsFiniteMeasure (mix s j) := by
    simp only [mix]; split <;> infer_instance
  have bs (s : Finset (Fin (n+1))) (j) : ∀ᵐ x ∂(mix s j), x ∈ Set.Icc l h := by
    simp only [mix]; split
    · apply hν
    · apply hμ
  have bm (s : Finset (Fin (n+1))) (j) : (mix s j).real Set.univ ≤ M j := by
    simp only [mix]; split
    · apply hm'
    · apply hm
  have aux (s : Finset (Fin (n+1))) :
      |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi (mix s))| ≤ ∑ j ∈ s, (∏ i, M (j.succAbove i)) * D j := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,add_comm ((∏ i, M (j.succAbove i)) * D j)]
      refine (abs_sub_le _ (∫ u, f u ∂Measure.pi (mix s)) _).trans (add_le_add ih ?_)
      apply step_tensor hf hb (bs _) (bs _) (bm s) (hd j) j
      · intro t ht
        simp [mix,ht]
      · simpa [mix,hj] using hs j
  simpa [mix] using aux Finset.univ

variable {n : ℕ} {μ ν : Fin (n+1) → Measure ℝ}
  {l h B : ℝ} {V δ M : Fin (n+1) → ℝ} {f : (Fin (n+1) → ℝ) → ℝ}

/-- Each coordinate has its own upper bounds on mass, variation and discrepancy.
The product multiplying a coordinate's error omits that coordinate. There is
no mixed variation hypothesis, and a zero mass is permitted. -/
theorem product_bound [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    (hl : l ≤ h) (hf : Measurable f) (hb : ∀ u, Box l h u → |f u| ≤ B)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Icc l h)
    (hm : ∀ j, (μ j).real univ ≤ M j) (hm' : ∀ j, (ν j).real univ ≤ M j)
    (hc : ∀ j v, |(μ j).real (Iic v) - (ν j).real (Iic v)| ≤ δ j)
    (hv : ∀ j u, Box l h u →
      BoundedVariationOn (fun x => f (Function.update u j x)) (Icc l h) ∧
      (eVariationOn (fun x => f (Function.update u j x)) (Icc l h)).toReal ≤ V j) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤
      ∑ j, (∏ i, M (j.succAbove i)) *
        (B * |(μ j).real univ - (ν j).real univ| + V j * δ j) := by
  have ho : Box (n:=n+1) l h (fun _ => l) := fun _ => left_mem_Icc.mpr hl
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb _ ho)
  have hd (j) : 0 ≤ δ j := (abs_nonneg _).trans (hc j 0)
  refine tensor hf hb hμ hν hm hm' (fun j => ?_) ?_
  · have hV : 0 ≤ V j := ENNReal.toReal_nonneg.trans (hv j _ ho).2
    exact add_nonneg (mul_nonneg hB (abs_nonneg _)) (mul_nonneg hV (hd j))
  intro j y hy
  have hvar := hv j _ (box_put j hy (right_mem_Icc.mpr hl))
  simp only [put,Fin.update_insertNth] at hvar
  exact (integral_bound (f := fun x => f (put j y x)) hl (hμ j) (hν j) (hc j)
    hvar.1).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hb _ (box_put j hy (right_mem_Icc.mpr hl))) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hvar.2 (hd j)))

/-- Separate variation bounds give a uniform estimate from the lower corner. -/
theorem corner_bound
    (hl : l ≤ h)
    (hv : ∀ j u, Box l h u →
      BoundedVariationOn (fun x => f (Function.update u j x)) (Icc l h) ∧
      (eVariationOn (fun x => f (Function.update u j x)) (Icc l h)).toReal ≤ V j)
    (u : Fin (n+1) → ℝ) (hu : Box l h u) :
    |f u| ≤ |f (fun _ => l)| + ∑ j, V j := by
  let point := fun (s : Finset (Fin (n+1))) j => if j ∈ s then u j else l
  have inside (s) : Box l h (point s) := by
    intro j
    unfold point
    split
    · exact hu j
    · exact left_mem_Icc.mpr hl
  have aux (s : Finset (Fin (n+1))) :
      |f (point s)| ≤ |f (fun _ => l)| + ∑ j ∈ s, V j := by
    induction s using Finset.induction_on with
    | empty => simp [point]
    | @insert j s hj ih =>
      have he : Function.update (point s) j (u j) = point (insert j s) := by
        funext t
        by_cases ht : t = j
        · simp [ht,point]
        · simp [point,ht]
      obtain ⟨h₁,h₂⟩ := hv j _ (inside s)
      have hstep := (h₁.dist_le (hu j) (inside s j)).trans h₂
      rw [Real.dist_eq,he,Function.update_eq_self] at hstep
      rw [Finset.sum_insert hj,add_comm (V j),← add_assoc]
      have h := abs_sub_abs_le_abs_sub (f (point (insert j s))) (f (point s))
      linarith only [h,hstep,ih]
  simpa [point] using aux Finset.univ

/-- For products of probability measures, sum the marginal costs.
There is no separate magnitude hypothesis on the test function. -/
theorem probability_bound [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    (hl : l ≤ h) (hf : Measurable f)
    (hμ : ∀ j, ∀ᵐ x ∂(μ j), x ∈ Icc l h) (hν : ∀ j, ∀ᵐ x ∂(ν j), x ∈ Icc l h)
    (hc : ∀ j v, |(μ j).real (Iic v) - (ν j).real (Iic v)| ≤ δ j)
    (hv : ∀ j u, Box l h u →
      BoundedVariationOn (fun x => f (Function.update u j x)) (Icc l h) ∧
      (eVariationOn (fun x => f (Function.update u j x)) (Icc l h)).toReal ≤ V j) :
    |(∫ u, f u ∂Measure.pi μ) - (∫ u, f u ∂Measure.pi ν)| ≤ ∑ j, V j * δ j := by
  simpa using product_bound (M := fun _ => 1) hl hf (corner_bound hl hv) hμ hν
    (fun _ => by simp) (fun _ => by simp) hc hv

end Products

end GoldbachCircleToolkit.DistributionDiscrepancy
end
