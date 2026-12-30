/-
Regularize locally constant functions with multiplicative tails by subtracting a dilated copy.
Main results include TailIntegral.HasTail, TailIntegral.regularized, TailIntegral.regularized_compact, TailIntegral.regularized_scale, TailIntegral.regularized_shift, TailIntegral.regularized_independent.
Original formalization by ZanyDReam with OpenAI Codex. Apache-2.0.
-/
import GoldbachCircleToolkit.HaarDilationKit
import GoldbachCircleToolkit.CompactOpenAverageKit
import Mathlib.Tactic.Ring

/-!
# Integrating locally constant functions with a multiplicative tail

For a function equal to a multiple of a character off a compact set, subtract
a rescaled copy to cancel the entire tail. The resulting compactly supported
integral defines a regularization when the two scaling factors differ.
The result agrees with Haar integration on test functions, is independent
of the admissible scale, and is invariant under translation.
-/

noncomputable section
namespace GoldbachCircleToolkit.TailIntegral
open MeasureTheory Filter Topology ValuativeRel HaarDilation
open scoped Pointwise

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {γ F G : K → ℂ} {a b : K}

/-- Off a compact set the function is a constant multiple of the prescribed tail. -/
def HasTail (γ F : K → ℂ) : Prop :=
  IsLocallyConstant F ∧ ∃ c : ℂ, ∀ᶠ x in cocompact K, F x = c * γ x

/-- A multiplicative character on nonzero scalars, trivial near one.
The value at zero is unrestricted. -/
structure TailCharacter (γ : K → ℂ) : Prop where
  mul : ∀ a b : K, a ≠ 0 → b ≠ 0 → γ (a*b) = γ a * γ b
  lc : ∀ᶠ x in 𝓝 (1 : K), γ x = 1

/-- Inversion sends points escaping every compact set to zero. -/
theorem tail_inv_zero (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Tendsto (fun x : K => x⁻¹) (cocompact K) (𝓝 0) := by
  apply (IsValuativeTopology.hasBasis_nhds_zero K).tendsto_right_iff.mpr
  intro r _
  have ht := IsNonarchimedeanLocalField.isCompact_closedBall K (r.val)⁻¹
  filter_upwards [ht.compl_mem_cocompact] with x hx
  have hx' : (r.val)⁻¹ < valuation K x := lt_of_not_ge hx
  change valuation K x⁻¹ < r.val
  rw [map_inv₀]
  exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr (Units.zero_lt r)) hx') (Units.zero_lt r)).mpr hx'

private theorem tail_ne_zero (K : Type*) [Field K] [TopologicalSpace K] :
    ∀ᶠ x in cocompact K, x ≠ 0 :=
  (isCompact_singleton (x := (0 : K))).compl_mem_cocompact

private theorem tail_mul (ha : a ≠ 0) : Tendsto (fun x => a*x) (cocompact K) (cocompact K) :=
  (ContinuousAddEquiv.mulLeft (Units.mk0 a ha)).toHomeomorph.isClosedEmbedding.tendsto_cocompact

/-- A fixed translation preserves a character outside a compact set. -/
theorem TailCharacter.shift (hγ : TailCharacter γ) (t : K) :
    ∀ᶠ x in cocompact K, γ (x+t) = γ x := by
  have h : Tendsto (fun x : K => 1 + t*x⁻¹) (cocompact K) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : K))).add
      ((tendsto_const_nhds (x := t)).mul (tail_inv_zero K))
  filter_upwards [h.eventually hγ.lc, h.eventually (eventually_ne_nhds one_ne_zero),
      tail_ne_zero K] with x he hn hx
  rw [show x+t = (1+t*x⁻¹)*x by rw [add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one],
    hγ.mul _ _ hn hx,he,one_mul]

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem HasTail.add (hf : HasTail γ F) (hg : HasTail γ G) : HasTail γ (fun x => F x + G x) := by
  obtain ⟨hf,c,hc⟩ := hf
  obtain ⟨hg,d,hd⟩ := hg
  refine ⟨hf.add hg,c+d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  rw [hx,hy,add_mul]

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
theorem HasTail.smul (hf : HasTail γ F) (c : ℂ) : HasTail γ (fun x => c * F x) := by
  obtain ⟨hf,d,hd⟩ := hf
  refine ⟨hf.comp (c * ·),c*d,?_⟩
  filter_upwards [hd] with x hx
  rw [hx,mul_assoc]

theorem HasTail.scale (hf : HasTail γ F) (hγ : TailCharacter γ) (hb : b ≠ 0) :
    HasTail γ (fun x => F (b*x)) := by
  obtain ⟨hf,d,hd⟩ := hf
  refine ⟨hf.comp_continuous (continuous_const.mul continuous_id),d*γ b,?_⟩
  filter_upwards [(tail_mul hb).eventually hd,tail_ne_zero K] with x hx hn
  rw [hx,hγ.mul b x hb hn,mul_assoc]

theorem HasTail.shift_eq (hf : HasTail γ F) (hγ : TailCharacter γ) (t : K) :
    ∀ᶠ x in cocompact K, F (x+t) = F x := by
  obtain ⟨_,d,hd⟩ := hf
  have h : Tendsto (fun x => x+t) (cocompact K) (cocompact K) :=
    (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact
  filter_upwards [hd,h.eventually hd,hγ.shift t] with x hx hx' hγ'
  rw [hx',hx,hγ']

theorem HasTail.shift (hf : HasTail γ F) (hγ : TailCharacter γ) (t : K) :
    HasTail γ (fun x => F (x+t)) := by
  obtain ⟨c,hc⟩ := hf.2
  refine ⟨hf.1.comp_continuous (continuous_id.add continuous_const),c,?_⟩
  filter_upwards [hc,hf.shift_eq hγ t] with x hx he
  rw [he,hx]

theorem tail_compact (hf : IsLocallyConstant F) (hc : HasCompactSupport F) : HasTail γ F := by
  refine ⟨hf,0,?_⟩
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hc
  filter_upwards [hc] with x hx
  exact hx.trans (zero_mul _).symm

/-- The difference of two dilates weighted to cancel the tail has compact support. -/
theorem HasTail.compact (hf : HasTail γ F) (hγ : TailCharacter γ) (ha : a ≠ 0) :
    HasCompactSupport (fun x => F (a*x) - γ a * F x) := by
  obtain ⟨_,d,hd⟩ := hf
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
  filter_upwards [(tail_mul ha).eventually hd,hd,tail_ne_zero K] with x hx hx' hn
  change F (a*x) - γ a * F x = 0
  rw [hx,hx',hγ.mul a x ha hn,mul_left_comm,sub_self]

variable [MeasurableSpace K] [BorelSpace K]

/-- The quotient at scale `a`. The extension and independence theorems below
specify when it is admissible to divide by the difference of the two factors. -/
def regularized (μ : Measure K) (γ : K → ℂ) (a : K) (F : K → ℂ) : ℂ :=
  (∫ x, F (a*x) - γ a * F x ∂μ) / (((modulus K a : ℝ) : ℂ)⁻¹ - γ a)

variable (μ : Measure K) [μ.IsAddHaarMeasure]

theorem HasTail.integrable (hf : HasTail γ F) (hγ : TailCharacter γ) (ha : a ≠ 0) :
    Integrable (fun x => F (a*x) - γ a * F x) μ :=
  (((hf.scale hγ ha).1.sub (hf.smul (γ a)).1).continuous).integrable_of_hasCompactSupport
    (hf.compact hγ ha)

theorem regularized_add (hγ : TailCharacter γ) (ha : a ≠ 0) (hf : HasTail γ F) (hg : HasTail γ G) :
    regularized μ γ a (fun x => F x + G x) = regularized μ γ a F + regularized μ γ a G := by
  unfold regularized
  rw [← add_div,← integral_add (hf.integrable μ hγ ha) (hg.integrable μ hγ ha)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

omit [μ.IsAddHaarMeasure] [BorelSpace K] in
theorem regularized_smul (c : ℂ) :
    regularized μ γ a (fun x => c * F x) = c * regularized μ γ a F := by
  unfold regularized
  rw [← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

variable [μ.Regular]

/-- The complex scalar form of substitution in a Haar integral. -/
private theorem integral_dilate (hb : b ≠ 0) (F : K → ℂ) :
    (∫ x, F (b*x) ∂μ) = ((modulus K b : ℝ) : ℂ)⁻¹ * ∫ x, F x ∂μ := by
  rw [integral_mul_left μ hb, NNReal.smul_def, NNReal.coe_inv, Complex.real_smul, Complex.ofReal_inv]

/-- On test functions this extension agrees with ordinary Haar integration. -/
theorem regularized_compact (ha : a ≠ 0) (hne : γ a ≠ ((modulus K a : ℝ) : ℂ)⁻¹)
    (hf : IsLocallyConstant F) (hc : HasCompactSupport F) :
    regularized μ γ a F = ∫ x, F x ∂μ := by
  have hi := hf.continuous.integrable_of_hasCompactSupport hc (μ := μ)
  have hc' : HasCompactSupport (fun x => F (a*x)) := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at hc ⊢
    exact hc.comp_tendsto (tail_mul ha)
  have hi' : Integrable (fun x => F (a*x)) μ :=
    (hf.comp_continuous (continuous_const.mul continuous_id)).continuous.integrable_of_hasCompactSupport hc'
  unfold regularized
  rw [integral_sub hi' (hi.const_mul _),integral_dilate μ ha,integral_const_mul,
    ← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne.symm)]

/-- The regularized integral obeys the usual rule for a dilation. -/
theorem regularized_scale (hb : b ≠ 0) :
    regularized μ γ a (fun x => F (b*x)) =
      ((modulus K b : ℝ) : ℂ)⁻¹ * regularized μ γ a F := by
  unfold regularized
  rw [← mul_div_assoc,← integral_dilate μ hb]
  simp only [mul_left_comm b a]

omit [μ.Regular] in
/-- Even if the original function is not integrable, its translation difference
has vanishing integral. -/
theorem shift_integral_zero (hγ : TailCharacter γ) (hf : HasTail γ F) (t : K) :
    (∫ x, F (x+t) - F x ∂μ) = 0 := by
  have hs := hf.shift_eq hγ t
  obtain ⟨S,hS,he⟩ := mem_cocompact.mp hs
  let H := (valuation K).leAddSubgroup (valuation K t)
  have ht : t ∈ H := show valuation K t ≤ valuation K t from le_rfl
  have hc : IsCompact (H : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K _
  let C := S + (H : Set K)
  have hC : IsCompact C := hS.add hc
  have hm (x : K) : x+t ∈ C ↔ x ∈ C := by
    constructor
    · rintro ⟨y,hy,z,hz,h⟩
      exact ⟨y,hy,z-t,H.sub_mem hz ht,by dsimp only at h ⊢; rw [← add_sub_assoc,h,add_sub_cancel_right]⟩
    rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,z+t,H.add_mem hz ht,(add_assoc y z t).symm⟩
  have hD (x : K) (hx : x ∉ C) : F (x+t) - F x = 0 := by
    have hnx : x ∉ S := fun h => hx ⟨x,h,0,H.zero_mem,add_zero _⟩
    exact sub_eq_zero.mpr (he hnx)
  have hI := CompactOpenAverage.integral_translate μ F hC.measurableSet t hm
  have h1 : IntegrableOn (fun x => F (x+t)) C μ :=
    (hf.shift hγ t).1.continuous.continuousOn.integrableOn_compact hC
  have h2 : IntegrableOn F C μ := hf.1.continuous.continuousOn.integrableOn_compact hC
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hD,integral_sub h1 h2,hI,sub_self]

/-- Translation invariance of the regularized integral at an admissible scale. -/
theorem regularized_shift (hγ : TailCharacter γ) (ha : a ≠ 0) (hne : γ a ≠ ((modulus K a : ℝ) : ℂ)⁻¹)
    (hf : HasTail γ F) (t : K) :
    regularized μ γ a (fun x => F (x+t)) = regularized μ γ a F := by
  let D := fun x => F (x+t) - F x
  have hd : IsLocallyConstant D := (hf.shift hγ t).1.sub hf.1
  have hc : HasCompactSupport D := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [hf.shift_eq hγ t] with x hx
    exact sub_eq_zero.mpr hx
  have he : (fun x => F (x+t)) = (fun x => F x + D x) := by
    funext x
    simp [D]
  rw [he,regularized_add μ hγ ha hf (tail_compact hd hc),regularized_compact μ ha hne hd hc]
  exact add_eq_left.mpr (shift_integral_zero μ hγ hf t)

/-- The admissible auxiliary dilation can be changed without changing the value. -/
theorem regularized_independent (hγ : TailCharacter γ) (hf : HasTail γ F)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : γ a ≠ ((modulus K a : ℝ) : ℂ)⁻¹)
    (hb' : γ b ≠ ((modulus K b : ℝ) : ℂ)⁻¹) :
    regularized μ γ a F = regularized μ γ b F := by
  have hc := regularized_compact μ (γ := γ) hb hb'
    ((hf.scale hγ ha).1.sub (hf.smul (γ a)).1) (hf.compact hγ ha)
  change regularized μ γ b (fun x => F (a*x) - γ a * F x) =
    (∫ x, F (a*x) - γ a * F x ∂μ) at hc
  have he : (fun x => F (a*x) - γ a * F x) = fun x => F (a*x) + (-γ a) * F x := by
    funext x
    rw [neg_mul, sub_eq_add_neg]
  conv_lhs at hc => rw [he]
  rw [regularized_add μ hγ hb (hf.scale hγ ha) (hf.smul _),
    regularized_scale μ ha, regularized_smul μ, neg_mul, ← sub_eq_add_neg, ← sub_mul] at hc
  conv_lhs => unfold regularized
  rw [← hc, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha'.symm)]

end GoldbachCircleToolkit.TailIntegral
end
