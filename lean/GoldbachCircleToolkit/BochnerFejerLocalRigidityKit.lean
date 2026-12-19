/-
Copyright (c) 2026 zhaojianqing93. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic
import GoldbachCircleToolkit.ContinuousParsevalTrigKit
import GoldbachCircleToolkit.FejerSamplingKit

/-!
# Bochner Non-negative `k = 4` Fejér Local Energy Rigidity

Pure-Mathlib formalization of higher-order Fejér convolution kernels and Bochner
non-negative autocorrelation local energy rigidity (reusing `eChar` from
`ContinuousParsevalTrigKit` and `distInt`/`fejerWeight`/`norm_phase_sub_one_ge` from
`FejerSamplingKit`):
1. Triangular Fejér weight `fejerWeight H h`, `L^1`-normalized kernel `fejerL1Kernel H θ`,
   non-negativity `0 ≤ fejerL1Kernel H θ`, exact Fourier expansion `fejerL1Kernel_eq_sum_weight`,
   and self-convolution closure for `fejerSqKernel` (`|h| ≤ 2H`) and `fejerQuarticKernel` (`|h| ≤ 4H`)
   with non-negative Fourier coefficients (`0 ≤ fejerSqWeight`, `0 ≤ fejerQuarticWeight`).
2. Off-diagonal decay bounds via `GoldbachCircleToolkit.norm_phase_sub_one_ge`:
   - `fejerL1Kernel_le_inv_sq`: `fejerL1Kernel H θ ≤ 1 / (4 * H * (distInt θ)^2)`
   - `fejerSqKernel_le_inv_pow_four`: `fejerSqKernel H θ ≤ 1 / (16 * H^2 * (distInt θ)^4)`
   - `fejerQuarticKernel_le_inv_pow_eight`: `fejerQuarticKernel H θ ≤ 1 / (256 * H^4 * (distInt θ)^8)`
   - Normalized `fejerNormQuarticKernel` (`= (fejerNormKernel H θ)^4`):
     main-lobe lower bound `(4 / π^2)^4` on `distInt θ ≤ 1/(2H)` and tail decay `≤ ((H : ℝ) * distInt θ)^(-8 : ℤ)`.
3. Bochner non-negative autocorrelation `0 ≤ autocorr N f h`, unit-interval orthogonality,
   shift-maximization `bochner_shift_energy_le` & `bochner_shift_kernel_energy_le`,
   and window local energy upper bound `bochner_autocorr_window_energy_le`.
-/

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory
open GoldbachCircleToolkit.ContinuousParseval
  (eChar eChar_zero eChar_add eChar_neg eChar_int conj_eChar eChar_mul_conj norm_eChar
   continuous_eChar integral_eChar_int_shift)
open GoldbachCircleToolkit
  (distInt fejerWeight fejerWeight_nonneg fejerWeight_le_one fejerWeight_zero)

namespace GoldbachCircleToolkit.BochnerFejerLocalRigidity

/-! ## Section 1: Additive Character & Circle Distance Helpers -/

private theorem eChar_eq_of_int_sub {x y : ℝ} {k : ℤ} (h : x - y = (k : ℝ)) :
    eChar x = eChar y := by
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, eChar_add, eChar_int, mul_one]

private theorem eChar_add_eChar_neg_eq_two_cos (x : ℝ) :
    eChar x + eChar (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  unfold eChar
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-x : ℝ) : ℂ) =
      ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

private theorem norm_eChar_sub_one_le (x : ℝ) : ‖eChar x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold eChar
  have hcomm : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcomm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]

private theorem distInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) :
    distInt x = |x| := by
  unfold distInt
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · have hr : round x = 0 := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> norm_num <;> linarith
    rw [hr]
    simp
  · have hr : round (1 / 2 : ℝ) = 1 := by
      rw [round_eq, Int.floor_eq_iff]
      constructor <;> norm_num
    rw [hr]
    norm_num

private theorem norm_phase_sub_one_ge (α : ℝ) : 4 * distInt α ≤ ‖eChar α - 1‖ := by
  rw [GoldbachCircleToolkit.ContinuousParseval.eChar_eq_phase]
  exact GoldbachCircleToolkit.norm_phase_sub_one_ge α

private theorem norm_eChar_sub_one_ge_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    4 * |u| ≤ ‖eChar u - 1‖ := by
  have h := norm_phase_sub_one_ge u
  rwa [distInt_eq_abs_of_abs_le_half hu] at h

/-! ## Section 2: General Even Real Cosine Polynomials & Fejér Powers -/

/-- Even real trigonometric polynomial `∑ h ∈ [-M, M], w h * cos(2π h θ)`. -/
noncomputable def trigCosPoly (M : ℤ) (w : ℤ → ℝ) (θ : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc (-M) M, w h * Real.cos (2 * Real.pi * (h : ℝ) * θ)

private theorem continuous_finset_sum_aux {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem continuous_trigCosPoly (M : ℤ) (w : ℤ → ℝ) :
    Continuous (trigCosPoly M w) := by
  unfold trigCosPoly
  exact continuous_finset_sum_aux _ fun h _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem trigCosPoly_periodic (M : ℤ) (w : ℤ → ℝ) :
    Function.Periodic (trigCosPoly M w) 1 := by
  intro θ
  unfold trigCosPoly
  refine Finset.sum_congr rfl fun h _ => ?_
  have harg : 2 * Real.pi * (h : ℝ) * (θ + 1) =
      2 * Real.pi * (h : ℝ) * θ + (h : ℝ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- When `w` is even (`w (-h) = w h`), `trigCosPoly M w θ` equals the complex exponential sum
`∑ h ∈ [-M, M], w h * e(h θ)`. -/
theorem trigCosPoly_eq_eChar_sum (M : ℤ) {w : ℤ → ℝ} (hw : ∀ h, w (-h) = w h) (θ : ℝ) :
    (trigCosPoly M w θ : ℂ) =
      ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * eChar ((h : ℝ) * θ) := by
  have hneg_sum :
      ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * eChar ((h : ℝ) * θ) =
        ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * eChar (-((h : ℝ) * θ)) := by
    refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_Icc] at hh ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro b hb
      refine ⟨-b, ?_, by simp⟩
      rw [Finset.mem_Icc] at hb ⊢
      omega
    · intro h _
      rw [hw h]
      congr 1
      push_cast
      ring
  have htwo :
      2 * ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * eChar ((h : ℝ) * θ) =
        ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * (eChar ((h : ℝ) * θ) + eChar (-((h : ℝ) * θ))) := by
    conv_lhs =>
      rw [two_mul]
      arg 2
      rw [hneg_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  have hcos :
      ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * (eChar ((h : ℝ) * θ) + eChar (-((h : ℝ) * θ))) =
        2 * (trigCosPoly M w θ : ℂ) := by
    unfold trigCosPoly
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [eChar_add_eChar_neg_eq_two_cos ((h : ℝ) * θ)]
    push_cast
    ring
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h2ne (htwo.trans hcos).symm

/-- When `w` is even, `trigCosPoly M w θ` also equals `∑ h ∈ [-M, M], w h * e(-h θ)`. -/
theorem trigCosPoly_eq_eChar_neg_sum (M : ℤ) {w : ℤ → ℝ} (hw : ∀ h, w (-h) = w h) (θ : ℝ) :
    (trigCosPoly M w θ : ℂ) =
      ∑ h ∈ Finset.Icc (-M) M, (w h : ℂ) * eChar (-((h : ℝ) * θ)) := by
  rw [trigCosPoly_eq_eChar_sum M hw θ]
  refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
  · intro h hh
    rw [Finset.mem_Icc] at hh ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    refine ⟨-b, ?_, by simp⟩
    rw [Finset.mem_Icc] at hb ⊢
    omega
  · intro h _
    rw [hw h]
    congr 1
    push_cast
    ring

/-- Discrete convolution of two weights supported on `[-A, A]` and `[-B, B]`. -/
noncomputable def convWeight (A B : ℤ) (u v : ℤ → ℝ) (h : ℤ) : ℝ :=
  ∑ a ∈ Finset.Icc (-A) A, if h - a ∈ Finset.Icc (-B) B then u a * v (h - a) else 0

theorem convWeight_nonneg (A B : ℤ) {u v : ℤ → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (h : ℤ) :
    0 ≤ convWeight A B u v h := by
  unfold convWeight
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · exact mul_nonneg (hu a) (hv (h - a))
  · exact le_rfl

theorem convWeight_even (A B : ℤ) {u v : ℤ → ℝ}
    (hu : ∀ a, u (-a) = u a) (hv : ∀ b, v (-b) = v b) (h : ℤ) :
    convWeight A B u v (-h) = convWeight A B u v h := by
  unfold convWeight
  refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha ⊢
    omega
  · intro a₁ _ a₂ _ ha
    omega
  · intro b hb
    refine ⟨-b, ?_, by simp⟩
    rw [Finset.mem_Icc] at hb ⊢
    omega
  · intro a _
    have hmem : -h - a ∈ Finset.Icc (-B) B ↔ h - (-a) ∈ Finset.Icc (-B) B := by
      simp only [Finset.mem_Icc]
      omega
    by_cases h1 : h - (-a) ∈ Finset.Icc (-B) B
    · rw [ite_eq_left (hmem.mpr h1), ite_eq_left h1, hu a,
        show -h - a = -(h - (-a)) by ring, hv (h - (-a))]
    · rw [ite_eq_right (mt hmem.mp h1), ite_eq_right h1]

/-- Product of two even real cosine polynomials equals the cosine polynomial of their convolution. -/
theorem trigCosPoly_mul_eq_conv (A B : ℤ)
    {u v : ℤ → ℝ} (hu : ∀ a, u (-a) = u a) (hv : ∀ b, v (-b) = v b) (θ : ℝ) :
    trigCosPoly A u θ * trigCosPoly B v θ =
      trigCosPoly (A + B) (convWeight A B u v) θ := by
  apply Complex.ofReal_injective
  push_cast
  rw [trigCosPoly_eq_eChar_sum A hu θ, trigCosPoly_eq_eChar_sum B hv θ,
    trigCosPoly_eq_eChar_sum (A + B) (convWeight_even A B hu hv) θ]
  have hexpand :
      (∑ a ∈ Finset.Icc (-A) A, (u a : ℂ) * eChar ((a : ℝ) * θ)) *
          (∑ b ∈ Finset.Icc (-B) B, (v b : ℂ) * eChar ((b : ℝ) * θ)) =
        ∑ x ∈ Finset.Icc (-A) A ×ˢ Finset.Icc (-B) B,
          ((u x.1 * v x.2 : ℝ) : ℂ) * eChar (((x.1 + x.2 : ℤ) : ℝ) * θ) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    push_cast
    rw [add_mul, eChar_add]
    ring
  have hmaps : ∀ x ∈ Finset.Icc (-A) A ×ˢ Finset.Icc (-B) B,
      x.1 + x.2 ∈ Finset.Icc (-(A + B)) (A + B) := by
    intro ⟨a, b⟩ hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    omega
  rw [hexpand, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hconst :
      (∑ x ∈ (Finset.Icc (-A) A ×ˢ Finset.Icc (-B) B).filter (fun x => x.1 + x.2 = h),
          ((u x.1 * v x.2 : ℝ) : ℂ) * eChar (((x.1 + x.2 : ℤ) : ℝ) * θ)) =
        (∑ x ∈ (Finset.Icc (-A) A ×ˢ Finset.Icc (-B) B).filter (fun x => x.1 + x.2 = h),
            ((u x.1 * v x.2 : ℝ) : ℂ)) * eChar ((h : ℝ) * θ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have heq : x.1 + x.2 = h := (Finset.mem_filter.mp hx).2
    rw [heq]
  rw [hconst, ← Complex.ofReal_sum]
  congr 1
  rw [ Complex.ofReal_inj ]
  unfold convWeight
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hb : h - a ∈ Finset.Icc (-B) B
  · rw [ite_eq_left hb, Finset.sum_eq_single (h - a)]
    · simp
    · intro b _ hne
      rw [ite_eq_right (by omega)]
    · intro hnot
      exact absurd hb hnot
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun b hb_mem => ?_
    rw [ite_eq_right]
    intro heq
    apply hb
    have hba : h - a = b := by omega
    rwa [hba]

private theorem fejerWeight_even (H : ℕ) (h : ℤ) : fejerWeight H (-h) = fejerWeight H h := by
  unfold fejerWeight
  simp

/-- Classical Fejér kernel `(1 / H) * ‖∑_{k < H} e(k θ)‖²` (unit mean `∫_0^1 F_H = 1`, peak `H`). -/
noncomputable def fejerL1Kernel (H : ℕ) (θ : ℝ) : ℝ :=
  (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ^ 2

theorem fejerL1Kernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerL1Kernel H θ := by
  unfold fejerL1Kernel
  positivity

theorem fejerL1Kernel_periodic (H : ℕ) : Function.Periodic (fejerL1Kernel H) 1 := by
  intro θ
  unfold fejerL1Kernel
  have hsum : (∑ k ∈ Finset.range H, eChar ((k : ℝ) * (θ + 1))) =
      ∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    refine eChar_eq_of_int_sub (k := (k : ℤ)) ?_
    push_cast
    ring
  rw [hsum]

theorem fejerL1Kernel_le_self (H : ℕ) (θ : ℝ) : fejerL1Kernel H θ ≤ (H : ℝ) := by
  by_cases hH : H = 0
  · subst hH; simp [fejerL1Kernel]
  · have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
    have hnorm : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ≤ (H : ℝ) := by
      calc ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖
          ≤ ∑ k ∈ Finset.range H, ‖eChar ((k : ℝ) * θ)‖ := norm_sum_le _ _
        _ = ∑ _k ∈ Finset.range H, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => norm_eChar _
        _ = (H : ℝ) := by simp
    have hsq : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ^ 2 ≤ (H : ℝ) ^ 2 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    unfold fejerL1Kernel
    calc (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ^ 2
        ≤ (1 / (H : ℝ)) * (H : ℝ) ^ 2 := by gcongr
      _ = (H : ℝ) := by field_simp

/-- Exact real cosine Fourier expansion of `fejerL1Kernel H θ` for `1 ≤ H`:
`fejerL1Kernel H θ = ∑ h ∈ Icc (-H) H, fejerWeight H h * cos(2π h θ)`. -/
theorem fejerL1Kernel_eq_sum_weight {H : ℕ} (hH : 1 ≤ H) (θ : ℝ) :
    fejerL1Kernel H θ =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        fejerWeight H h * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
  change fejerL1Kernel H θ = trigCosPoly (H : ℤ) (fejerWeight H) θ
  apply Complex.ofReal_injective
  rw [trigCosPoly_eq_eChar_sum (H : ℤ) (fejerWeight_even H) θ]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hnorm_sq : ((‖∑ m ∈ Finset.range H, eChar ((m : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ Finset.range H ×ˢ Finset.range H, eChar (((x.1 : ℤ) - (x.2 : ℤ) : ℝ) * θ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨m₁, m₂⟩ _ => ?_
    rw [conj_eChar, ← eChar_add]
    congr 1; push_cast; ring
  have hmaps : ∀ x ∈ Finset.range H ×ˢ Finset.range H,
      (x.1 : ℤ) - (x.2 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := by
    intro ⟨m₁, m₂⟩ hx
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfib_card : ∀ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
      ((Finset.range H ×ˢ Finset.range H).filter (fun x => (x.1 : ℤ) - (x.2 : ℤ) = n)).card =
        H - n.natAbs := by
    intro n hn
    have hlo : -(H : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hhi : n ≤ (H : ℤ) := (Finset.mem_Icc.mp hn).2
    rw [← Finset.card_range (H - n.natAbs)]
    by_cases h0 : 0 ≤ n
    · have hna : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg h0
      refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro ⟨m₁, m₂⟩ hx
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
        have heq : (m₁ : ℤ) - (m₂ : ℤ) = n := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        dsimp only at heq
        have e1 : (a₁ : ℤ) - (b₁ : ℤ) = n := (Finset.mem_filter.mp h₁).2
        have e2 : (a₂ : ℤ) - (b₂ : ℤ) = n := (Finset.mem_filter.mp h₂).2
        exact Prod.ext (by omega) heq
      · intro b hb
        have hb' := Finset.mem_range.mp hb
        refine ⟨(b + n.natAbs, b), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
            by omega⟩
    · have hna : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos (by omega)
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro ⟨m₁, m₂⟩ hx
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
        have heq : (m₁ : ℤ) - (m₂ : ℤ) = n := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        dsimp only at heq
        have e1 : (a₁ : ℤ) - (b₁ : ℤ) = n := (Finset.mem_filter.mp h₁).2
        have e2 : (a₂ : ℤ) - (b₂ : ℤ) = n := (Finset.mem_filter.mp h₂).2
        exact Prod.ext heq (by omega)
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        refine ⟨(a, a + n.natAbs), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
            by omega⟩
  have hsum_eq :
      ∑ x ∈ Finset.range H ×ˢ Finset.range H, eChar (((x.1 : ℤ) - (x.2 : ℤ) : ℝ) * θ) =
        ∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          (((H - n.natAbs : ℕ) : ℝ) : ℂ) * eChar ((n : ℝ) * θ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hconst :
        ∑ x ∈ (Finset.range H ×ˢ Finset.range H).filter (fun x => (x.1 : ℤ) - (x.2 : ℤ) = n),
            eChar (((x.1 : ℤ) - (x.2 : ℤ) : ℝ) * θ) =
          ∑ _x ∈ (Finset.range H ×ˢ Finset.range H).filter (fun x => (x.1 : ℤ) - (x.2 : ℤ) = n),
            eChar ((n : ℝ) * θ) :=
      Finset.sum_congr rfl fun x hx => by
        have heq : (x.1 : ℤ) - (x.2 : ℤ) = n := (Finset.mem_filter.mp hx).2
        congr 1; congr 1; exact_mod_cast heq
    rw [hconst, Finset.sum_const, hfib_card n hn, nsmul_eq_mul, Complex.ofReal_natCast]
  unfold fejerL1Kernel
  rw [Complex.ofReal_mul, hnorm_sq, hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hlo : -(H : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
  have hhi : n ≤ (H : ℤ) := (Finset.mem_Icc.mp hn).2
  have hna_le : n.natAbs ≤ H := by omega
  have habs_eq : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hfw : fejerWeight H n = 1 - (n.natAbs : ℝ) / (H : ℝ) := by
    unfold fejerWeight
    rw [habs_eq, max_eq_right]
    have h1 : (n.natAbs : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hHpos).mpr (by exact_mod_cast hna_le)
    linarith
  rw [hfw, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; congr 1
  rw [Nat.cast_sub hna_le]
  field_simp

/-- Squared Fejér kernel `(fejerL1Kernel H θ)^2` (Fourier support `[-2H, 2H]`). -/
noncomputable def fejerSqKernel (H : ℕ) (θ : ℝ) : ℝ :=
  (fejerL1Kernel H θ) ^ 2

noncomputable def fejerSqWeight (H : ℕ) (h : ℤ) : ℝ :=
  convWeight (H : ℤ) (H : ℤ) (fejerWeight H) (fejerWeight H) h

theorem fejerSqKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerSqKernel H θ :=
  sq_nonneg _

theorem fejerSqWeight_nonneg (H : ℕ) (h : ℤ) : 0 ≤ fejerSqWeight H h :=
  convWeight_nonneg _ _ (fejerWeight_nonneg H) (fejerWeight_nonneg H) h

theorem fejerSqWeight_even (H : ℕ) (h : ℤ) : fejerSqWeight H (-h) = fejerSqWeight H h :=
  convWeight_even _ _ (fejerWeight_even H) (fejerWeight_even H) h

theorem fejerSqKernel_eq_trigCosPoly {H : ℕ} (hH : 1 ≤ H) (θ : ℝ) :
    fejerSqKernel H θ = trigCosPoly (2 * (H : ℤ)) (fejerSqWeight H) θ := by
  unfold fejerSqKernel fejerSqWeight
  rw [sq, fejerL1Kernel_eq_sum_weight hH θ]
  change trigCosPoly (H : ℤ) (fejerWeight H) θ * trigCosPoly (H : ℤ) (fejerWeight H) θ =
    trigCosPoly (2 * (H : ℤ)) (convWeight (H : ℤ) (H : ℤ) (fejerWeight H) (fejerWeight H)) θ
  rw [show (2 * (H : ℤ) : ℤ) = (H : ℤ) + (H : ℤ) by ring]
  exact trigCosPoly_mul_eq_conv (H : ℤ) (H : ℤ) (fejerWeight_even H) (fejerWeight_even H) θ

/-- Quartic (`k = 4`) Fejér kernel `(fejerL1Kernel H θ)^4 = (fejerSqKernel H θ)^2`
(Fourier support `[-4H, 4H]`). -/
noncomputable def fejerQuarticKernel (H : ℕ) (θ : ℝ) : ℝ :=
  (fejerSqKernel H θ) ^ 2

noncomputable def fejerQuarticWeight (H : ℕ) (h : ℤ) : ℝ :=
  convWeight (2 * (H : ℤ)) (2 * (H : ℤ)) (fejerSqWeight H) (fejerSqWeight H) h

theorem fejerQuarticKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerQuarticKernel H θ :=
  sq_nonneg _

theorem fejerQuarticWeight_nonneg (H : ℕ) (h : ℤ) : 0 ≤ fejerQuarticWeight H h :=
  convWeight_nonneg _ _ (fejerSqWeight_nonneg H) (fejerSqWeight_nonneg H) h

theorem fejerQuarticWeight_even (H : ℕ) (h : ℤ) :
    fejerQuarticWeight H (-h) = fejerQuarticWeight H h :=
  convWeight_even _ _ (fejerSqWeight_even H) (fejerSqWeight_even H) h

theorem fejerQuarticKernel_eq_trigCosPoly {H : ℕ} (hH : 1 ≤ H) (θ : ℝ) :
    fejerQuarticKernel H θ = trigCosPoly (4 * (H : ℤ)) (fejerQuarticWeight H) θ := by
  unfold fejerQuarticKernel fejerQuarticWeight
  rw [sq, fejerSqKernel_eq_trigCosPoly hH θ]
  rw [show (4 * (H : ℤ) : ℤ) = 2 * (H : ℤ) + 2 * (H : ℤ) by ring]
  exact trigCosPoly_mul_eq_conv (2 * (H : ℤ)) (2 * (H : ℤ))
    (fejerSqWeight_even H) (fejerSqWeight_even H) θ

/-- Peak-normalized Fejér kernel `(1 / H^2) * ‖∑_{k < H} e(k θ)‖² = (1 / H) * fejerL1Kernel H θ`,
bounded by `1` everywhere (`0 ≤ fejerNormKernel H θ ≤ 1`). -/
noncomputable def fejerNormKernel (H : ℕ) (θ : ℝ) : ℝ :=
  (1 / (H : ℝ)) * fejerL1Kernel H θ

theorem fejerNormKernel_nonneg (H : ℕ) (θ : ℝ) : 0 ≤ fejerNormKernel H θ := by
  unfold fejerNormKernel
  exact mul_nonneg (by positivity) (fejerL1Kernel_nonneg H θ)

theorem fejerNormKernel_le_one (H : ℕ) (θ : ℝ) : fejerNormKernel H θ ≤ 1 := by
  by_cases hH : H = 0
  · subst hH; simp [fejerNormKernel, fejerL1Kernel]
  · have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hH
    unfold fejerNormKernel
    calc (1 / (H : ℝ)) * fejerL1Kernel H θ
        ≤ (1 / (H : ℝ)) * (H : ℝ) := by gcongr; exact fejerL1Kernel_le_self H θ
      _ = 1 := by field_simp

theorem fejerNormKernel_eq_sq_sum (H : ℕ) (θ : ℝ) :
    fejerNormKernel H θ =
      (1 / (H : ℝ) ^ 2) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ^ 2 := by
  unfold fejerNormKernel fejerL1Kernel
  ring

/-- Normalized `k = 4` quartic Fejér kernel `(fejerNormKernel H θ)^4`, taking values in `[0, 1]`,
with non-negative even Fourier expansion on `[-4H, 4H]`. -/
noncomputable def fejerNormQuarticKernel (H : ℕ) (θ : ℝ) : ℝ :=
  (fejerNormKernel H θ) ^ 4

noncomputable def fejerNormQuarticWeight (H : ℕ) (h : ℤ) : ℝ :=
  (1 / (H : ℝ) ^ 4) * fejerQuarticWeight H h

theorem fejerNormQuarticKernel_nonneg (H : ℕ) (θ : ℝ) :
    0 ≤ fejerNormQuarticKernel H θ :=
  pow_nonneg (fejerNormKernel_nonneg H θ) 4

theorem fejerNormQuarticKernel_le_one (H : ℕ) (θ : ℝ) :
    fejerNormQuarticKernel H θ ≤ 1 := by
  unfold fejerNormQuarticKernel
  have h0 := fejerNormKernel_nonneg H θ
  have h1 := fejerNormKernel_le_one H θ
  calc (fejerNormKernel H θ) ^ 4 ≤ (1 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ = 1 := one_pow 4

theorem fejerNormQuarticKernel_periodic (H : ℕ) :
    Function.Periodic (fejerNormQuarticKernel H) 1 := by
  intro θ
  unfold fejerNormQuarticKernel fejerNormKernel
  rw [fejerL1Kernel_periodic H θ]

theorem fejerNormQuarticWeight_nonneg (H : ℕ) (h : ℤ) :
    0 ≤ fejerNormQuarticWeight H h :=
  mul_nonneg (by positivity) (fejerQuarticWeight_nonneg H h)

theorem fejerNormQuarticWeight_even (H : ℕ) (h : ℤ) :
    fejerNormQuarticWeight H (-h) = fejerNormQuarticWeight H h := by
  unfold fejerNormQuarticWeight
  rw [fejerQuarticWeight_even]

theorem fejerNormQuarticKernel_eq_trigCosPoly {H : ℕ} (hH : 1 ≤ H) (θ : ℝ) :
    fejerNormQuarticKernel H θ =
      trigCosPoly (4 * (H : ℤ)) (fejerNormQuarticWeight H) θ := by
  have h1 : fejerNormQuarticKernel H θ = (1 / (H : ℝ) ^ 4) * fejerQuarticKernel H θ := by
    unfold fejerNormQuarticKernel fejerNormKernel fejerQuarticKernel fejerSqKernel
    ring
  rw [h1, fejerQuarticKernel_eq_trigCosPoly hH θ]
  unfold trigCosPoly fejerNormQuarticWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

theorem continuous_fejerNormQuarticKernel {H : ℕ} (hH : 1 ≤ H) :
    Continuous (fejerNormQuarticKernel H) := by
  have hfn : fejerNormQuarticKernel H =
      trigCosPoly (4 * (H : ℤ)) (fejerNormQuarticWeight H) :=
    funext (fejerNormQuarticKernel_eq_trigCosPoly hH)
  rw [hfn]
  exact continuous_trigCosPoly _ _

/-! ## Section 3: Off-Diagonal Decay & Main-Lobe Window Lower Bounds -/

/-- Off-diagonal decay: `fejerL1Kernel H θ ≤ 1 / (4 * H * (distInt θ)^2)`. -/
theorem fejerL1Kernel_le_inv_sq {H : ℕ} (hH : 1 ≤ H) {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerL1Kernel H θ ≤ 1 / (4 * (H : ℝ) * (distInt θ) ^ 2) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hph_ne : eChar θ ≠ 1 := by
    intro heq
    have h := norm_phase_sub_one_ge θ
    rw [heq, sub_self, norm_zero] at h
    linarith
  have hgeom : ∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ) =
      (eChar ((H : ℝ) * θ) - 1) / (eChar θ - 1) := by
    have hpow : ∀ k : ℕ, eChar ((k : ℝ) * θ) = (eChar θ) ^ k := by
      intro k
      induction k with
      | zero => simp [eChar_zero]
      | succ m ih =>
        push_cast
        rw [add_mul, one_mul, eChar_add, ih, pow_succ]
    simp_rw [hpow]
    rw [geom_sum_eq hph_ne, ← hpow H]
  have hnum : ‖eChar ((H : ℝ) * θ) - 1‖ ≤ 2 := by
    calc ‖eChar ((H : ℝ) * θ) - 1‖
        ≤ ‖eChar ((H : ℝ) * θ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eChar, norm_one]; norm_num
  have hden : 4 * distInt θ ≤ ‖eChar θ - 1‖ := norm_phase_sub_one_ge θ
  have hsum_le : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ) := by
    rw [hgeom, norm_div]
    calc ‖eChar ((H : ℝ) * θ) - 1‖ / ‖eChar θ - 1‖
        ≤ 2 / (4 * distInt θ) := div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = 1 / (2 * distInt θ) := by field_simp; ring
  have hsq : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ^ 2 ≤ 1 / (4 * (distInt θ) ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
    have h2 : (1 / (2 * distInt θ)) ^ 2 = 1 / (4 * (distInt θ) ^ 2) := by ring
    linarith
  unfold fejerL1Kernel
  calc (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ)‖ ^ 2
      ≤ (1 / (H : ℝ)) * (1 / (4 * (distInt θ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (H : ℝ) * (distInt θ) ^ 2) := by ring

/-- Squared Fejér kernel decay: `fejerSqKernel H θ ≤ 1 / (16 * H^2 * (distInt θ)^4)`. -/
theorem fejerSqKernel_le_inv_pow_four {H : ℕ} (hH : 1 ≤ H) {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerSqKernel H θ ≤ 1 / (16 * (H : ℝ) ^ 2 * (distInt θ) ^ 4) := by
  unfold fejerSqKernel
  have h0 := fejerL1Kernel_nonneg H θ
  have h1 := fejerL1Kernel_le_inv_sq hH hθ
  have hsq := pow_le_pow_left₀ h0 h1 2
  calc (fejerL1Kernel H θ) ^ 2
      ≤ (1 / (4 * (H : ℝ) * (distInt θ) ^ 2)) ^ 2 := hsq
    _ = 1 / (16 * (H : ℝ) ^ 2 * (distInt θ) ^ 4) := by ring

/-- Quartic Fejér kernel decay: `fejerQuarticKernel H θ ≤ 1 / (256 * H^4 * (distInt θ)^8)`. -/
theorem fejerQuarticKernel_le_inv_pow_eight {H : ℕ} (hH : 1 ≤ H) {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerQuarticKernel H θ ≤ 1 / (256 * (H : ℝ) ^ 4 * (distInt θ) ^ 8) := by
  unfold fejerQuarticKernel
  have h0 := fejerSqKernel_nonneg H θ
  have h1 := fejerSqKernel_le_inv_pow_four hH hθ
  have hsq := pow_le_pow_left₀ h0 h1 2
  calc (fejerSqKernel H θ) ^ 2
      ≤ (1 / (16 * (H : ℝ) ^ 2 * (distInt θ) ^ 4)) ^ 2 := hsq
    _ = 1 / (256 * (H : ℝ) ^ 4 * (distInt θ) ^ 8) := by ring

/-- Normalized Fejér kernel decay: `fejerNormKernel H θ ≤ 1 / (4 * (H * distInt θ)^2)`. -/
theorem fejerNormKernel_le_inv_sq {H : ℕ} (hH : 1 ≤ H) {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerNormKernel H θ ≤ 1 / (4 * ((H : ℝ) * distInt θ) ^ 2) := by
  unfold fejerNormKernel
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have h1 := fejerL1Kernel_le_inv_sq hH hθ
  calc (1 / (H : ℝ)) * fejerL1Kernel H θ
      ≤ (1 / (H : ℝ)) * (1 / (4 * (H : ℝ) * (distInt θ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / (4 * ((H : ℝ) * distInt θ) ^ 2) := by ring

/-- Normalized quartic Fejér kernel decay: `fejerNormQuarticKernel H θ ≤ 1 / (256 * (H * distInt θ)^8)`. -/
theorem fejerNormQuarticKernel_le_inv_pow_eight {H : ℕ} (hH : 1 ≤ H)
    {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerNormQuarticKernel H θ ≤ 1 / (256 * ((H : ℝ) * distInt θ) ^ 8) := by
  unfold fejerNormQuarticKernel
  have h0 := fejerNormKernel_nonneg H θ
  have h1 := fejerNormKernel_le_inv_sq hH hθ
  have hpow := pow_le_pow_left₀ h0 h1 4
  calc (fejerNormKernel H θ) ^ 4
      ≤ (1 / (4 * ((H : ℝ) * distInt θ) ^ 2)) ^ 4 := hpow
    _ = 1 / (256 * ((H : ℝ) * distInt θ) ^ 8) := by ring

/-- `(H * distInt θ)^(-8)` decay form for `fejerNormQuarticKernel`. -/
theorem fejerNormQuarticKernel_le_zpow_neg_eight {H : ℕ} (hH : 1 ≤ H)
    {θ : ℝ} (hθ : 0 < distInt θ) :
    fejerNormQuarticKernel H θ ≤ ((H : ℝ) * distInt θ) ^ (-8 : ℤ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hprod : 0 < ((H : ℝ) * distInt θ) ^ 8 := by positivity
  refine (fejerNormQuarticKernel_le_inv_pow_eight hH hθ).trans ?_
  rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, inv_eq_one_div]
  have hle : ((H : ℝ) * distInt θ) ^ 8 ≤ 256 * ((H : ℝ) * distInt θ) ^ 8 := by linarith
  exact one_div_le_one_div_of_le hprod hle

/-- Main-lobe lower bound on `distInt θ ≤ 1 / (2 * H)`:
`4 / π² ≤ fejerNormKernel H θ`. -/
theorem fejerNormKernel_lower_on_window {H : ℕ} (hH : 1 ≤ H) {θ : ℝ}
    (hwin : distInt θ ≤ 1 / (2 * (H : ℝ))) :
    4 / Real.pi ^ 2 ≤ fejerNormKernel H θ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let t : ℝ := θ - (round θ : ℝ)
  have ht_abs : |t| = distInt θ := rfl
  have ht_half : |t| ≤ 1 / (2 * (H : ℝ)) := by rwa [ht_abs]
  have hsum_per :
      ∑ k ∈ Finset.range H, eChar ((k : ℝ) * θ) =
        ∑ k ∈ Finset.range H, eChar ((k : ℝ) * t) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    refine eChar_eq_of_int_sub (k := (k : ℤ) * round θ) ?_
    dsimp [t]; push_cast; ring
  rw [fejerNormKernel_eq_sq_sum, hsum_per]
  by_cases ht0 : t = 0
  · rw [ht0]
    have hsum0 : (∑ k ∈ Finset.range H, eChar ((k : ℝ) * 0)) = (H : ℂ) := by
      simp [eChar_zero]
    rw [hsum0, Complex.norm_natCast]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have h4pi : 4 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi_sq
    calc 4 / Real.pi ^ 2 ≤ 1 := h4pi
      _ = (1 / (H : ℝ) ^ 2) * (H : ℝ) ^ 2 := by field_simp
  · have ht_pos : 0 < |t| := abs_pos.mpr ht0
    have hHt_half : |(H : ℝ) * t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hHpos]
      calc (H : ℝ) * |t| ≤ (H : ℝ) * (1 / (2 * (H : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_half hHpos.le
        _ = 1 / 2 := by field_simp
    have hnum_ge : 4 * (H : ℝ) * |t| ≤ ‖eChar ((H : ℝ) * t) - 1‖ := by
      have h := norm_eChar_sub_one_ge_of_abs_le_half hHt_half
      rw [abs_mul, abs_of_pos hHpos] at h
      linarith
    have hden_le : ‖eChar t - 1‖ ≤ 2 * Real.pi * |t| := norm_eChar_sub_one_le t
    have hph_ne : eChar t ≠ 1 := by
      intro heq
      have ht_le_half : |t| ≤ 1 / 2 := abs_sub_round θ
      have h := norm_eChar_sub_one_ge_of_abs_le_half ht_le_half
      rw [heq, sub_self, norm_zero] at h
      linarith
    have hden_pos : 0 < ‖eChar t - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hph_ne)
    have hgeom : ∑ k ∈ Finset.range H, eChar ((k : ℝ) * t) =
        (eChar ((H : ℝ) * t) - 1) / (eChar t - 1) := by
      have hpow : ∀ k : ℕ, eChar ((k : ℝ) * t) = (eChar t) ^ k := by
        intro k
        induction k with
        | zero => simp [eChar_zero]
        | succ m ih =>
          push_cast
          rw [add_mul, one_mul, eChar_add, ih, pow_succ]
      simp_rw [hpow]
      rw [geom_sum_eq hph_ne, ← hpow H]
    have hsum_ge : (2 / Real.pi) * (H : ℝ) ≤ ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * t)‖ := by
      rw [hgeom, norm_div]
      calc (2 / Real.pi) * (H : ℝ)
          = (4 * (H : ℝ) * |t|) / (2 * Real.pi * |t|) := by
            have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi_ne, ht_pos.ne']
            ring
        _ ≤ ‖eChar ((H : ℝ) * t) - 1‖ / (2 * Real.pi * |t|) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ ‖eChar ((H : ℝ) * t) - 1‖ / ‖eChar t - 1‖ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le
    have hsq_ge : (4 / Real.pi ^ 2) * (H : ℝ) ^ 2 ≤
        ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * t)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsum_ge 2
      have h2 : ((2 / Real.pi) * (H : ℝ)) ^ 2 = (4 / Real.pi ^ 2) * (H : ℝ) ^ 2 := by ring
      linarith
    calc 4 / Real.pi ^ 2
        = (1 / (H : ℝ) ^ 2) * ((4 / Real.pi ^ 2) * (H : ℝ) ^ 2) := by field_simp
      _ ≤ (1 / (H : ℝ) ^ 2) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * t)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)

/-- Main-lobe lower bound for the normalized quartic Fejér kernel:
`(4 / π²)^4 ≤ fejerNormQuarticKernel H θ` whenever `distInt θ ≤ 1 / (2 * H)`. -/
theorem fejerNormQuarticKernel_lower_on_window {H : ℕ} (hH : 1 ≤ H) {θ : ℝ}
    (hwin : distInt θ ≤ 1 / (2 * (H : ℝ))) :
    (4 / Real.pi ^ 2) ^ 4 ≤ fejerNormQuarticKernel H θ := by
  unfold fejerNormQuarticKernel
  exact pow_le_pow_left₀ (by positivity) (fejerNormKernel_lower_on_window hH hwin) 4

/-! ## Section 4: Unit-Interval Orthogonality, Bochner Autocorrelation & Local Energy Rigidity -/

/-- Continuous orthogonality of `t ↦ e(k t)` on `[0, 1]`. -/
private theorem integral_eChar_int_unit (k : ℤ) :
    (∫ t : ℝ in (0 : ℝ)..1, eChar ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  simpa using integral_eChar_int_shift 0 k

/-- Exponential sum supported on `Ico 0 N`: `S(θ) = ∑ n ∈ Ico 0 N, f n * e(n θ)`. -/
noncomputable def trigSumNat (N : ℕ) (f : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 0 N, (f n : ℂ) * eChar ((n : ℝ) * θ)

theorem continuous_trigSumNat (N : ℕ) (f : ℕ → ℝ) :
    Continuous (trigSumNat N f) := by
  unfold trigSumNat
  exact continuous_finset_sum_aux _ fun n _ =>
    continuous_const.mul (continuous_eChar.comp (continuous_const.mul continuous_id))

theorem trigSumNat_norm_sq_periodic (N : ℕ) (f : ℕ → ℝ) :
    Function.Periodic (fun θ => ‖trigSumNat N f θ‖ ^ 2) 1 := by
  intro θ
  dsimp only
  have hsum : trigSumNat N f (θ + 1) = trigSumNat N f θ := by
    unfold trigSumNat
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    refine eChar_eq_of_int_sub (k := (n : ℤ)) ?_
    push_cast
    ring
  rw [hsum]

/-- Non-negative autocorrelation `R_f(h) = ∑_{n, m ∈ [0, N), n - m = h} f n * f m`. -/
noncomputable def autocorr (N : ℕ) (f : ℕ → ℝ) (h : ℤ) : ℝ :=
  ∑ p ∈ Finset.Ico 0 N ×ˢ Finset.Ico 0 N,
    if (p.1 : ℤ) - (p.2 : ℤ) = h then f p.1 * f p.2 else 0

theorem autocorr_nonneg (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (h : ℤ) :
    0 ≤ autocorr N f h := by
  unfold autocorr
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact mul_nonneg (hf p.1) (hf p.2)
  · exact le_rfl

theorem autocorr_neg (N : ℕ) (f : ℕ → ℝ) (h : ℤ) :
    autocorr N f (-h) = autocorr N f h := by
  unfold autocorr
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp ⊢
    exact ⟨hp.2, hp.1⟩
  · intro p₁ _ p₂ _ hp
    ext <;> simp only [Prod.mk.injEq] at hp <;> tauto
  · intro q hq
    rw [Finset.mem_product] at hq
    exact ⟨(q.2, q.1), Finset.mem_product.mpr ⟨hq.2, hq.1⟩, by simp⟩
  · intro p _
    dsimp only
    have heq : (p.1 : ℤ) - (p.2 : ℤ) = -h ↔ (p.2 : ℤ) - (p.1 : ℤ) = h := by omega
    by_cases h1 : (p.2 : ℤ) - (p.1 : ℤ) = h
    · rw [ite_eq_left (heq.mpr h1), ite_eq_left h1, mul_comm]
    · rw [ite_eq_right (mt heq.mp h1), ite_eq_right h1]

theorem autocorr_zero_eq_sum_sq (N : ℕ) (f : ℕ → ℝ) :
    autocorr N f 0 = ∑ n ∈ Finset.Ico 0 N, (f n) ^ 2 := by
  unfold autocorr
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_eq_single n]
  · simp [sq]
  · intro m _ hmn
    rw [ite_eq_right (by omega)]
  · intro hnot
    exact absurd hn hnot

/-- Exact autocorrelation Fourier expansion of `‖S(θ)‖²`. -/
theorem trigSumNat_norm_sq_eq_autocorr (N : ℕ) (f : ℕ → ℝ) (θ : ℝ) :
    ((‖trigSumNat N f θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (autocorr N f k : ℂ) * eChar ((k : ℝ) * θ) := by
  have hexpand :
      ((‖trigSumNat N f θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ Finset.Ico 0 N ×ˢ Finset.Ico 0 N,
          ((f p.1 * f p.2 : ℝ) : ℂ) * eChar (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * θ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold trigSumNat
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨n, m⟩ _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_eChar]
    push_cast
    rw [sub_mul, show ((n : ℝ) * θ - (m : ℝ) * θ) = (n : ℝ) * θ + -((m : ℝ) * θ) by ring,
      eChar_add]
    ring
  have hmaps : ∀ p ∈ Finset.Ico 0 N ×ˢ Finset.Ico 0 N,
      (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro ⟨n, m⟩ hp
    rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hexpand, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst :
      ∑ p ∈ (Finset.Ico 0 N ×ˢ Finset.Ico 0 N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
          ((f p.1 * f p.2 : ℝ) : ℂ) * eChar (((p.1 : ℤ) - (p.2 : ℤ) : ℝ) * θ) =
        (∑ p ∈ (Finset.Ico 0 N ×ˢ Finset.Ico 0 N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
            ((f p.1 * f p.2 : ℝ) : ℂ)) * eChar ((k : ℝ) * θ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have heq : (p.1 : ℤ) - (p.2 : ℤ) = k := (Finset.mem_filter.mp hp).2
    have heqR : ((p.1 : ℤ) - (p.2 : ℤ) : ℝ) = (k : ℝ) := by exact_mod_cast heq
    rw [heqR]
  rw [hconst]
  congr 1
  unfold autocorr
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

private theorem intervalIntegrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add h1 (intervalIntegrable_finset_sum_aux s h2), ih h2]

/-- Parseval identity on `[0, 1]` for `trigSumNat N f`. -/
theorem integral_trigSumNat_norm_sq_unit (N : ℕ) (f : ℕ → ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2) =
      ∑ n ∈ Finset.Ico 0 N, (f n) ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [trigSumNat_norm_sq_eq_autocorr]
  have hint : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      IntervalIntegrable (fun θ : ℝ => (autocorr N f k : ℂ) * eChar ((k : ℝ) * θ))
        volume 0 1 := by
    intro k _
    exact (continuous_const.mul
      (continuous_eChar.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [integral_finset_sum_aux _ hint]
  have hterm :
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (∫ θ : ℝ in (0 : ℝ)..1, (autocorr N f k : ℂ) * eChar ((k : ℝ) * θ)) =
        (autocorr N f 0 : ℂ) := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [intervalIntegral.integral_const_mul, integral_eChar_int_unit 0]
      simp
    · intro k _ hk
      rw [intervalIntegral.integral_const_mul, integral_eChar_int_unit k, ite_eq_right hk, mul_zero]
    · intro hnot
      exact absurd h0 hnot
  rw [hterm, autocorr_zero_eq_sum_sq]

/-- Exact Bochner convolution integral formula for `∫_0^1 ‖S(θ - α)‖^2 * Ψ(θ) dθ`. -/
theorem integral_trigSumNat_shift_mul_trigCosPoly_eq (N : ℕ) (f : ℕ → ℝ) (M : ℤ)
    {w : ℤ → ℝ} (hw : ∀ h, w (-h) = w h) (α : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f (θ - α)‖ ^ 2 * trigCosPoly M w θ) =
      ∑ h ∈ Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ),
        w h * autocorr N f h * Real.cos (2 * Real.pi * (h : ℝ) * α) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hintegrand : ∀ θ : ℝ,
      ((‖trigSumNat N f (θ - α)‖ ^ 2 * trigCosPoly M w θ : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ h ∈ Finset.Icc (-M) M,
          ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) *
            eChar (((k - h : ℤ) : ℝ) * θ) := by
    intro θ
    rw [Complex.ofReal_mul, trigSumNat_norm_sq_eq_autocorr N f (θ - α),
      trigCosPoly_eq_eChar_neg_sum M hw θ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hk_split : eChar ((k : ℝ) * (θ - α)) =
        eChar (-((k : ℝ) * α)) * eChar ((k : ℝ) * θ) := by
      rw [← eChar_add]
      congr 1; ring
    have hkh : eChar ((k : ℝ) * θ) * eChar (-((h : ℝ) * θ)) =
        eChar (((k - h : ℤ) : ℝ) * θ) := by
      rw [← eChar_add]
      congr 1; push_cast; ring
    rw [hk_split]
    calc (autocorr N f k : ℂ) * (eChar (-((k : ℝ) * α)) * eChar ((k : ℝ) * θ)) *
            ((w h : ℂ) * eChar (-((h : ℝ) * θ)))
        = ((autocorr N f k : ℂ) * (w h : ℂ)) * eChar (-((k : ℝ) * α)) *
            (eChar ((k : ℝ) * θ) * eChar (-((h : ℝ) * θ))) := by ring
      _ = ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) *
            eChar (((k - h : ℤ) : ℝ) * θ) := by rw [hkh, Complex.ofReal_mul]
  simp_rw [hintegrand]
  have hint_inner : ∀ k h : ℤ, IntervalIntegrable
      (fun θ : ℝ => ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) *
        eChar (((k - h : ℤ) : ℝ) * θ)) volume 0 1 := by
    intro k h
    exact (continuous_const.mul
      (continuous_eChar.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  have hint_outer : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), IntervalIntegrable
      (fun θ : ℝ => ∑ h ∈ Finset.Icc (-M) M,
        ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) *
          eChar (((k - h : ℤ) : ℝ) * θ)) volume 0 1 := by
    intro k _
    exact intervalIntegrable_finset_sum_aux _ fun h _ => hint_inner k h
  rw [integral_finset_sum_aux _ hint_outer]
  have hswap :
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ θ : ℝ in (0 : ℝ)..1, ∑ h ∈ Finset.Icc (-M) M,
            ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) *
              eChar (((k - h : ℤ) : ℝ) * θ)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ h ∈ Finset.Icc (-M) M,
          if k = h then ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finset_sum_aux _ (fun h _ => hint_inner k h)]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_eChar_int_unit (k - h)]
    have heq : k - h = 0 ↔ k = h := sub_eq_zero
    by_cases h1 : k = h
    · rw [ite_eq_left (heq.mpr h1), ite_eq_left h1, mul_one]
    · rw [ite_eq_right (mt heq.mp h1), ite_eq_right h1, mul_zero]
  rw [hswap, Finset.sum_comm]
  have hcollapse :
      (∑ h ∈ Finset.Icc (-M) M, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if k = h then ((autocorr N f k * w h : ℝ) : ℂ) * eChar (-((k : ℝ) * α)) else 0) =
        ∑ h ∈ Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((w h * autocorr N f h : ℝ) : ℂ) * eChar (-((h : ℝ) * α)) := by
    have hset : Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ) =
        (Finset.Icc (-M) M).filter (fun h => h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) := rfl
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hmem : h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
    · rw [ite_eq_left hmem, Finset.sum_eq_single h]
      · simp [mul_comm]
      · intro k _ hk
        rw [ite_eq_right hk]
      · intro hnot
        exact absurd hmem hnot
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [ite_eq_right]
      intro heq
      exact hmem (heq ▸ hk)
  rw [hcollapse]
  set S : Finset ℤ := Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hS_neg : ∀ h ∈ S, -h ∈ S := by
    intro h hh
    rw [Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc] at hh ⊢
    omega
  have hneg_sum :
      ∑ h ∈ S, ((w h * autocorr N f h : ℝ) : ℂ) * eChar (-((h : ℝ) * α)) =
        ∑ h ∈ S, ((w h * autocorr N f h : ℝ) : ℂ) * eChar ((h : ℝ) * α) := by
    refine Finset.sum_bij (fun h _ => -h) hS_neg ?_ ?_ ?_
    · intro a _ b _ hab; omega
    · intro b hb
      refine ⟨-b, hS_neg b hb, by simp⟩
    · intro h _
      rw [hw h, autocorr_neg N f h]
      congr 1
      push_cast
      ring
  have htwo :
      2 * ∑ h ∈ S, ((w h * autocorr N f h : ℝ) : ℂ) * eChar (-((h : ℝ) * α)) =
        ∑ h ∈ S, ((w h * autocorr N f h : ℝ) : ℂ) *
          (eChar ((h : ℝ) * α) + eChar (-((h : ℝ) * α))) := by
    conv_lhs =>
      rw [two_mul]
      arg 1
      rw [hneg_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  have hcos :
      ∑ h ∈ S, ((w h * autocorr N f h : ℝ) : ℂ) *
          (eChar ((h : ℝ) * α) + eChar (-((h : ℝ) * α))) =
        2 * ((∑ h ∈ S, w h * autocorr N f h * Real.cos (2 * Real.pi * (h : ℝ) * α) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [eChar_add_eChar_neg_eq_two_cos ((h : ℝ) * α)]
    push_cast
    ring
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h2ne (htwo.trans hcos)

/-- Equivalent shift-kernel form `∫_0^1 ‖S(θ)‖^2 * Ψ(θ - α) dθ`. -/
theorem integral_trigSumNat_mul_trigCosPoly_shift_eq (N : ℕ) (f : ℕ → ℝ) (M : ℤ)
    {w : ℤ → ℝ} (hw : ∀ h, w (-h) = w h) (α : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w (θ - α)) =
      ∑ h ∈ Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ),
        w h * autocorr N f h * Real.cos (2 * Real.pi * (h : ℝ) * α) := by
  have hper : Function.Periodic (fun θ => ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w (θ - α)) 1 := by
    intro θ
    dsimp only
    have h1 : ‖trigSumNat N f (θ + 1)‖ ^ 2 = ‖trigSumNat N f θ‖ ^ 2 :=
      trigSumNat_norm_sq_periodic N f θ
    have h2 : trigCosPoly M w (θ + 1 - α) = trigCosPoly M w (θ - α) := by
      rw [show θ + 1 - α = (θ - α) + 1 by ring]
      exact trigCosPoly_periodic M w (θ - α)
    rw [h1, h2]
  have hshift := hper.intervalIntegral_add_eq 0 α
  rw [zero_add] at hshift
  have hcomp :
      (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f (θ + α)‖ ^ 2 * trigCosPoly M w ((θ + α) - α)) =
        ∫ θ : ℝ in α..(α + 1), ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w (θ - α) := by
    have := intervalIntegral.integral_comp_add_right
      (fun θ => ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w (θ - α)) α (a := (0 : ℝ)) (b := (1 : ℝ))
    simpa [zero_add, add_comm] using this
  have heq :
      (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w (θ - α)) =
        ∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f (θ - (-α))‖ ^ 2 * trigCosPoly M w θ := by
    rw [hshift, ← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [sub_neg_eq_add, add_sub_cancel_right]
  rw [heq, integral_trigSumNat_shift_mul_trigCosPoly_eq N f M hw (-α)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show 2 * Real.pi * (h : ℝ) * (-α) = -(2 * Real.pi * (h : ℝ) * α) by ring, Real.cos_neg]

/-- **Bochner Shift Maximization Inequality**:
For any `f ≥ 0` supported on `Ico 0 N` and any even non-negative-coefficient cosine polynomial `Ψ`,
`∫_0^1 ‖S(θ - α)‖² Ψ(θ) dθ ≤ ∫_0^1 ‖S(θ)‖² Ψ(θ) dθ`. -/
theorem bochner_shift_energy_le (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (M : ℤ) {w : ℤ → ℝ} (hw_nonneg : ∀ h, 0 ≤ w h) (hw_even : ∀ h, w (-h) = w h)
    (α : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f (θ - α)‖ ^ 2 * trigCosPoly M w θ) ≤
      ∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w θ := by
  rw [integral_trigSumNat_shift_mul_trigCosPoly_eq N f M hw_even α]
  have h0 :
      (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w θ) =
        ∑ h ∈ Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ), w h * autocorr N f h := by
    simpa [sub_zero] using integral_trigSumNat_shift_mul_trigCosPoly_eq N f M hw_even 0
  rw [h0]
  refine Finset.sum_le_sum fun h _ => ?_
  have hprod : 0 ≤ w h * autocorr N f h := mul_nonneg (hw_nonneg h) (autocorr_nonneg N hf h)
  calc w h * autocorr N f h * Real.cos (2 * Real.pi * (h : ℝ) * α)
      ≤ w h * autocorr N f h * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) hprod
    _ = w h * autocorr N f h := mul_one _

/-- Equivalent shifted-kernel Bochner maximization:
`∫_0^1 ‖S(θ)‖² Ψ(θ - α) dθ ≤ ∫_0^1 ‖S(θ)‖² Ψ(θ) dθ`. -/
theorem bochner_shift_kernel_energy_le (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (M : ℤ) {w : ℤ → ℝ} (hw_nonneg : ∀ h, 0 ≤ w h) (hw_even : ∀ h, w (-h) = w h)
    (α : ℝ) :
    (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w (θ - α)) ≤
      ∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w θ := by
  rw [integral_trigSumNat_mul_trigCosPoly_shift_eq N f M hw_even α]
  have h0 :
      (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * trigCosPoly M w θ) =
        ∑ h ∈ Finset.Icc (-M) M ∩ Finset.Icc (-(N : ℤ)) (N : ℤ), w h * autocorr N f h := by
    simpa [sub_zero] using integral_trigSumNat_shift_mul_trigCosPoly_eq N f M hw_even 0
  rw [h0]
  refine Finset.sum_le_sum fun h _ => ?_
  have hprod : 0 ≤ w h * autocorr N f h := mul_nonneg (hw_nonneg h) (autocorr_nonneg N hf h)
  calc w h * autocorr N f h * Real.cos (2 * Real.pi * (h : ℝ) * α)
      ≤ w h * autocorr N f h * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) hprod
    _ = w h * autocorr N f h := mul_one _

/-- Splitting the zero-centered `k = 4` Fejér-weighted energy into `|θ| ≤ min (1/Q) (1/2)`
and tail `1/Q < distInt θ` with `(Q/H)^8 / 256` attenuation. -/
theorem integral_trigSumNat_mul_fejerNormQuartic_split_le
    {H : ℕ} (hH : 1 ≤ H) {Q : ℝ} (hQ : 0 < Q) (N : ℕ) (f : ℕ → ℝ) :
    let r : ℝ := min (1 / Q) (1 / 2)
    (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) ≤
      (∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2) +
        (1 / (256 * ((H : ℝ) / Q) ^ 8)) * (∑ n ∈ Finset.Ico 0 N, (f n) ^ 2) := by
  intro r
  have hr_nonneg : 0 ≤ r := le_min (by positivity) (by norm_num)
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  have hS_cont : Continuous (fun θ => ‖trigSumNat N f θ‖ ^ 2) :=
    (continuous_trigSumNat N f).norm.pow 2
  have hΨ_cont : Continuous (fejerNormQuarticKernel H) :=
    continuous_fejerNormQuarticKernel hH
  have hprod_cont : Continuous (fun θ => ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) :=
    hS_cont.mul hΨ_cont
  have hper_prod :
      Function.Periodic (fun θ => ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) 1 := by
    intro θ
    dsimp only
    have h1 : ‖trigSumNat N f (θ + 1)‖ ^ 2 = ‖trigSumNat N f θ‖ ^ 2 :=
      trigSumNat_norm_sq_periodic N f θ
    rw [h1, fejerNormQuarticKernel_periodic H θ]
  have hshift_prod :
      (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) =
        ∫ θ : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ := by
    have h1 := hper_prod.intervalIntegral_add_eq 0 (-1 / 2 : ℝ)
    simpa [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h1
  have hshift_S :
      (∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2) =
        ∫ θ : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖trigSumNat N f θ‖ ^ 2 := by
    have h1 := (trigSumNat_norm_sq_periodic N f).intervalIntegral_add_eq 0 (-1 / 2 : ℝ)
    simpa [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h1
  have hsplit_prod :
      (∫ θ : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) =
        (∫ θ : ℝ in (-1 / 2 : ℝ)..(-r),
            ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) +
          (∫ θ : ℝ in (-r)..r,
            ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) +
          (∫ θ : ℝ in r..(1 / 2 : ℝ),
            ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hprod_cont.intervalIntegrable (μ := volume) (-1 / 2) (-r))
      (hprod_cont.intervalIntegrable (μ := volume) (-r) r)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hprod_cont.intervalIntegrable (μ := volume) (-1 / 2) r)
      (hprod_cont.intervalIntegrable (μ := volume) r (1 / 2))
    rw [← h2, ← h1]
  have hinner :
      (∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) ≤
        ∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (hprod_cont.intervalIntegrable _ _) (hS_cont.intervalIntegrable _ _) ?_
    intro θ _
    calc ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ
        ≤ ‖trigSumNat N f θ‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (fejerNormQuarticKernel_le_one H θ) (sq_nonneg _)
      _ = ‖trigSumNat N f θ‖ ^ 2 := mul_one _
  let C : ℝ := 1 / (256 * ((H : ℝ) / Q) ^ 8)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hS_int_half :
      (∫ θ : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖trigSumNat N f θ‖ ^ 2) =
        ∑ n ∈ Finset.Ico 0 N, (f n) ^ 2 := by
    rw [← hshift_S, integral_trigSumNat_norm_sq_unit]
  have htail_sum :
      (∫ θ : ℝ in (-1 / 2 : ℝ)..(-r),
          ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) +
        (∫ θ : ℝ in r..(1 / 2 : ℝ),
          ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) ≤
        C * (∑ n ∈ Finset.Ico 0 N, (f n) ^ 2) := by
    rw [← hS_int_half]
    have hsplit_S :
        (∫ θ : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖trigSumNat N f θ‖ ^ 2) =
          (∫ θ : ℝ in (-1 / 2 : ℝ)..(-r), ‖trigSumNat N f θ‖ ^ 2) +
            (∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2) +
            (∫ θ : ℝ in r..(1 / 2 : ℝ), ‖trigSumNat N f θ‖ ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hS_cont.intervalIntegrable (μ := volume) (-1 / 2) (-r))
        (hS_cont.intervalIntegrable (μ := volume) (-r) r)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hS_cont.intervalIntegrable (μ := volume) (-1 / 2) r)
        (hS_cont.intervalIntegrable (μ := volume) r (1 / 2))
      rw [← h2, ← h1]
    have hmid_nonneg : 0 ≤ ∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ => sq_nonneg _
    by_cases hQ2 : 1 / Q ≤ 1 / 2
    · have hr_eq : r = 1 / Q := min_eq_left hQ2
      have htail_pt : ∀ θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ),
          1 / Q ≤ |θ| → fejerNormQuarticKernel H θ ≤ C := by
        intro θ hθmem hθge
        have hθ_abs_half : |θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hθmem.1], hθmem.2⟩
        have hdist : distInt θ = |θ| := distInt_eq_abs_of_abs_le_half hθ_abs_half
        have hdist_pos : 0 < distInt θ := by
          rw [hdist]
          exact lt_of_lt_of_le (by positivity) hθge
        have hdec := fejerNormQuarticKernel_le_inv_pow_eight hH hdist_pos
        have hbase : (H : ℝ) / Q ≤ (H : ℝ) * distInt θ := by
          rw [hdist]
          calc (H : ℝ) / Q = (H : ℝ) * (1 / Q) := by ring
            _ ≤ (H : ℝ) * |θ| := mul_le_mul_of_nonneg_left hθge hHpos.le
        have hpow : 256 * ((H : ℝ) / Q) ^ 8 ≤ 256 * ((H : ℝ) * distInt θ) ^ 8 := by
          gcongr
        have hden_pos : 0 < 256 * ((H : ℝ) / Q) ^ 8 := by positivity
        exact hdec.trans (one_div_le_one_div_of_le hden_pos hpow)
      have hleft :
          (∫ θ : ℝ in (-1 / 2 : ℝ)..(-r),
              ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) ≤
            C * ∫ θ : ℝ in (-1 / 2 : ℝ)..(-r), ‖trigSumNat N f θ‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith)
          (hprod_cont.intervalIntegrable _ _)
          ((continuous_const.mul hS_cont).intervalIntegrable _ _) ?_
        intro θ hθ
        have hmem : θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := ⟨hθ.1, hθ.2.trans (by linarith)⟩
        have hθge : 1 / Q ≤ |θ| := by
          rw [← hr_eq, abs_of_nonpos (hθ.2.trans (by linarith))]
          linarith [hθ.2]
        calc ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ
            ≤ ‖trigSumNat N f θ‖ ^ 2 * C :=
              mul_le_mul_of_nonneg_left (htail_pt θ hmem hθge) (sq_nonneg _)
          _ = C * ‖trigSumNat N f θ‖ ^ 2 := mul_comm _ _
      have hright :
          (∫ θ : ℝ in r..(1 / 2 : ℝ),
              ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ) ≤
            C * ∫ θ : ℝ in r..(1 / 2 : ℝ), ‖trigSumNat N f θ‖ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hr_half
          (hprod_cont.intervalIntegrable _ _)
          ((continuous_const.mul hS_cont).intervalIntegrable _ _) ?_
        intro θ hθ
        have hmem : θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := ⟨by linarith [hθ.1], hθ.2⟩
        have hθge : 1 / Q ≤ |θ| := by
          rw [← hr_eq, abs_of_nonneg (hr_nonneg.trans hθ.1)]
          exact hθ.1
        calc ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ
            ≤ ‖trigSumNat N f θ‖ ^ 2 * C :=
              mul_le_mul_of_nonneg_left (htail_pt θ hmem hθge) (sq_nonneg _)
          _ = C * ‖trigSumNat N f θ‖ ^ 2 := mul_comm _ _
      rw [hsplit_S]
      nlinarith
    · have hhalf_lt : 1 / 2 < 1 / Q := lt_of_not_ge hQ2
      have hr_eq : r = 1 / 2 := min_eq_right hhalf_lt.le
      rw [hr_eq, show -(1 / 2 : ℝ) = -1 / 2 by ring]
      simp only [intervalIntegral.integral_same, add_zero]
      have hnonneg : 0 ≤ ∫ θ : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖trigSumNat N f θ‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun θ _ => sq_nonneg _
      exact mul_nonneg hC_nonneg hnonneg
  rw [hshift_prod, hsplit_prod]
  linarith

/-- **Theorem A (`bochner_autocorr_window_energy_le`)**:
Unconditional Bochner non-negative `k = 4` Fejér local energy rigidity:
For any `H ≥ 1`, `Q > 0`, `N : ℕ`, non-negative sequence `f : ℕ → ℝ`, and arbitrary center `α : ℝ`,
the local energy on `[α - 1/(2H), α + 1/(2H)]` is bounded unconditionally by the zero-centered
inner neighbourhood `[-min(1/Q, 1/2), min(1/Q, 1/2)]` plus `(Q/H)^8 / 256` times the L² energy. -/
theorem bochner_autocorr_window_energy_le
    {H : ℕ} (hH : 1 ≤ H) {Q : ℝ} (hQ : 0 < Q) (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (α : ℝ) :
    let r : ℝ := min (1 / Q) (1 / 2)
    (∫ θ : ℝ in (α - 1 / (2 * (H : ℝ)))..(α + 1 / (2 * (H : ℝ))), ‖trigSumNat N f θ‖ ^ 2) ≤
      (Real.pi ^ 8 / 256) *
        ((∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2) +
          (1 / (256 * ((H : ℝ) / Q) ^ 8)) * (∑ n ∈ Finset.Ico 0 N, (f n) ^ 2)) := by
  intro r
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hwin_half : 1 / (2 * (H : ℝ)) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : (2 : ℝ) ≤ 2 * (H : ℝ) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hS_cont : Continuous (fun θ => ‖trigSumNat N f θ‖ ^ 2) :=
    (continuous_trigSumNat N f).norm.pow 2
  have hΨ_cont : Continuous (fejerNormQuarticKernel H) :=
    continuous_fejerNormQuarticKernel hH
  -- Step 1: Shift window `[α - 1/(2H), α + 1/(2H)]` to `[-1/(2H), 1/(2H)]`
  have hshift_win :
      (∫ θ : ℝ in (α - 1 / (2 * (H : ℝ)))..(α + 1 / (2 * (H : ℝ))), ‖trigSumNat N f θ‖ ^ 2) =
        ∫ u : ℝ in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ‖trigSumNat N f (u + α)‖ ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ => ‖trigSumNat N f θ‖ ^ 2) α (a := (-1 / (2 * (H : ℝ)))) (b := (1 / (2 * (H : ℝ))))
    have ha : -1 / (2 * (H : ℝ)) + α = α - 1 / (2 * (H : ℝ)) := by ring
    have hb : 1 / (2 * (H : ℝ)) + α = α + 1 / (2 * (H : ℝ)) := by ring
    rw [ha, hb] at hcomp
    exact hcomp.symm
  -- Step 2: Lower bound 1 ≤ (π^8 / 256) * Ψ(u) on [-1/(2H), 1/(2H)]
  let K : ℝ := Real.pi ^ 8 / 256
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_const : K = ((4 / Real.pi ^ 2) ^ 4)⁻¹ := by
    dsimp [K]
    field_simp
    ring
  have hwin_dom :
      (∫ u : ℝ in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ‖trigSumNat N f (u + α)‖ ^ 2) ≤
        K * ∫ u : ℝ in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
          ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont_left : Continuous (fun u => ‖trigSumNat N f (u + α)‖ ^ 2) :=
      hS_cont.comp (continuous_id.add continuous_const)
    have hcont_right : Continuous (fun u => K * (‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u)) :=
      continuous_const.mul (hcont_left.mul hΨ_cont)
    have hwin_pos : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    have hneg_eq : -1 / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont_left.intervalIntegrable _ _) (hcont_right.intervalIntegrable _ _) ?_
    intro u hu
    have hu_abs : |u| ≤ 1 / (2 * (H : ℝ)) := by
      refine abs_le.mpr ⟨?_, hu.2⟩
      linarith [hu.1]
    have hu_half : |u| ≤ 1 / 2 := hu_abs.trans hwin_half
    have hdist : distInt u ≤ 1 / (2 * (H : ℝ)) := by
      rwa [distInt_eq_abs_of_abs_le_half hu_half]
    have hlow := fejerNormQuarticKernel_lower_on_window hH hdist
    have h1_le : 1 ≤ K * fejerNormQuarticKernel H u := by
      rw [hK_const]
      have hbase_pos : (0 : ℝ) < (4 / Real.pi ^ 2) ^ 4 := by positivity
      calc 1 = ((4 / Real.pi ^ 2) ^ 4)⁻¹ * (4 / Real.pi ^ 2) ^ 4 := by field_simp
        _ ≤ ((4 / Real.pi ^ 2) ^ 4)⁻¹ * fejerNormQuarticKernel H u :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    calc ‖trigSumNat N f (u + α)‖ ^ 2
        = ‖trigSumNat N f (u + α)‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖trigSumNat N f (u + α)‖ ^ 2 * (K * fejerNormQuarticKernel H u) :=
          mul_le_mul_of_nonneg_left h1_le (sq_nonneg _)
      _ = K * (‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u) := by ring
  -- Step 3: Enlarge [-1/(2H), 1/(2H)] to [-1/2, 1/2] and use periodicity to [0, 1]
  have hprod_cont : Continuous (fun u => ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u) :=
    (hS_cont.comp (continuous_id.add continuous_const)).mul hΨ_cont
  have hwin_enlarge :
      (∫ u : ℝ in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
          ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u) ≤
        ∫ u : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u := by
    have hwin_pos : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    have hneg_eq : -1 / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    have hneg_win : -1 / 2 ≤ -1 / (2 * (H : ℝ)) := by linarith
    refine intervalIntegral.integral_mono_interval hneg_win (by linarith) hwin_half
      (Filter.Eventually.of_forall fun u =>
        mul_nonneg (sq_nonneg _) (fejerNormQuarticKernel_nonneg H u))
      (hprod_cont.intervalIntegrable _ _)
  have hper_shift :
      Function.Periodic
        (fun u => ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u) 1 := by
    intro u
    dsimp only
    have h1 : ‖trigSumNat N f ((u + 1) + α)‖ ^ 2 = ‖trigSumNat N f (u + α)‖ ^ 2 := by
      rw [show u + 1 + α = (u + α) + 1 by ring]
      exact trigSumNat_norm_sq_periodic N f (u + α)
    rw [h1, fejerNormQuarticKernel_periodic H u]
  have hper_eq :
      (∫ u : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u) =
        ∫ θ : ℝ in (0 : ℝ)..1,
          ‖trigSumNat N f (θ - (-α))‖ ^ 2 * fejerNormQuarticKernel H θ := by
    have h1 := hper_shift.intervalIntegral_add_eq (-1 / 2 : ℝ) 0
    simp only [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [sub_neg_eq_add]
  -- Step 4: Bochner shift maximization + zero-centered splitting
  have hbochner :
      (∫ θ : ℝ in (0 : ℝ)..1,
          ‖trigSumNat N f (θ - (-α))‖ ^ 2 * fejerNormQuarticKernel H θ) ≤
        ∫ θ : ℝ in (0 : ℝ)..1, ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ := by
    simp_rw [fejerNormQuarticKernel_eq_trigCosPoly hH]
    exact bochner_shift_energy_le N hf (4 * (H : ℤ))
      (fejerNormQuarticWeight_nonneg H) (fejerNormQuarticWeight_even H) (-α)
  have hsplit := integral_trigSumNat_mul_fejerNormQuartic_split_le hH hQ N f
  rw [hshift_win]
  calc (∫ u : ℝ in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ‖trigSumNat N f (u + α)‖ ^ 2)
      ≤ K * ∫ u : ℝ in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
          ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u := hwin_dom
    _ ≤ K * ∫ u : ℝ in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖trigSumNat N f (u + α)‖ ^ 2 * fejerNormQuarticKernel H u :=
        mul_le_mul_of_nonneg_left hwin_enlarge hK_pos.le
    _ = K * ∫ θ : ℝ in (0 : ℝ)..1,
          ‖trigSumNat N f (θ - (-α))‖ ^ 2 * fejerNormQuarticKernel H θ := by rw [hper_eq]
    _ ≤ K * ∫ θ : ℝ in (0 : ℝ)..1,
          ‖trigSumNat N f θ‖ ^ 2 * fejerNormQuarticKernel H θ :=
        mul_le_mul_of_nonneg_left hbochner hK_pos.le
    _ ≤ K * ((∫ θ : ℝ in (-r)..r, ‖trigSumNat N f θ‖ ^ 2) +
          (1 / (256 * ((H : ℝ) / Q) ^ 8)) * (∑ n ∈ Finset.Ico 0 N, (f n) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsplit hK_pos.le

/-- Convenient corollary of Theorem A when `2 ≤ Q` and an explicit inner neighbourhood bound
`∫_{-1/Q}^{1/Q} ‖S(θ)‖² dθ ≤ B_inner` is provided. -/
theorem bochner_autocorr_window_energy_le_of_inner_bound
    {H : ℕ} (hH : 1 ≤ H) {Q : ℝ} (hQ : 2 ≤ Q) (N : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {B_inner : ℝ} (hinner : (∫ θ : ℝ in (-1 / Q)..(1 / Q), ‖trigSumNat N f θ‖ ^ 2) ≤ B_inner)
    (α : ℝ) :
    (∫ θ : ℝ in (α - 1 / (2 * (H : ℝ)))..(α + 1 / (2 * (H : ℝ))), ‖trigSumNat N f θ‖ ^ 2) ≤
      (Real.pi ^ 8 / 256) *
        (B_inner + (1 / (256 * ((H : ℝ) / Q) ^ 8)) * (∑ n ∈ Finset.Ico 0 N, (f n) ^ 2)) := by
  have hQpos : 0 < Q := by linarith
  have hQ2 : 1 / Q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ
  have hr_eq : min (1 / Q) (1 / 2) = 1 / Q := min_eq_left hQ2
  have hmain := bochner_autocorr_window_energy_le hH hQpos N hf α
  dsimp only at hmain
  rw [hr_eq, show -(1 / Q) = -1 / Q by ring] at hmain
  refine hmain.trans ?_
  gcongr

end GoldbachCircleToolkit.BochnerFejerLocalRigidity
