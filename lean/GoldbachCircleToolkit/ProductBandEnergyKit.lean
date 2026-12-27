/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Fourier energy on a finite multiplicative band. The divisor bound is
needed only on the product image. The band may include frequency zero. -/
namespace GoldbachCircleToolkit.ProductBandEnergy
open Finset

variable (V K : Finset ℕ) (F : ℕ → ℂ) {d : ℕ}

/-- Image of the multiplication map, including zero when attained. -/
def band : Finset ℕ := (V ×ˢ K).image (fun p => p.1 * p.2)

/-- Multiplicity inside the specified rectangle. -/
def load (m : ℕ) : ℕ := ((V ×ˢ K).filter fun p => p.1 * p.2 = m).card

/-- Each positive first coordinate determines at most one second coordinate. -/
theorem load_le (hv : ∀ v ∈ V, 0 < v) (m : ℕ) :
    load V K m ≤ (V.filter fun v => v ∣ m).card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    obtain ⟨hs, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp hs).1, p.2, he.symm⟩
  · intro p hp q hq he
    obtain ⟨hs, ep⟩ := mem_filter.mp hp
    have eq := (mem_filter.mp hq).2
    refine Prod.ext he (Nat.eq_of_mul_eq_mul_left (hv p.1 (mem_product.mp hs).1) ?_)
    exact ep.trans (eq.symm.trans (congrArg (fun a => a * q.2) he.symm))

/-- Group squared norms by the exact product multiplicity. -/
theorem energy_eq :
    (∑ v ∈ V, ∑ k ∈ K, ‖F (v * k)‖ ^ 2) =
      ∑ m ∈ band V K, (load V K m : ℝ) * ‖F m‖ ^ 2 := by
  have cover : ∀ p ∈ V ×ˢ K, p.1 * p.2 ∈ band V K :=
    fun p hp => mem_image.mpr ⟨p, hp, rfl⟩
  rw [← sum_product', ← sum_fiberwise_of_maps_to cover (fun p => ‖F (p.1 * p.2)‖ ^ 2)]
  refine sum_congr rfl fun m _ => ?_
  unfold load
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

/-- Bound multiplicity only for frequencies actually sampled. -/
theorem energy (hv : ∀ v ∈ V, 0 < v)
    (hd : ∀ m ∈ band V K, (V.filter fun v => v ∣ m).card ≤ d) :
    (∑ v ∈ V, ∑ k ∈ K, ‖F (v * k)‖ ^ 2) ≤
      (d : ℝ) * ∑ m ∈ band V K, ‖F m‖ ^ 2 := by
  rw [energy_eq, mul_sum]
  exact sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((load_le V K hv m).trans (hd m hm))) (sq_nonneg _)

/-- Contractive masks may depend on both coordinates. -/
theorem multiplier (a : ℕ → ℕ → ℂ) (ha : ∀ v ∈ V, ∀ k ∈ K, ‖a v k‖ ≤ 1)
    (hv : ∀ v ∈ V, 0 < v)
    (hd : ∀ m ∈ band V K, (V.filter fun v => v ∣ m).card ≤ d) :
    (∑ v ∈ V, ∑ k ∈ K, ‖a v k * F (v * k)‖ ^ 2) ≤
      (d : ℝ) * ∑ m ∈ band V K, ‖F m‖ ^ 2 := by
  refine le_trans ?_ (energy V K F hv hd)
  refine sum_le_sum fun v h => sum_le_sum fun k hk =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (ha v h k hk) (norm_nonneg _)).trans_eq (one_mul _)

section Crowding


variable {I Y : Type*} (s : Finset I) (t : Finset Y)
    (a b : I → Y → ℝ) (c : Y → ℝ) (w : I → Y → ℝ) {D : ℝ}
    (ha : ∀ y ∈ t, ∀ i ∈ s, 0 ≤ a i y)
    (hc : ∀ y ∈ t, ∀ i ∈ s, a i y ≤ c y)
    (hw : ∀ y ∈ t, ∑ i ∈ s, w i y ^ 2 ≤ D)

include ha hc hw

/-- Charge the common pointwise envelope once per sample. -/
theorem weighted_energy :
    ∑ y ∈ t, ∑ i ∈ s, (w i y * a i y) ^ 2 ≤ D * ∑ y ∈ t, c y ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw y hy) (sq_nonneg (c y)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ha y hy i hi) (hc y hy i hi) 2) (sq_nonneg _)

/-- Neither the weights w nor the second factor b need a sign condition. -/
theorem bilinear_bound :
    (∑ y ∈ t, ∑ i ∈ s, w i y * a i y * b i y) ^ 2 ≤
      D * (∑ y ∈ t, c y ^ 2) * ∑ y ∈ t, ∑ i ∈ s, b i y ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weighted_energy s t a c w ha hc hw)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (t ×ˢ s)
    (fun p => w p.2 p.1 * a p.2 p.1) (fun p => b p.2 p.1)

/-- A pointwise absolute majorant also bounds signed totals. -/
theorem signed_bound (f : I → Y → ℝ)
    (hf : ∀ y ∈ t, ∀ i ∈ s, |f i y| ≤ w i y * a i y * b i y) :
    (∑ y ∈ t, ∑ i ∈ s, f i y) ^ 2 ≤
      D * (∑ y ∈ t, c y ^ 2) * ∑ y ∈ t, ∑ i ∈ s, b i y ^ 2 := by
  refine le_trans ?_ (bilinear_bound s t a b c w ha hc hw)
  rw [← sq_abs (∑ y ∈ t, ∑ i ∈ s, f i y)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hf y hy))

end Crowding



/-- Use the same frequency band for all labels, allowing masks that depend on both
indices. The upper bound on the product multiplicity is only needed on the image. -/
theorem common_band {Y : Type*} (V K : Finset ℕ) (t : Finset Y)
    (a b w : ℕ → Y → ℝ) (c : Y → ℝ) (F : ℕ → ℂ) (φ : ℕ → ℕ → ℂ)
    {d : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ v ∈ V, 0 < v)
    (hd : ∀ m ∈ band V K, (V.filter fun v => v ∣ m).card ≤ d)
    (hφ : ∀ v ∈ V, ∀ k ∈ K, ‖φ v k‖ ≤ 1)
    (ha : ∀ y ∈ t, ∀ v ∈ V, 0 ≤ a v y)
    (hc : ∀ y ∈ t, ∀ v ∈ V, a v y ≤ c y)
    (hw : ∀ y ∈ t, ∑ v ∈ V, w v y ^ 2 ≤ D)
    (hb : (∑ y ∈ t, ∑ v ∈ V, b v y ^ 2) ≤
        ∑ v ∈ V, ∑ k ∈ K, ‖φ v k * F (v * k)‖ ^ 2) :
    (∑ y ∈ t, ∑ v ∈ V, w v y * a v y * b v y) ^ 2 ≤
       D * (∑ y ∈ t, c y ^ 2) *
        ((d : ℝ) * ∑ m ∈ band V K, ‖F m‖ ^ 2) := by
  refine (bilinear_bound V t a b c w ha hc hw).trans ?_
  exact mul_le_mul_of_nonneg_left (hb.trans
    (multiplier V K F φ hφ hv hd))
    (mul_nonneg hD (sum_nonneg fun _ _ => sq_nonneg _))

end GoldbachCircleToolkit.ProductBandEnergy
