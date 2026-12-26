/- Copyright (c) 2026 ZanyDReam. OpenAI Codex assisted. Released under Apache-2.0. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Control phase lists by cubic harmonic tests, finite group averages and weighted triangle inequalities. Quantify the effect of deleting values from finite samples.
-/
namespace GoldbachCircleToolkit.PhaseSievePacking

/-! Packing pointwise two-phase functions by their ordered pair products. -/
namespace PhasePacking
open Finset
open scoped ComplexConjugate

/-- The four possible outputs are 1, -1, I and -I. -/
theorem decode {x y u v : ℂ} (hx : x = 1 ∨ x = Complex.I)
    (hy : y = 1 ∨ y = Complex.I) (hu : u = 1 ∨ u = Complex.I)
    (hv : v = 1 ∨ v = Complex.I) (he : x * y ^ 2 = u * v ^ 2) :
    x = u ∧ y = v := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    norm_num [Complex.I_sq] at hr <;> norm_num [Complex.I_sq] at hi <;> simp

variable {ι : Type*}

/-- Only the family must be finite, not the coordinate set. -/
theorem injOn (B : Finset (ι → ℂ)) (hB : ∀ x ∈ B, ∀ i, x i = 1 ∨ x i = Complex.I) :
    Set.InjOn (fun p : (ι → ℂ) × (ι → ℂ) => p.1 * p.2 ^ 2) ↑(B ×ˢ B) := by
  intro p hp q hq he
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  obtain ⟨h₃, h₄⟩ := mem_product.mp hq
  have h (i : ι) := decode (hB p.1 h₁ i) (hB p.2 h₂ i)
    (hB q.1 h₃ i) (hB q.2 h₄ i) (congrFun he i)
  exact Prod.ext (funext fun i => (h i).1) (funext fun i => (h i).2)

theorem card_sq_le (B H : Finset (ι → ℂ))
    (hB : ∀ x ∈ B, ∀ i, x i = 1 ∨ x i = Complex.I)
    (hH : ∀ x ∈ B, ∀ y ∈ B, x * y ^ 2 ∈ H) :
    B.card ^ 2 ≤ H.card := by
  rw [sq, ← card_product]
  exact card_le_card_of_injOn _ (fun p hp =>
    hH p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2) (injOn B hB)

/-- The constant one is shared by the family and its conjugate. -/
theorem card_union_conj_le [DecidableEq (ι → ℂ)] (B : Finset (ι → ℂ)) (h1 : 1 ∈ B) :
    (B ∪ B.image (fun x i => conj (x i))).card ≤ 2 * B.card - 1 := by
  let C := B.image (fun x i => conj (x i))
  have hc : C.card ≤ B.card := card_image_le
  have hmem : (1 : ι → ℂ) ∈ C := mem_image.mpr ⟨1, h1, by funext i; simp⟩
  have hi : 0 < (B ∩ C).card := card_pos.mpr ⟨1, mem_inter.mpr ⟨h1, hmem⟩⟩
  have hu := card_union_add_card_inter B C
  change (B ∪ C).card ≤ _
  omega

end PhasePacking

/-! One phase fixed by the observed pair, shared by every prediction and target. -/
namespace LocalWitness
open scoped ComplexConjugate

noncomputable def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

/-- The direction of a complex observation is a unit, with the direction at zero
chosen to be one. Compare GoldbachCircleToolkit.norm_phase in FejerSamplingKit,
where the input is a real angle and the map is the additive character. -/
theorem phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [phase, hz]
  · simp [phase, hz, norm_ne_zero_iff.mpr hz]

theorem phase_factor (z : ℂ) : (‖z‖ : ℂ) * phase z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [phase, ite_eq_right hz, mul_div_cancel₀ _ hn]

noncomputable def witness (U V : ℂ) : ℂ := phase V * conj (phase U)

theorem witness_unit (U V : ℂ) : ‖witness U V‖ = 1 := by
  simp [witness, phase_unit]

/-- The phase determined by the observed pair realizes the modulus gap, also at zero. -/
theorem residual (U V : ℂ) : ‖V - U * witness U V‖ = |‖V‖ - ‖U‖| := by
  have hc : U * conj (phase U) = (‖U‖ : ℂ) := by
    calc
      _ = ((‖U‖ : ℂ) * phase U) * conj (phase U) := by rw [phase_factor]
      _ = _ := by simp [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_unit]
  have he : V - U * witness U V = ((‖V‖ - ‖U‖ : ℝ) : ℂ) * phase V := by
    rw [Complex.ofReal_sub, sub_mul, phase_factor, witness, mul_comm (phase V),
      ← mul_assoc, hc]
  rw [he, norm_mul, phase_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Use the same observed phase for all tests and charge both fitting errors. -/
theorem local_bound (U V γ f e : ℂ) (hγ : ‖γ‖ = 1) (he : ‖e‖ = 1) :
    ‖U‖ ^ 2 * ‖witness U V * γ - e‖ ^ 2 ≤
      8 * (‖V - U * f‖ ^ 2 + ‖U‖ ^ 2 * ‖f * γ - e‖ ^ 2) := by
  have hmin : ‖V - U * witness U V‖ ≤ ‖V * γ - U * e‖ := by
    rw [residual]
    simpa only [norm_mul, hγ, he, mul_one] using abs_norm_sub_norm_le (V * γ) (U * e)
  have ht : ‖U * (witness U V * γ - e)‖ ≤ 2 * ‖V * γ - U * e‖ := by
    have hb := norm_sub_le (V * γ - U * e) ((V - U * witness U V) * γ)
    rw [show V * γ - U * e - (V - U * witness U V) * γ =
      U * (witness U V * γ - e) by ring, norm_mul (V - U * witness U V), hγ, mul_one] at hb
    linarith only [hb, hmin]
  have hd : ‖V * γ - U * e‖ ≤ ‖V - U * f‖ + ‖U‖ * ‖f * γ - e‖ := by
    have hb := norm_add_le ((V - U * f) * γ) (U * (f * γ - e))
    rw [show (V - U * f) * γ + U * (f * γ - e) = V * γ - U * e by ring,
      norm_mul, hγ, mul_one, norm_mul] at hb
    exact hb
  rw [← mul_pow, ← norm_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ht.trans
    (mul_le_mul_of_nonneg_left hd zero_le_two)) 2).trans ?_
  linarith only [sq_nonneg (‖V - U * f‖ - ‖U‖ * ‖f * γ - e‖)]

end LocalWitness

/-! Quadratic and cubic local weights on the unit circle. -/
namespace LocalCaps

noncomputable def P2 (m : ℝ) (z : ℂ) : ℝ :=
  1 / 2 + m * z.re + (z ^ 2).re / 4

noncomputable def P3 (m : ℝ) (z : ℂ) : ℝ :=
  1 / 2 + (m / 4) * (3 * z.re - (z ^ 3).re)

variable (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1) (z : ℂ) (hz : ‖z‖ = 1)

include hz in
private theorem unit : z.re * z.re + z.im * z.im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]

include hm2 hz in
theorem P2_factor : P2 m z = (z.re + m) ^ 2 / 2 := by
  unfold P2
  rw [sq, Complex.mul_re]
  linarith only [unit z hz, hm2]

include hm2 hz in
theorem P2_nonneg : 0 ≤ P2 m z := by
  rw [P2_factor m hm2 z hz]
  exact div_nonneg (sq_nonneg _) zero_le_two

include hm2 hz in
theorem P2_gap : 1 - P2 m z = (m - z.re) * (z.re + 3 * m) / 2 := by
  rw [P2_factor m hm2 z hz]
  linarith only [hm2]

include hm2 hz in
/-- Bound the quadratic cap error linearly in the displacement of the real part. -/
theorem P2_error : |1 - P2 m z| ≤ 2 * |z.re - m| := by
  have hm1 : |m| ≤ 1 := abs_le_of_sq_le_sq (by linarith only [hm2]) zero_le_one
  have hr := (Complex.abs_re_le_norm z).trans_eq hz
  have hh : |z.re + 3 * m| ≤ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith only [hr, hm1]
  rw [P2_gap m hm2 z hz, abs_div, abs_mul, abs_sub_comm m, show |(2 : ℝ)| = 2 by norm_num]
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg (z.re - m))]

include hm2 hz in
theorem P3_gap : 1 - P3 m z = m * (z.re - m) ^ 2 * (z.re + 2 * m) := by
  unfold P3
  rw [pow_succ, sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  linarith only [congrArg (fun u : ℝ => m * z.re * u) (unit z hz),
    congrArg (fun u : ℝ => m * z.re * u) hm2,
    congrArg (fun u : ℝ => u ^ 2) hm2]

include hm2 hz in
theorem P3_factor : P3 m z = m * (z.re + m) ^ 2 * (2 * m - z.re) := by
  linarith only [P3_gap m hm2 z hz, congrArg (fun u : ℝ => u ^ 2) hm2]

include hm hm2 hz in
theorem P3_nonneg : 0 ≤ P3 m z := by
  have h1 : 1 ≤ 2 * m :=
    le_of_sq_le_sq (by linarith only [hm2]) (by linarith only [hm])
  rw [P3_factor m hm2 z hz]
  exact mul_nonneg (mul_nonneg hm (sq_nonneg _))
    (sub_nonneg.mpr ((Complex.re_le_norm z).trans (hz.le.trans h1)))

include hm hm2 hz in
theorem P3_le_one : P3 m z ≤ 1 := by
  have h1 : 1 ≤ 2 * m :=
    le_of_sq_le_sq (by linarith only [hm2]) (by linarith only [hm])
  have hr := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans_eq hz)
  apply sub_nonneg.mp
  rw [P3_gap m hm2 z hz]
  exact mul_nonneg (mul_nonneg hm (sq_nonneg _)) (by linarith only [hr, h1])

include hm hm2 hz in
/-- The cubic cap has quadratic contact at the target real part. -/
theorem P3_error : |1 - P3 m z| ≤ 2 * (z.re - m) ^ 2 := by
  have hm1 : m ≤ 1 := le_of_sq_le_sq (by linarith only [hm2]) zero_le_one
  have hr := (Complex.re_le_norm z).trans_eq hz
  rw [abs_of_nonneg (sub_nonneg.mpr (P3_le_one m hm hm2 z hz)), P3_gap m hm2 z hz,
    mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hr hm, hm2, hm1]

include hm2 hz in
theorem exact_at (hr : z.re = m) : P2 m z = 1 ∧ P3 m z = 1 := by
  have h₂ := P2_gap m hm2 z hz
  have h₃ := P3_gap m hm2 z hz
  rw [hr, sub_self, zero_mul, zero_div] at h₂
  rw [hr, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at h₃
  exact ⟨(sub_eq_zero.mp h₂).symm, (sub_eq_zero.mp h₃).symm⟩

end LocalCaps

/-! A fourth-harmonic cutoff applied to the cubic cap. -/
namespace CubicCap
open LocalCaps
open scoped ComplexConjugate

noncomputable def Q (m : ℝ) (z : ℂ) : ℝ :=
  P3 m z * ((1 - (z ^ 4).re) / 2)

variable (m : ℝ) (hm : 0 ≤ m) (hm2 : 2 * m ^ 2 = 1) (z : ℂ) (hz : ‖z‖ = 1)

include hz in
theorem product (a b : ℕ) :
    2 * (z ^ (a + b)).re * (z ^ a).re = (z ^ (a + b + a)).re + (z ^ b).re := by
  have he : z ^ (a + b) * conj (z ^ a) = z ^ b := by
    rw [Nat.add_comm a b, pow_add, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  rw [pow_add (z) (a + b) a, ← he]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

include hz in
theorem fourth : (1 - (z ^ 4).re) / 2 = 1 - (2 * z.re ^ 2 - 1) ^ 2 := by
  have h := product z hz 1 0
  have h' := product z hz 2 0
  norm_num at h h'
  have he : 2 * z.re ^ 2 - 1 = (z ^ 2).re := by linarith only [h]
  rw [he]
  linarith only [h']

include hm hm2 hz in
theorem nonneg : 0 ≤ Q m z := by
  have hr : (z ^ 4).re ≤ 1 := (Complex.re_le_norm _).trans_eq (by rw [norm_pow, hz, one_pow])
  exact mul_nonneg (P3_nonneg m hm hm2 z hz) (div_nonneg (sub_nonneg.mpr hr) zero_le_two)

include hm hm2 hz in
/-- The fourth-harmonic cutoff keeps a quadratic error with constant eighteen. -/
theorem error : 1 - Q m z ≤ 18 * (z.re - m) ^ 2 := by
  have hm1 : m ≤ 1 := le_of_sq_le_sq (by linarith only [hm2]) zero_le_one
  have hr := (Complex.abs_re_le_norm z).trans_eq hz
  have hb : (z.re + m) ^ 2 ≤ 4 := by
    have h : |z.re + m| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hm]
      linarith
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    linarith only [hs]
  have hf : (2 * z.re ^ 2 - 1) ^ 2 ≤ 16 * (z.re - m) ^ 2 := by
    rw [show 2 * z.re ^ 2 - 1 = 2 * (z.re - m) * (z.re + m) by linarith only [hm2],
      mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (z.re - m))]
  have hp := (le_abs_self _).trans (P3_error m hm hm2 z hz)
  have hc := mul_le_of_le_one_left (sq_nonneg (2 * z.re ^ 2 - 1)) (P3_le_one m hm hm2 z hz)
  rw [Q, fourth z hz]
  linarith only [hc, hp, hf]

include hz in
/-- Resolve the cutoff into its constant term and harmonics of orders one, three, four, five and seven. -/
theorem expansion :
    Q m z = 1 / 4 + m / 16 * (7 * z.re - 5 * (z ^ 3).re -
      3 * (z ^ 5).re + (z ^ 7).re) - (z ^ 4).re / 4 := by
  have h := product z hz 1 3
  have h' := product z hz 3 1
  norm_num at h h'
  unfold Q P3
  linarith only [congrArg (fun u : ℝ => m * u) h, congrArg (fun u : ℝ => m * u) h']

include hm hm2 hz in
theorem cubic_bound : 1 / 4 - 5 * m / 16 * (z ^ 3).re ≤ 19 / 40 := by
  have hm' : m ≤ 18 / 25 := le_of_sq_le_sq (by linarith only [hm2]) (by norm_num)
  have hr := (neg_le_abs (z ^ 3).re).trans (Complex.abs_re_le_norm _)
  rw [norm_pow, hz, one_pow] at hr
  linarith only [hm', mul_le_mul_of_nonneg_left hr hm]

end CubicCap

/-! A triangle obstruction for squared real correlations of unit phases. -/
namespace OddTriangle
open Finset
open scoped ComplexConjugate

private theorem unit_mul (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one]

private theorem double_angle (z : ℂ) (h : ‖z‖ = 1) :
    (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
  have he := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, h] at he
  rw [sq, Complex.mul_re]
  linarith only [he]

variable (a b c : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (habc : a * b * c = 1)

include ha hb hc habc in
/-- Express the excess over the triangle bound as an exact squared norm. -/
theorem identity :
    ‖1 + a ^ 2 + conj (b ^ 2)‖ ^ 2 =
      4 * (a.re ^ 2 + b.re ^ 2 + c.re ^ 2) - 3 := by
  have he : a * b = conj c := by
    calc
      _ = a * b * (c * conj c) := by rw [unit_mul c hc, mul_one]
      _ = _ := by rw [← mul_assoc, habc, one_mul]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_add,
    Complex.normSq_conj, Complex.normSq_one, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_pow, norm_pow, ha, hb, one_pow, one_pow,
    one_mul, Complex.conj_re, starRingEnd_self_apply, add_mul, one_mul,
    ← mul_pow, he, ← map_pow, Complex.add_re, Complex.conj_re,
    double_angle a ha, double_angle b hb, double_angle c hc]
  linarith

include ha hb hc habc in
theorem triangle : 3 / 4 ≤ a.re ^ 2 + b.re ^ 2 + c.re ^ 2 := by
  linarith only [identity a b c ha hb hc habc, sq_nonneg ‖1 + a ^ 2 + conj (b ^ 2)‖]

include ha hb hc in
theorem phases : 3 / 4 ≤ (a * conj b).re ^ 2 + (b * conj c).re ^ 2 + (c * conj a).re ^ 2 := by
  apply triangle <;> try simp [ha, hb, hc]
  calc
    _ = (a * conj a) * (b * conj b) * (c * conj c) := by ac_rfl
    _ = _ := by rw [unit_mul a ha, unit_mul b hb, unit_mul c hc, one_mul, one_mul]

variable {ι : Type*} (S : Finset ι) (w : ι → ℝ) (x y z : ι → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hx : ∀ i ∈ S, ‖x i‖ = 1)
    (hy : ∀ i ∈ S, ‖y i‖ = 1) (hz : ∀ i ∈ S, ‖z i‖ = 1)
    (hxyz : ∀ i ∈ S, x i * y i * z i = 1)

noncomputable def loss : ℝ := ∑ i ∈ S, w i * (x i).re ^ 2

include hw hx hy hz hxyz in
theorem weighted :
    3 / 4 * ∑ i ∈ S, w i ≤ loss S w x + loss S w y + loss S w z := by
  unfold loss
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add, ← mul_add, mul_comm (3 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (triangle _ _ _ (hx i hi) (hy i hi) (hz i hi) (hxyz i hi)) (hw i hi)

include hw hx hy hz hxyz in
theorem one_large :
    (∑ i ∈ S, w i) / 4 ≤ loss S w x ∨
    (∑ i ∈ S, w i) / 4 ≤ loss S w y ∨
    (∑ i ∈ S, w i) / 4 ≤ loss S w z := by
  by_contra! h
  linarith only [weighted S w x y z hw hx hy hz hxyz, h.1, h.2.1, h.2.2]

include hw hx hy hz in
/-- Three unit phases incur total real-square loss at least three quarters of the measure. -/
theorem weighted_phases :
    3 / 4 * ∑ i ∈ S, w i ≤ loss S w (fun i => x i * conj (y i)) +
      loss S w (fun i => y i * conj (z i)) + loss S w (fun i => z i * conj (x i)) := by
  unfold loss
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add, ← mul_add, mul_comm (3 / 4 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (phases _ _ _ (hx i hi) (hy i hi) (hz i hi)) (hw i hi)

end OddTriangle

/-! A nonnegative cubic on the unit circle and its weighted second-moment consequence. -/
namespace PhasePolynomial
open Finset

noncomputable def P (z : ℂ) : ℝ := z.re ^ 2 * (1 - z.re)

variable (z : ℂ) (hz : ‖z‖ = 1)

theorem add_re : P z + z.re = z.re ^ 2 + z.re * (1 - z.re ^ 2) := by
  unfold P
  ring

include hz

theorem nonneg : 0 ≤ P z :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((Complex.re_le_norm z).trans_eq hz))

theorem unit_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
  simpa only [Complex.normSq_apply, pow_two, hz, one_mul] using
    (Complex.normSq_eq_norm_sq z).trans (by rw [hz, one_pow])

theorem expansion :
    P z = 1 / 2 + (z ^ 2).re / 2 - 3 * z.re / 4 - (z ^ 3).re / 4 := by
  unfold P
  rw [pow_succ z 2, pow_two z]
  simp only [Complex.mul_re, Complex.mul_im]
  linarith only [unit_sq z hz, congrArg (fun a => z.re * a) (unit_sq z hz)]

theorem at_one : P z ≤ ‖z - 1‖ ^ 2 / 2 := by
  have h : ‖z - 1‖ ^ 2 / 2 = 1 - z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    linarith only [unit_sq z hz]
  rw [h]
  exact mul_le_of_le_one_left (sub_nonneg.mpr ((Complex.re_le_norm z).trans_eq hz))
    (by linarith only [unit_sq z hz, sq_nonneg z.im])

theorem at_imaginary (r : ℂ) (hr : r.re = 0) : P z ≤ 2 * ‖z - r‖ ^ 2 := by
  have h := Complex.abs_re_le_norm (z - r)
  rw [Complex.sub_re, hr, sub_zero] at h
  have hx := (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans_eq hz)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  rw [P, mul_comm]
  exact mul_le_mul (by linarith only [hx]) hs (sq_nonneg _) zero_le_two

/-- Squared distance to any of the three allowed vertices bounds the cubic cost. -/
theorem distance_le (r : ℂ) (hr : r = 1 ∨ r = Complex.I ∨ r = -Complex.I) :
    P z ≤ 2 * ‖z - r‖ ^ 2 := by
  rcases hr with rfl | rfl | rfl
  · linarith only [at_one z hz, sq_nonneg ‖z - 1‖]
  · exact at_imaginary z hz _ Complex.I_re
  · exact at_imaginary z hz _ (by simp)

theorem error_sq : (z.re ^ 2 - z.re) ^ 2 ≤ 2 * P z := by
  have hx := (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans_eq hz)
  calc
    _ = (1 - z.re) * P z := by unfold P; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hx]) (nonneg z hz)

theorem second_le : z.re ^ 2 ≤ z.re + Real.sqrt (2 * P z) :=
  sub_le_iff_le_add'.mp (Real.le_sqrt_of_sq_le (error_sq z hz))

omit hz in
/-- Bound the second moment of the real part from its mean and the weighted cubic cost. -/
theorem weighted_second {I : Type*} (S : Finset I) (w : I → ℝ) (f : I → ℂ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ i ∈ S, ‖f i‖ = 1) :
    (∑ i ∈ S, w i * (f i).re ^ 2) ≤ (∑ i ∈ S, w i * (f i).re) +
      Real.sqrt (∑ i ∈ S, w i) * Real.sqrt (2 * ∑ i ∈ S, w i * P (f i)) := by
  refine le_trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (second_le (f i) (hf i hi)) (hw i hi)) ?_
  simp only [mul_add, sum_add_distrib]
  refine add_le_add le_rfl ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * Real.sqrt (2 * P (f i)))
  have ha : (∑ i ∈ S, Real.sqrt (w i) ^ 2) = ∑ i ∈ S, w i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hb : (∑ i ∈ S, (Real.sqrt (w i) * Real.sqrt (2 * P (f i))) ^ 2) =
      2 * ∑ i ∈ S, w i * P (f i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_pow, Real.sq_sqrt (hw i hi),
      Real.sq_sqrt (mul_nonneg zero_le_two (nonneg _ (hf i hi))), mul_left_comm]
  rw [ha, hb] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) h
  rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]

end PhasePolynomial

/-! Two branches of the finite Haar average of the cubic obstruction. -/
namespace HaarObstruction
open Finset PhasePolynomial

variable {G : Type*} [Group G] [Fintype G] (η : G →* ℂ) (c : ℂ)

theorem character_sum (hη : η ≠ 1) : ∑ g, η g = 0 := by
  by_contra hs
  apply hη
  ext g
  apply mul_right_cancel₀ hs
  change η g * (∑ x, η x) = 1 * (∑ x, η x)
  rw [one_mul, mul_sum]
  simp only [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) η

theorem real_sum (hη : η ≠ 1) : ∑ g, (c * η g).re = 0 := by
  rw [← Complex.re_sum, ← mul_sum, character_sum η hη, mul_zero, Complex.zero_re]

/-- A nontrivial character with nontrivial square has average cubic cost at least one quarter. -/
theorem nonquadratic (hη : η ≠ 1) (h₂ : η ^ 2 ≠ 1)
    (hu : ∀ g, ‖η g‖ = 1) (hc : ‖c‖ = 1) :
    (Fintype.card G : ℝ) / 4 ≤ ∑ g, P (c * η g) := by
  have hsq : ∑ g, ((c * η g) ^ 2).re = 0 := by
    simpa only [mul_pow, MonoidHom.pow_apply] using real_sum (η ^ 2) (c ^ 2) h₂
  calc
    _ = ∑ g, (1 / 4 + ((c * η g) ^ 2).re / 2 - 3 * (c * η g).re / 4) := by
      simp only [div_eq_mul_inv]
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hsq, ← sum_mul, ← mul_sum,
        real_sum η c hη, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun g _ => ?_
      have hz : ‖c * η g‖ = 1 := by rw [norm_mul, hu, hc, one_mul]
      have he := Complex.re_le_norm ((c * η g) ^ 3)
      rw [norm_pow, hz, one_pow] at he
      rw [expansion _ hz]
      linarith only [he]

/-- For a nontrivial quadratic character the average is exactly the squared real part of its coefficient. -/
theorem quadratic (hη : η ≠ 1) (h₂ : η ^ 2 = 1) :
    ∑ g, P (c * η g) = (Fintype.card G : ℝ) * c.re ^ 2 := by
  have hsq (g : G) : (c * η g).re ^ 2 = c.re ^ 2 := by
    have he : η g ^ 2 = 1 := by
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using DFunLike.congr_fun h₂ g
    rcases sq_eq_one_iff.mp he with h | h <;> simp [h]
  simp only [P, hsq]
  rw [← mul_sum, sum_sub_distrib, real_sum η c hη, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sub_zero, mul_comm]

theorem quadratic_avg (hη : η ≠ 1) (h₂ : η ^ 2 = 1) :
    (∑ g, P (c * η g)) / (Fintype.card G : ℝ) = c.re ^ 2 := by
  rw [quadratic η c hη h₂, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne']

end HaarObstruction

/-! A cardinality obstruction for phase lists with independent edge characters. -/
namespace HaarTriangle
open PhasePolynomial HaarObstruction
open scoped ComplexConjugate

variable {G : Type*} [Group G] [Fintype G]

noncomputable def edge (η : G →* ℂ) (a b : ℂ) : ℝ :=
  (∑ g, P (a * conj b * η g)) / (Fintype.card G : ℝ)

theorem edge_le (η : G →* ℂ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hη : η ≠ 1) (hu : ∀ g, ‖η g‖ = 1) (h : 1 / 4 ≤ (a * conj b).re ^ 2) :
    1 / 4 ≤ edge η a b := by
  unfold edge
  by_cases h₂ : η ^ 2 = 1
  · rwa [quadratic_avg η _ hη h₂]
  · rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card G : ℝ))]
    rw [one_div, inv_mul_eq_div]
    exact nonquadratic η _ hη h₂ hu (by simp [ha, hb])

/-- Only the three underlying phases have to be coherent. -/
theorem one_large (a b c : ℂ) (η θ χ : G →* ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hη : η ≠ 1) (hθ : θ ≠ 1) (hχ : χ ≠ 1)
    (uη : ∀ g, ‖η g‖ = 1) (uθ : ∀ g, ‖θ g‖ = 1) (uχ : ∀ g, ‖χ g‖ = 1) :
    1 / 4 ≤ edge η a b ∨ 1 / 4 ≤ edge θ b c ∨ 1 / 4 ≤ edge χ c a := by
  rcases le_or_gt (1 / 4 : ℝ) ((a * conj b).re ^ 2) with h | h
  · exact Or.inl (edge_le η a b ha hb hη uη h)
  right
  rcases le_or_gt (1 / 4 : ℝ) ((b * conj c).re ^ 2) with k | k
  · exact Or.inl (edge_le θ b c hb hc hθ uθ k)
  exact Or.inr (edge_le χ c a hc ha hχ uχ
    (by linarith only [OddTriangle.phases a b c ha hb hc, h, k]))

/-- Pairwise character costs strictly below one quarter allow at most two labels. -/
theorem card_le_two {I : Type*} [Fintype I] (z : I → ℂ) (η : I → I → G →* ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hη : ∀ i j, i ≠ j → η i j ≠ 1)
    (hu : ∀ i j, i ≠ j → ∀ g, ‖η i j g‖ = 1)
    (h : ∀ i j, i ≠ j → edge (η i j) (z i) (z j) < 1 / 4) :
    Fintype.card I ≤ 2 := by
  by_contra! hn
  obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.mp hn
  have hki := Ne.symm hik
  exact (one_large _ _ _ _ _ _ (hz i) (hz j) (hz k)
    (hη i j hij) (hη j k hjk) (hη k i hki) (hu i j hij) (hu j k hjk) (hu k i hki)).elim
      (not_le.mpr (h i j hij)) (fun q => q.elim (not_le.mpr (h j k hjk)) (not_le.mpr (h k i hki)))

end HaarTriangle

/-! Packing a family whose high labels repel inside each low square class. -/
namespace ColorPacking
open Finset
open scoped ComplexConjugate

variable {ι L H R : Type*} [Fintype ι]
    (lowSquare : ι → L) (high : ι → H) (lowRoot : ι → R) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ = 1)
    (hsep : ∀ i j, lowSquare i = lowSquare j → high i ≠ high j →
      (z i * conj (z j)).re ^ 2 < 1 / 4)
    (hinj : Function.Injective (fun i => (lowSquare i, high i, lowRoot i)))

include hz hsep in
theorem high_card [DecidableEq L] [DecidableEq H] (l : L) :
    ((univ.filter (fun i => lowSquare i = l)).image high).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hc
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_filter.mp hj).2
  have hk' := (mem_filter.mp hk).2
  have h₁ := hsep i j (hi'.trans hj'.symm) hab
  have h₂ := hsep j k (hj'.trans hk'.symm) hbc
  have h₃ := hsep k i (hk'.trans hi'.symm) hac.symm
  linarith only [h₁, h₂, h₃, OddTriangle.phases _ _ _ (hz i) (hz j) (hz k)]

variable [Fintype R]
include hz hsep hinj

theorem fiber_card [DecidableEq L] (l : L) :
    (univ.filter (fun i => lowSquare i = l)).card ≤ 2 * Fintype.card R := by
  classical
  let S := univ.filter (fun i => lowSquare i = l)
  calc
    _ ≤ (S.image high ×ˢ (univ : Finset R)).card := by
      refine card_le_card_of_injOn (fun i => (high i, lowRoot i)) ?_ ?_
      · exact fun i hi => mem_product.mpr ⟨mem_image_of_mem high hi, mem_univ _⟩
      · intro i hi j hj he
        exact hinj (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he)
    _ ≤ _ := by
      rw [card_product, card_univ]
      exact Nat.mul_le_mul_right _ (high_card lowSquare high z hz hsep l)

variable [Fintype L]

/-- Count labels using two possible high colors per low class and an injective auxiliary label. -/
theorem card_le : Fintype.card ι ≤ 2 * Fintype.card L * Fintype.card R := by
  classical
  calc
    _ = ∑ l : L, (univ.filter (fun i => lowSquare i = l)).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _l : L, 2 * Fintype.card R :=
      sum_le_sum fun l _ => fiber_card lowSquare high lowRoot z hz hsep hinj l
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ac_rfl

end ColorPacking

/-! An obstruction to three labels sharing a common lower bound on residue mass. -/
namespace VisibleResidue
open Finset OddTriangle
open scoped ComplexConjugate

variable {I R : Type*} [Fintype I]
    (S : Finset R) (μ : R → ℝ) (w : I → I → R → ℝ) (u : I → R → ℂ)
    (κ ε : ℝ) (hμ : ∀ r ∈ S, 0 ≤ μ r) (hprob : ∑ r ∈ S, μ r = 1)
    (hu : ∀ i, ∀ r ∈ S, ‖u i r‖ = 1) (hκ : 0 ≤ κ)
    (hsmall : 4 * ε < κ)

noncomputable def energy (i j : I) : ℝ :=
  ∑ r ∈ S, w i j r * (u i r * conj (u j r)).re ^ 2

variable (he : ∀ i j, i ≠ j → energy S w u i j ≤ ε)
include hμ hprob hu hκ hsmall he

/-- Coverage is needed only where the squared correlation is nonzero.
The edge weights need not be symmetric or normalized. -/
theorem card_le_of_visible
    (hvis : ∀ i j, i ≠ j → ∀ r ∈ S, 0 < (u i r * conj (u j r)).re ^ 2 →
      κ * μ r ≤ w i j r) :
    Fintype.card I ≤ 2 := by
  let ν (r : R) := κ * μ r
  have hv (r : R) (hr : r ∈ S) : 0 ≤ ν r := mul_nonneg hκ (hμ r hr)
  have hmass : ∑ r ∈ S, ν r = κ := by unfold ν; rw [← mul_sum, hprob, mul_one]
  have hb (i j : I) (hij : i ≠ j) :
      loss S ν (fun r => u i r * conj (u j r)) ≤ ε := by
    refine le_trans ?_ (he i j hij)
    unfold loss energy
    refine sum_le_sum fun r hr => ?_
    rcases (sq_nonneg (u i r * conj (u j r)).re).eq_or_lt with h | h
    · rw [← h, mul_zero, mul_zero]
    exact mul_le_mul_of_nonneg_right (hvis i j hij r hr h) h.le
  by_contra! h
  rw [← card_univ] at h
  obtain ⟨i, j, k, _, _, _, hij, hik, hjk⟩ := two_lt_card_iff.mp h
  have ht := weighted_phases S ν (u i) (u j) (u k) hv (hu i) (hu j) (hu k)
  rw [hmass] at ht
  linarith only [ht, hb i j hij, hb j k hjk, hb k i hik.symm, hsmall]

/-- A common lower bound on edge densities and small real-square energy allow at most two labels. -/
theorem card_le (hcover : ∀ i j, i ≠ j → ∀ r ∈ S, κ * μ r ≤ w i j r) :
    Fintype.card I ≤ 2 :=
  card_le_of_visible S μ w u κ ε hμ hprob hu hκ hsmall he
    (fun i j hij r hr _ => hcover i j hij r hr)

/-- A missing share must occur on the support of the reference probability
and at a point where that edge actually has positive loss. -/
theorem deficit (hw : ∀ i j, i ≠ j → ∀ r ∈ S, 0 ≤ w i j r)
    (hcard : 2 < Fintype.card I) :
    ∃ i j, i ≠ j ∧ ∃ r ∈ S, 0 < μ r ∧ 0 < (u i r * conj (u j r)).re ^ 2 ∧
      w i j r < κ * μ r := by
  by_contra! h
  apply hcard.not_ge
  refine card_le_of_visible S μ w u κ ε hμ hprob hu hκ hsmall he ?_
  intro i j hij r hr hx
  rcases (hμ r hr).eq_or_lt with hm | hm
  · rw [← hm, mul_zero]
    exact hw i j hij r hr
  exact h i j hij r hr hm hx

omit hu he in
theorem anchored (z : I → ℂ) (χ : I → R → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (hχ : ∀ i, ∀ r ∈ S, ‖χ i r‖ = 1)
    (hcover : ∀ i j, i ≠ j → ∀ r ∈ S, κ * μ r ≤ w i j r)
    (henergy : ∀ i j, i ≠ j →
      (∑ r ∈ S, w i j r * (z i * χ i r * conj (z j * χ j r)).re ^ 2) ≤ ε) :
    Fintype.card I ≤ 2 := by
  refine card_le S μ w (fun i r => z i * χ i r) κ ε hμ hprob ?_ hκ hsmall henergy hcover
  intro i r hr
  rw [norm_mul, hz i, hχ i r hr, one_mul]

omit hκ hsmall he in
/-- Use a single probability measure for all pairs and a strict quarter bound. -/
theorem common_mean (hε : ε < 1 / 4)
    (henergy : ∀ i j, i ≠ j →
      (∑ r ∈ S, μ r * (u i r * conj (u j r)).re ^ 2) ≤ ε) :
    Fintype.card I ≤ 2 := by
  refine card_le S μ (fun _ _ => μ) u 1 ε hμ hprob hu zero_le_one
    (by linarith only [hε]) henergy ?_
  intro i j hij r hr
  exact (one_mul _).le

end VisibleResidue

/-! Harmonic lower bounds on a sieved edge and cancellation after deleting local classes. -/
namespace SieveMoment
open Finset

variable {P S R₁ R₂ R₃ u e₀ e₁ e₂ e₃ : ℝ}

/-- One-sided errors suffice. The third harmonic only needs an upper bound. -/
theorem lower_error
    (hP : S / 2 + R₂ / 2 - 3 * R₁ / 4 - R₃ / 4 ≤ P + e₀)
    (h₁ : R₁ ≤ u * S + e₁) (h₂ : -(u * S + e₂) ≤ R₂) (h₃ : R₃ ≤ S + e₃) :
    (1 / 4 - 5 * u / 4) * S - (e₀ + 3 * e₁ / 4 + e₂ / 2 + e₃ / 4) ≤ P := by
  linarith

theorem lower (hP : P = S / 2 + R₂ / 2 - 3 * R₁ / 4 - R₃ / 4)
    (h₁ : |R₁| ≤ u * S) (h₂ : |R₂| ≤ u * S) (h₃ : R₃ ≤ S) :
    (1 / 4 - 5 * u / 4) * S ≤ P := by
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

variable {X : Type*} [DecidableEq X]

/-- Only the discarded classes require pointwise bounds for this estimate. -/
theorem deleted_sum (U D : Finset X) (χ : X → ℂ) (hD : D ⊆ U)
    (hz : ∑ a ∈ U, χ a = 0) (hχ : ∀ a ∈ D, ‖χ a‖ ≤ 1) :
    ‖∑ a ∈ U \ D, χ a‖ ≤ (D.card : ℝ) := by
  rw [sum_sdiff_eq_sub hD, hz, zero_sub, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum hχ

theorem deleted_bias (U D : Finset X) (χ : X → ℂ) (hD : D ⊆ U)
    (hlt : D.card < U.card) (hz : ∑ a ∈ U, χ a = 0) (hχ : ∀ a ∈ D, ‖χ a‖ ≤ 1) :
    ‖(∑ a ∈ U \ D, χ a) / ((U \ D).card : ℂ)‖ ≤
      (D.card : ℝ) / ((U.card : ℝ) - D.card) := by
  rw [norm_div, Complex.norm_natCast, card_sdiff_of_subset hD, Nat.cast_sub hlt.le]
  exact div_le_div_of_nonneg_right (deleted_sum U D χ hD hz hχ)
    (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))

/-- Retain any one cancelling factor. Other factors need only be contractions. -/
theorem product_bias {I : Type*} [DecidableEq I] (s : Finset I) (z : I → ℂ)
    {i : I} (hi : i ∈ s) {b : ℝ} (hb : ‖z i‖ ≤ b)
    (hz : ∀ j ∈ s, j ≠ i → ‖z j‖ ≤ 1) : ‖∏ j ∈ s, z j‖ ≤ b := by
  rw [← prod_erase_mul _ _ hi, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hb
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j hj => hz j (mem_erase.mp hj).2 (mem_erase.mp hj).1)

theorem character_norm {G : Type*} [Group G] [Fintype G] (χ : G →* ℂ) (a : G) :
    ‖χ a‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one _ (Fintype.card_ne_zero (α := G))
  rw [← map_pow, pow_card_eq_one, map_one]

/-- Bound the normalized bias after deleting a proper subset from a nontrivial character average. -/
theorem character_bias {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (χ : G →* ℂ) (hne : ∃ a, χ a ≠ 1) (D : Finset G) (hlt : D.card < Fintype.card G) :
    ‖(∑ a ∈ univ \ D, χ a) / ((univ \ D).card : ℂ)‖ ≤
      (D.card : ℝ) / ((Fintype.card G : ℝ) - D.card) := by
  simpa only [card_univ] using deleted_bias univ D χ (subset_univ D) (by simpa using hlt)
    (HaarObstruction.character_sum χ (by obtain ⟨a, h⟩ := hne; exact fun he => h (by rw [he]; rfl))) (fun a _ => (character_norm χ a).le)

end SieveMoment

/-! Deleting a bounded number of entries from each uniform coordinate fibre.
Deleted entries initially have value zero and the original denominator is retained. -/
namespace SieveLift
open Finset

variable {X J I : Type*}

noncomputable def avg (s : Finset X) (F : X → ℝ) : ℝ :=
  (∑ x ∈ s, F x) / s.card

theorem avg_nonneg {s : Finset X} {F : X → ℝ} (hF : ∀ x ∈ s, 0 ≤ F x) :
    0 ≤ avg s F := div_nonneg (sum_nonneg hF) (Nat.cast_nonneg _)

/-- The number of terms, with multiplicities if present, bounds the
peak-to-mean ratio. Orthogonality is needed only upstream of this lemma. -/
theorem fourier_cap (s : Finset X) (F : X → ℝ) (t : Finset J) (r : ℕ)
    (c : J → ℂ) (χ : J → X → ℂ) (hr : t.card ≤ r)
    (hF : ∀ x ∈ s, 0 ≤ F x) (hc : ∀ j ∈ t, ‖c j‖ ≤ avg s F)
    (hχ : ∀ j ∈ t, ∀ x ∈ s, ‖χ j x‖ ≤ 1)
    (hexp : ∀ x ∈ s, (F x : ℂ) = ∑ j ∈ t, c j * χ j x) (x : X) (hx : x ∈ s) :
    F x ≤ (r : ℝ) * avg s F := by
  calc
    F x = ‖(F x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF x hx)]
    _ ≤ ∑ j ∈ t, ‖c j * χ j x‖ := by rw [hexp x hx]; exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ t, avg s F := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul]
      exact (mul_le_mul (hc j hj) (hχ j hj x hx) (norm_nonneg _)
        (avg_nonneg hF)).trans_eq (mul_one _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (avg_nonneg hF)

theorem removed_mean {s d : Finset X} {F : X → ℝ} {K : ℝ} {k : ℕ}
    (hd : d ⊆ s) (hk : d.card ≤ k) (hK : 0 ≤ K) (hF : ∀ x ∈ s, 0 ≤ F x)
    (hcap : ∀ x ∈ s, F x ≤ K * avg s F) :
    (∑ x ∈ d, F x) / s.card ≤ K * k / s.card * avg s F := by
  calc
    _ ≤ (∑ _x ∈ d, K * avg s F) / s.card :=
      div_le_div_of_nonneg_right (sum_le_sum fun x hx => hcap x (hd hx)) (Nat.cast_nonneg _)
    _ ≤ (k : ℝ) * (K * avg s F) / s.card := by
      rw [sum_const, nsmul_eq_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hk) (mul_nonneg hK (avg_nonneg hF))) (Nat.cast_nonneg _)
    _ = _ := by ring

variable [DecidableEq X]

theorem retained_mean {s d : Finset X} {F : X → ℝ} {K : ℝ} {k : ℕ}
    (hd : d ⊆ s) (hk : d.card ≤ k) (hK : 0 ≤ K) (hF : ∀ x ∈ s, 0 ≤ F x)
    (hcap : ∀ x ∈ s, F x ≤ K * avg s F) :
    (1 - K * k / s.card) * avg s F ≤ (∑ x ∈ s \ d, F x) / s.card := by
  have h := removed_mean hd hk hK hF hcap
  rw [eq_sub_iff_add_eq.mpr (sum_sdiff hd (f := F)), sub_div, sub_mul, one_mul]
  exact sub_le_sub_left h _

/-- Renormalisation on the survivors gives at least the same lower bound. -/
theorem survivor_mean {s d : Finset X} {F : X → ℝ} {K : ℝ} {k : ℕ}
    (hd : d ⊆ s) (hk : d.card ≤ k) (hK : 0 ≤ K) (hF : ∀ x ∈ s, 0 ≤ F x)
    (hcap : ∀ x ∈ s, F x ≤ K * avg s F) :
    (1 - K * k / s.card) * avg s F ≤ avg (s \ d) F := by
  refine (retained_mean hd hk hK hF hcap).trans ?_
  rcases (s \ d).eq_empty_or_nonempty with he | he
  · simp [he, avg]
  exact div_le_div_of_nonneg_left (sum_nonneg fun x hx => hF x (mem_sdiff.mp hx).1)
    (Nat.cast_pos.mpr (card_pos.mpr he)) (Nat.cast_le.mpr (card_le_card sdiff_subset))

/-- The outer weights can be any nonnegative measure. The deletion pattern
may depend on all other coordinates. -/
theorem weighted_retained (t : Finset I) (w : I → ℝ) (s : Finset X)
    (d : I → Finset X) (F : I → X → ℝ) {K : ℝ} {k : ℕ}
    (hw : ∀ i ∈ t, 0 ≤ w i) (hd : ∀ i ∈ t, d i ⊆ s) (hk : ∀ i ∈ t, (d i).card ≤ k)
    (hK : 0 ≤ K) (hF : ∀ i ∈ t, ∀ x ∈ s, 0 ≤ F i x)
    (hcap : ∀ i ∈ t, ∀ x ∈ s, F i x ≤ K * avg s (F i)) :
    (1 - K * k / s.card) * (∑ i ∈ t, w i * avg s (F i)) ≤
      ∑ i ∈ t, w i * ((∑ x ∈ s \ d i, F i x) / s.card) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (retained_mean (hd i hi) (hk i hi) hK (hF i hi) (hcap i hi)) (hw i hi)

end SieveLift

/-! Lower tests for the real phase polynomial on finite weighted samples. -/
namespace LocalSign
open Finset

noncomputable def P (x : ℝ) := x ^ 2 * (1 - x)

theorem nonneg {x : ℝ} (hx : x ≤ 1) : 0 ≤ P x :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)

theorem two_signs {a b c x : ℝ} (ha : c ≤ a) (hb : c ≤ b) (hx : |x| ≤ 1) :
    2 * c * x ^ 2 ≤ a * P x + b * P (-x) := by
  calc
    _ = c * P x + c * P (-x) := by unfold P; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha (nonneg (abs_le.mp hx).2))
      (mul_le_mul_of_nonneg_right hb (nonneg ((neg_le_abs _).trans hx)))

variable {Ω : Type*} (S : Finset Ω) (w t : Ω → ℝ)

/-- Positive mass at both signs forces a quadratic contribution to the cubic cost. -/
theorem sign_mass {x c : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (ht : ∀ i ∈ S, t i ≤ 1)
    (hx : |x| ≤ 1) (hp : c ≤ ∑ i ∈ S with t i = x, w i)
    (hn : c ≤ ∑ i ∈ S with t i = -x, w i) :
    2 * c * x ^ 2 ≤ ∑ i ∈ S, w i * P (t i) := by
  by_cases hz : x = 0
  · rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (nonneg (ht i hi))
  refine (two_signs hp hn hx).trans ?_
  rw [sum_mul, sum_mul, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases h : t i = x
  · rw [ite_eq_left h, ite_eq_right (show t i ≠ -x by intro he; apply hz; linarith), h, add_zero]
  rw [ite_eq_right h, zero_add]
  by_cases h' : t i = -x
  · rw [ite_eq_left h', h']
  rw [ite_eq_right h']
  exact mul_nonneg (hw i hi) (nonneg (ht i hi))

/-- Mass separated from the zeros of the cubic contributes a uniform positive amount. -/
theorem away_mass {s d c : ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (ht : ∀ i ∈ S, t i ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hm : c ≤ ∑ i ∈ S with s ≤ |t i| ∧ d ≤ 1 - t i, w i) :
    c * (s ^ 2 * d) ≤ ∑ i ∈ S, w i * P (t i) := by
  refine (mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg _) hd)).trans ?_
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun i hi => ?_
  split
  · rename_i h
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have he := pow_le_pow_left₀ hs h.1 2
    rw [sq_abs] at he
    exact mul_le_mul he h.2 hd (sq_nonneg _)
  · exact mul_nonneg (hw i hi) (nonneg (ht i hi))

end LocalSign

/-! Positive lower sieve by a sum of products with one factor replaced. -/
namespace PositiveTransfer
open Finset

variable {J X : Type*} [DecidableEq J]

/-- No division by an upper factor is used, so vanishing upper factors are allowed. -/
theorem product_gap (s : Finset J) (S U V : J → ℝ)
    (hS : ∀ j ∈ s, 0 ≤ S j) (hU : ∀ j ∈ s, S j ≤ U j)
    (hV : ∀ j ∈ s, U j - S j ≤ V j) :
    0 ≤ (∏ j ∈ s, U j) - ∏ j ∈ s, S j ∧
    (∏ j ∈ s, U j) - (∏ j ∈ s, S j) ≤
      ∑ j ∈ s, V j * ∏ k ∈ s.erase j, U k := by
  refine ⟨sub_nonneg.mpr (prod_le_prod₀ hS hU), ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := fun j (hj : j ∈ s) => hS j (mem_insert_of_mem hj)
    have hu := fun j (hj : j ∈ s) => hU j (mem_insert_of_mem hj)
    have hrest := ih hs hu (fun j hj => hV j (mem_insert_of_mem hj))
    have haU := hU a (mem_insert_self _ _)
    have haV := hV a (mem_insert_self _ _)
    have ha0 := (hS a (mem_insert_self _ _)).trans haU
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    rw [show ∀ x y : ℝ, U a * x - S a * y =
      (U a - S a) * y + U a * (x - y) from fun x y => by ring]
    refine add_le_add (mul_le_mul haV (prod_le_prod₀ hs hu) (prod_nonneg hs)
      ((sub_nonneg.mpr haU).trans haV)) ?_
    refine (mul_le_mul_of_nonneg_left hrest ha0).trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have haj : a ≠ j := fun h => ha (h.symm ▸ hj)
    have ham : a ∉ s.erase j := fun h => ha (mem_of_mem_erase h)
    rw [erase_insert_of_ne haj, prod_insert ham, mul_left_comm]

/-- T may include arbitrary nonnegative sample weights. -/
theorem weighted_gap (t : Finset X) (s : Finset J) (T : X → ℝ) (S U V : X → J → ℝ)
    (hT : ∀ x ∈ t, 0 ≤ T x) (hS : ∀ x ∈ t, ∀ j ∈ s, 0 ≤ S x j)
    (hU : ∀ x ∈ t, ∀ j ∈ s, S x j ≤ U x j)
    (hV : ∀ x ∈ t, ∀ j ∈ s, U x j - S x j ≤ V x j) :
    (∑ x ∈ t, T x * ∏ j ∈ s, U x j) - (∑ x ∈ t, T x * ∏ j ∈ s, S x j) ≤
      ∑ x ∈ t, T x * ∑ j ∈ s, V x j * ∏ k ∈ s.erase j, U x k := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (product_gap s (S x) (U x) (V x) (hS x hx) (hU x hx) (hV x hx)).2 (hT x hx)

/-- Deduct the cost of single-factor errors from a weighted product lower bound. -/
theorem positive_transfer (t : Finset X) (s : Finset J) (T : X → ℝ)
    (S U V : X → J → ℝ) {M η e : ℝ}
    (hT : ∀ x ∈ t, 0 ≤ T x) (hS : ∀ x ∈ t, ∀ j ∈ s, 0 ≤ S x j)
    (hU : ∀ x ∈ t, ∀ j ∈ s, S x j ≤ U x j)
    (hV : ∀ x ∈ t, ∀ j ∈ s, U x j - S x j ≤ V x j)
    (hmain : M - e ≤ ∑ x ∈ t, T x * ∏ j ∈ s, U x j)
    (herr : ∑ x ∈ t, T x * (∑ j ∈ s, V x j * ∏ k ∈ s.erase j, U x k) ≤ η * M + e) :
    (1 - η) * M - 2 * e ≤ ∑ x ∈ t, T x * ∏ j ∈ s, S x j := by
  linarith only [hmain, herr, weighted_gap t s T S U V hT hS hU hV]

end PositiveTransfer

end GoldbachCircleToolkit.PhaseSievePacking
