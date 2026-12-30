import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson Excess Envelopes and Monotone Gate Path Bounds

SPDX-License-Identifier: Apache-2.0

Self-contained pure-Mathlib formalization of:
1. Exact telescoping identity comparing the excess-over-4 count of arbitrary
   `[0, 1]` indicators against an independent inhomogeneous Bernoulli reference
   (`refVal`, `pivot_row`, `slope_bounds`, `slope_gates`, `gateWeight_nonneg`).
2. Convex Poisson excess upper envelope dominating arbitrary inhomogeneous
   Bernoulli sums (`envelope`, `envelope_step`, `ref_envelope`, `ref_cap`,
   `ref_cap_wide`, `ref_chord`).
3. Eight-weight Abel summation bound for paired monotone gate paths
   (`gate_path_eight`, `gate_path`).
4. Grid-sampled L2 initial-segment supremum bounds under two-sided or one-sided
   entry lower bounds (`prefix_cost`, `lower_prefix`).

All theorems depend solely on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace GoldbachCircleToolkit.PoissonExcessEnvelope

open Finset

-- Section: PivotGate

/- The initial segment already has t hits. Average the excess over four by drawing
   independent Bernoulli columns i, ..., K-1, in that order. -/
noncomputable def refVal (p : ℕ → ℝ) (K i t : ℕ) : ℝ :=
  if i < K then
    (1 - p i) * refVal p K (i+1) t + p i * refVal p K (i+1) (t+1)
  else max ((t : ℝ) - 4) 0
termination_by K - i
decreasing_by all_goals omega

theorem ref_done (p : ℕ → ℝ) (K i t : ℕ) (hi : K ≤ i) :
    refVal p K i t = max ((t : ℝ) - 4) 0 := by
  rw [refVal, ite_eq_right (not_lt.mpr hi)]

theorem ref_end (p : ℕ → ℝ) (K t : ℕ) :
    refVal p K K t = max ((t : ℝ) - 4) 0 :=
  ref_done p K K t le_rfl

theorem ref_step (p : ℕ → ℝ) (K i t : ℕ) (hi : i < K) :
    refVal p K i t =
      (1 - p i) * refVal p K (i+1) t + p i * refVal p K (i+1) (t+1) := by
  rw [refVal, ite_eq_left hi]

noncomputable def slope (p : ℕ → ℝ) (K i t : ℕ) : ℝ :=
  refVal p K (i+1) (t+1) - refVal p K (i+1) t

-- Replacing one random column by the actual bit costs precisely its centered
-- value times the slope seen by the initial segment before that column.
theorem pivot_row (p : ℕ → ℝ) (K : ℕ) (x : ℕ → ℕ) (hx : ∀ i < K, x i ≤ 1) :
    max (((∑ j ∈ range K, x j) : ℕ) - (4 : ℝ)) 0 =
      refVal p K 0 0 + ∑ i ∈ range K, ((x i : ℝ) - p i) * slope p K i (∑ j ∈ range i, x j) := by
  let f := fun i => refVal p K i (∑ j ∈ range i, x j)
  have step : ∀ i ∈ range K, ((x i : ℝ) - p i) * slope p K i (∑ j ∈ range i, x j) =
      f (i+1) - f i := by
    intro i hi
    have h := mem_range.mp hi
    dsimp only [f, slope]
    rw [sum_range_succ, ref_step p K i _ h]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hx i h) with he | he
    · rw [he, Nat.cast_zero, Nat.add_zero]
      ring
    · rw [he, Nat.cast_one]
      ring
  rw [sum_congr rfl step, sum_range_sub f K]
  simp only [f, ref_end, range_zero, sum_empty]
  ring

theorem slope_end (p : ℕ → ℝ) (K i t : ℕ) (hi : K ≤ i+1) :
    slope p K i t = if 4 ≤ t then 1 else 0 := by
  rw [slope, ref_done p K _ _ hi, ref_done p K _ _ hi, Nat.cast_add, Nat.cast_one]
  split
  · have ht : (4 : ℝ) ≤ t := by exact_mod_cast ‹4 ≤ t›
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have ht : (t : ℝ) ≤ 3 := by exact_mod_cast (show t ≤ 3 by omega)
    rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

theorem slope_step (p : ℕ → ℝ) (K i t : ℕ) (hi : i+1 < K) :
    slope p K i t =
      (1 - p (i+1)) * slope p K (i+1) t + p (i+1) * slope p K (i+1) (t+1) := by
  unfold slope
  rw [ref_step p K (i+1) (t+1) hi, ref_step p K (i+1) t hi]
  ring

theorem slope_one (p : ℕ → ℝ) (K i t : ℕ) (ht : 4 ≤ t) : slope p K i t = 1 := by
  by_cases hi : i+1 < K
  · rw [slope_step p K i t hi, slope_one p K (i+1) t ht,
      slope_one p K (i+1) (t+1) (by omega)]
    ring
  · rw [slope_end p K i t (le_of_not_gt hi), ite_eq_left ht]
termination_by K - (i+1)
decreasing_by all_goals omega

theorem slope_order (p : ℕ → ℝ) (K i t : ℕ) (hp : ∀ j < K, 0 ≤ p j ∧ p j ≤ 1) :
    0 ≤ slope p K i t ∧ slope p K i t ≤ 1 ∧ slope p K i t ≤ slope p K i (t+1) := by
  by_cases hi : i+1 < K
  · obtain ⟨ha, hb⟩ := hp (i+1) hi
    have hc := sub_nonneg.mpr hb
    obtain ⟨h₀, h₁, h₂⟩ := slope_order p K (i+1) t hp
    obtain ⟨h₃, h₄, h₅⟩ := slope_order p K (i+1) (t+1) hp
    rw [slope_step p K i t hi, slope_step p K i (t+1) hi]
    refine ⟨add_nonneg (mul_nonneg hc h₀) (mul_nonneg ha h₃), ?_, add_le_add (mul_le_mul_of_nonneg_left h₂ hc) (mul_le_mul_of_nonneg_left h₅ ha)⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hc)
      (mul_le_mul_of_nonneg_left h₄ ha)).trans_eq (by ring)
  · rw [slope_end p K i t (le_of_not_gt hi), slope_end p K i (t+1) (le_of_not_gt hi)]
    split_ifs <;> first | omega | norm_num
termination_by K - (i+1)
decreasing_by all_goals omega

theorem slope_bounds (p : ℕ → ℝ) (K i t : ℕ) (hp : ∀ j < K, 0 ≤ p j ∧ p j ≤ 1) :
    0 ≤ slope p K i t ∧ slope p K i t ≤ 1 :=
  ⟨(slope_order p K i t hp).1, (slope_order p K i t hp).2.1⟩

-- Gate h opens at initial segment count h+1, so the four indices are 0,1,2,3.
noncomputable def gateWeight (p : ℕ → ℝ) (K i h : ℕ) : ℝ :=
  slope p K i (h+1) - slope p K i h

theorem gateWeight_nonneg (p : ℕ → ℝ) (K i h : ℕ) (hp : ∀ j < K, 0 ≤ p j ∧ p j ≤ 1) :
    0 ≤ gateWeight p K i h :=
  sub_nonneg.mpr (slope_order p K i h hp).2.2

theorem gateWeight_sum (p : ℕ → ℝ) (K i : ℕ) :
    ∑ h ∈ range 4, gateWeight p K i h = 1 - slope p K i 0 := by
  unfold gateWeight
  rw [sum_range_sub, slope_one p K i 4 le_rfl]

theorem slope_gates (p : ℕ → ℝ) (K i t : ℕ) :
    slope p K i t = slope p K i 0 +
      ∑ h ∈ range 4, if h + 1 ≤ t then gateWeight p K i h else 0 := by
  let f := fun h => slope p K i (min h t)
  have step : ∀ h ∈ range 4, (if h + 1 ≤ t then gateWeight p K i h else 0) =
      f (h+1) - f h := by
    intro h _
    dsimp only [f]
    split
    · rw [min_eq_left (by omega), min_eq_left (by omega), gateWeight]
    · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self]
  rw [sum_congr rfl step, sum_range_sub f 4]
  have hend : f 4 = slope p K i t := by
    dsimp only [f]
    rcases le_total t 4 with ht | ht
    · rw [min_eq_right ht]
    · rw [min_eq_left ht, slope_one p K i 4 le_rfl, slope_one p K i t ht]
  rw [hend, show f 0 = slope p K i 0 by simp [f]]
  ring

-- Section: PoissonCap

noncomputable def correction : ℕ → ℝ → ℝ
  | 0 => fun x => 4 + 3*x + x^2 + x^3/6
  | 1 => fun x => 3 + 2*x + x^2/2
  | 2 => fun x => 2 + x
  | 3 => fun _ => 1
  | _ + 4 => fun _ => 0

/-- Expected excess over four after adding a Poisson variable of mean x. -/
noncomputable def envelope (t : ℕ) (x : ℝ) : ℝ :=
  (t : ℝ) + x - 4 + Real.exp (-x) * correction t x

theorem envelope_zero (t : ℕ) : envelope t 0 = max ((t : ℝ) - 4) 0 := by
  rcases t with _|(_|(_|(_|t)))
  all_goals norm_num [envelope, correction]
  linarith [(Nat.cast_nonneg (α := ℝ) t)]

theorem correction_deriv (t : ℕ) (x : ℝ) :
    HasDerivAt (correction t) (correction (t+1) x) x := by
  have h := hasDerivAt_id' x
  rcases t with _|(_|(_|(_|t)))
  · convert (((h.const_mul 3).const_add 4).add (hasDerivAt_pow 2 x)).add
      ((hasDerivAt_pow 3 x).div_const 6) using 1
    · rfl
    norm_num [correction]
    ring
  · convert ((h.const_mul 2).const_add 3).add ((hasDerivAt_pow 2 x).div_const 2) using 1
    · rfl
    norm_num [correction]
  · exact h.const_add 2
  · exact hasDerivAt_const x (1 : ℝ)
  · exact hasDerivAt_const x (0 : ℝ)

theorem envelope_deriv (t : ℕ) (x : ℝ) :
    HasDerivAt (envelope t) (envelope (t+1) x - envelope t x) x := by
  have h := hasDerivAt_id' x
  convert ((h.const_add (t : ℝ)).sub_const 4).add (h.neg.exp.mul (correction_deriv t x)) using 1
  · rfl
  simp only [envelope, Nat.cast_add, Nat.cast_one, Pi.neg_apply]
  ring

theorem envelope_convex (t : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ envelope (t+1+1) x - envelope (t+1) x - (envelope (t+1) x - envelope t x) := by
  suffices 0 ≤ correction (t+1+1) x - correction (t+1) x -
      (correction (t+1) x - correction t x) by
    simp only [envelope, Nat.cast_add, Nat.cast_one]
    linarith only [mul_nonneg (Real.exp_pos (-x)).le this]
  rcases t with _|(_|(_|(_|t))) <;> norm_num [correction] <;> ring_nf <;> norm_num <;> positivity

/-- The Bernoulli update is the tangent line, below the value at the new mean. -/
theorem envelope_step (t : ℕ) (x p : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) :
    (1 - p) * envelope t x + p * envelope (t+1) x ≤ envelope t (x+p) := by
  let d (z : ℝ) := envelope (t+1) z - envelope t z
  have hd (z : ℝ) : HasDerivAt d
      (envelope (t+1+1) z - envelope (t+1) z - (envelope (t+1) z - envelope t z)) z :=
    (envelope_deriv (t+1) z).sub (envelope_deriv t z)
  have hd' : Differentiable ℝ d := fun z => (hd z).differentiableAt
  have hm : MonotoneOn d (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd'.continuous.continuousOn hd'.differentiableOn
    intro z hz
    rw [(hd z).deriv]
    exact envelope_convex t z (interior_subset hz)
  have he : Differentiable ℝ (envelope t) := fun z => (envelope_deriv t z).differentiableAt
  have hl (z : ℝ) (hz : z ∈ interior (Set.Ici x)) : d x ≤ deriv (envelope t) z := by
    have h : x ≤ z := interior_subset hz
    rw [(envelope_deriv t z).deriv]
    exact hm (by simp [hx]) (by simp [hx.trans h]) h
  have h := (convex_Ici x).mul_sub_le_image_sub_of_le_deriv he.continuous.continuousOn
    he.differentiableOn hl x (by simp) (x+p) (by simp [hp])
    (le_add_of_nonneg_right hp)
  dsimp only [d] at h
  linarith only [h]

theorem envelope_start (t : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    max ((t : ℝ) - 4) 0 ≤ envelope t x := by
  have h := envelope_step t 0 x le_rfl hx
  rw [zero_add, envelope_zero, envelope_zero] at h
  have hm : max ((t : ℝ) - 4) 0 ≤ max (((t+1 : ℕ) : ℝ) - 4) 0 := by
    exact max_le_max (by push_cast; linarith) le_rfl
  linarith only [h, mul_le_mul_of_nonneg_left hm hx]

theorem envelope_cap : envelope 0 (379/100) ≤ 67/100 := by
  have h : (221/5 : ℝ) ≤ Real.exp (379/100) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    norm_num [sum_range_succ, Nat.factorial]
  have h' : Real.exp (-(379/100)) ≤ (221/5 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h)
  simp only [envelope, correction, Nat.cast_zero]
  linarith only [h']

/-- Charge each column against the remaining mean budget, leaving any slack at the end. -/
theorem ref_envelope (p : ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1)
    (m : ℝ) (ht : (∑ j ∈ range K, p j) ≤ m) (i t : ℕ) (hi : i ≤ K) :
    refVal p K i t ≤ envelope t (m - ∑ j ∈ range i, p j) := by
  rcases hi.eq_or_lt with rfl|hi
  · rw [ref_end]
    exact envelope_start t _ (sub_nonneg.mpr ht)
  rw [ref_step p K i t hi]
  obtain ⟨ha, hb⟩ := hp i hi
  have hs : (∑ j ∈ range (i+1), p j) ≤ m := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hi) ?_) ht
    exact fun j hj _ => (hp j (mem_range.mp hj)).1
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (ref_envelope p K hp m ht (i+1) t hi) (sub_nonneg.mpr hb))
    (mul_le_mul_of_nonneg_left (ref_envelope p K hp m ht (i+1) (t+1) hi) ha)) ?_
  refine (envelope_step t _ _ (sub_nonneg.mpr hs) ha).trans_eq ?_
  rw [sum_range_succ, ← sub_sub, sub_add_cancel]
termination_by K - i
decreasing_by all_goals omega

theorem ref_cap (p : ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1)
    (ht : (∑ i ∈ range K, p i) ≤ 379/100) : refVal p K 0 0 ≤ 67/100 := by
  apply le_trans _ envelope_cap
  simpa only [range_zero, sum_empty, sub_zero] using
    ref_envelope p K hp _ ht 0 0 (Nat.zero_le K)


theorem ref_cap_wide (p : ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1)
    (ht : (∑ i ∈ range K, p i) ≤ 38/10) : refVal p K 0 0 ≤ 68/100 := by
  have h := ref_envelope p K hp _ ht 0 0 (Nat.zero_le K)
  rw [range_zero, sum_empty, sub_zero] at h
  apply h.trans
  have hexp : (222/5 : ℝ) ≤ Real.exp (38/10) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [sum_range_succ, Nat.factorial]
  have h' : Real.exp (-(38/10)) ≤ (222/5 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) hexp
  simp only [envelope, correction, Nat.cast_zero]
  linarith only [h']

-- Section: PivotChord

/-- The tangent at a nonnegative mean lies below the origin. -/
private theorem envelope_origin (x : ℝ) (hx : 0 ≤ x) :
    envelope 0 x ≤ x * (envelope 1 x - envelope 0 x) := by
  let g (z : ℝ) := z * (envelope 1 z - envelope 0 z) - envelope 0 z
  have hd (z : ℝ) : HasDerivAt g
      (1 * (envelope 1 z - envelope 0 z) +
        z * (envelope 2 z - envelope 1 z - (envelope 1 z - envelope 0 z)) -
        (envelope 1 z - envelope 0 z)) z :=
    ((hasDerivAt_id' z).mul ((envelope_deriv 1 z).sub (envelope_deriv 0 z))).sub
      (envelope_deriv 0 z)
  have hg : Differentiable ℝ g := fun z => (hd z).differentiableAt
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hg.continuous.continuousOn hg.differentiableOn
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv, one_mul, add_sub_cancel_left]
    exact mul_nonneg hz' (envelope_convex 0 z hz')
  have h := hm (by simp) (by simp [hx]) hx
  have h0 : g 0 = 0 := by norm_num [g, envelope_zero]
  rw [h0] at h
  exact sub_nonneg.mp h

/-- Bound the independent reference by the chord through the origin and the mean cap. -/
theorem ref_chord (p : ℕ → ℝ) (K : ℕ) (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1)
    (ht : (∑ i ∈ range K, p i) ≤ 38/10) :
    (38/10 : ℝ) * refVal p K 0 0 ≤ (68/100 : ℝ) * (∑ i ∈ range K, p i) := by
  let x := ∑ i ∈ range K, p i
  have hx : 0 ≤ x := sum_nonneg fun i hi => (hp i (mem_range.mp hi)).1
  have hu : 0 ≤ 38/10 - x := sub_nonneg.mpr ht
  have hr : refVal p K 0 0 ≤ envelope 0 x := by
    simpa only [range_zero, sum_empty, sub_zero] using
      ref_envelope p K hp x le_rfl 0 0 (Nat.zero_le K)
  have hc : envelope 0 (38/10) ≤ 68/100 := by
    have hexp : (222/5 : ℝ) ≤ Real.exp (38/10) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
      norm_num [sum_range_succ, Nat.factorial]
    have h' : Real.exp (-(38/10)) ≤ (222/5 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) hexp
    simp only [envelope, correction, Nat.cast_zero]
    linarith only [h']
  have hs := envelope_step 0 x (38/10 - x) hx hu
  rw [show x + (38/10 - x) = 38/10 by ring, Nat.zero_add] at hs
  change (38/10 : ℝ) * refVal p K 0 0 ≤ (68/100 : ℝ) * x
  linarith only [hr, mul_le_mul_of_nonneg_left (envelope_origin x hx) hu,
    mul_le_mul_of_nonneg_left (hs.trans hc) hx]

-- Section: AdjGate

private theorem prefix_charge (K : ℕ) (d w : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hd : ∀ k ≤ K, ∑ i ∈ range k, d i ≤ B)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : ∀ i, w (i+1) ≤ w i) :
    ∑ i ∈ range K, d i * w i ≤ B := by
  let s := fun k => B - ∑ i ∈ range k, d i
  let F := fun k => -(s k * w k)
  have step (i : ℕ) (hi : i ∈ range K) : d i * w i ≤ F (i+1) - F i := by
    have h : 0 ≤ s (i+1) := sub_nonneg.mpr (hd _ (mem_range.mp hi))
    have hs : s i = d i + s (i+1) := by unfold s; rw [sum_range_succ]; ring
    unfold F
    rw [hs, add_mul]
    linarith only [mul_le_mul_of_nonneg_left (hm i) h]
  have h₀ : -B ≤ F 0 := by
    simp only [F, s, range_zero, sum_empty, sub_zero]
    exact neg_le_neg (mul_le_of_le_one_right hb (hw 0).2)
  have hK : F K ≤ 0 := neg_nonpos.mpr
    (mul_nonneg (sub_nonneg.mpr (hd K le_rfl)) (hw K).1)
  exact (sum_le_sum step).trans ((sum_range_sub F K).trans_le (by linarith only [h₀,hK]))

-- Before either path passes h the weight is one. Between the two
-- passages use the slope at the indicated level, then drop to zero.
private noncomputable def side (p : ℕ → ℝ) (K h : ℕ) (a c : ℕ → ℕ) (i : ℕ) : ℝ :=
  if a i ≤ h then
    if c i ≤ h then 1 else slope p K i h
  else
    if c i ≤ h then slope p K i (h+1) else 0

private theorem side_bound (p : ℕ → ℝ) (K h : ℕ) (a c : ℕ → ℕ) (d : ℕ → ℝ) (B : ℝ)
    (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1) (ha : Monotone a) (hc : Monotone c)
    (hb : 0 ≤ B) (hd : ∀ k ≤ K, ∑ i ∈ range k, d i ≤ B) :
    ∑ i ∈ range K, d i * side p K h a c i ≤ B := by
  apply prefix_charge K d _ B hb hd
  · intro i
    unfold side
    split_ifs <;> first | exact slope_bounds _ _ _ _ hp | norm_num
  intro i
  have hs (t : ℕ) : slope p K (i+1) t ≤ slope p K i t := by
    by_cases hi : i+1 < K
    · rw [slope_step p K i t hi]
      linarith only [mul_le_mul_of_nonneg_left (slope_order p K (i+1) t hp).2.2 (hp _ hi).1]
    rw [slope_end p K i t (by omega), slope_end p K (i+1) t (by omega)]
  have h₁ : a i ≤ a (i+1) := ha (Nat.le_succ i)
  have h₂ : c i ≤ c (i+1) := hc (Nat.le_succ i)
  unfold side
  split_ifs <;> first | (exfalso; omega) | exact le_rfl | exact zero_le_one | exact hs _ |
    exact (slope_bounds _ _ _ _ hp).1 | exact (slope_bounds _ _ _ _ hp).2

private theorem sides_eq (p : ℕ → ℝ) (K : ℕ) (a c : ℕ → ℕ) (i : ℕ) :
    slope p K i (a i) - slope p K i (c i) =
    ∑ h ∈ range 4, (side p K h a c i - side p K h c a i) := by
  rw [slope_gates p K i (a i), slope_gates p K i (c i), add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  unfold side gateWeight
  split_ifs <;> first | omega | ring

theorem gate_path_eight (p : ℕ → ℝ) (K : ℕ) (a c : ℕ → ℕ) (d : ℕ → ℝ) (B : ℝ)
    (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1) (ha : Monotone a) (hc : Monotone c)
    (hb : 0 ≤ B) (hd : ∀ k ≤ K, |∑ i ∈ range k, d i| ≤ B) :
    |∑ i ∈ range K, d i * (slope p K i (a i) - slope p K i (c i))| ≤ 8*B := by
  have upper (a c : ℕ → ℕ) (ha : Monotone a) (hc : Monotone c) :
      ∑ i ∈ range K, d i * (slope p K i (a i) - slope p K i (c i)) ≤ 8*B := by
    simp_rw [sides_eq p K a c, mul_sum]
    rw [sum_comm]
    refine le_trans (b := ∑ _h ∈ range 4, (B+B)) (sum_le_sum ?_) (by norm_num; ring_nf; exact le_rfl)
    intro h _
    have hu := side_bound p K h a c d B hp ha hc hb (fun k hk => (abs_le.mp (hd k hk)).2)
    have hl := side_bound p K h c a (fun i => -d i) B hp hc ha hb (by
      intro k hk
      rw [sum_neg_distrib]
      linarith only [(abs_le.mp (hd k hk)).1])
    simpa only [mul_add, mul_neg, neg_mul, sub_eq_add_neg, sum_add_distrib] using add_le_add hu hl
  refine abs_le.mpr ⟨?_,upper a c ha hc⟩
  rw [neg_le, ← sum_neg_distrib]
  simpa only [← mul_neg, neg_sub] using upper c a hc ha

theorem gate_path (p : ℕ → ℝ) (K : ℕ) (a c : ℕ → ℕ) (d : ℕ → ℝ) (B : ℝ)
    (hp : ∀ i < K, 0 ≤ p i ∧ p i ≤ 1) (ha : Monotone a) (hc : Monotone c)
    (hb : 0 ≤ B) (hd : ∀ k ≤ K, |∑ i ∈ range k, d i| ≤ B) :
    |∑ i ∈ range K, d i * (slope p K i (a i) - slope p K i (c i))| ≤ 16*B :=
  (gate_path_eight p K a c d B hp ha hc hb hd).trans (by linarith only [hb])

-- Section: AdjPrefix

-- Sample the prefixes at multiples of w. The unsampled tail costs at most w*A
-- per row, and each sampled initial segment costs at most V on average.
theorem prefix_cost (S : Finset ℕ) (K w : ℕ) (d : ℕ → ℕ → ℝ) (A V : ℝ)
    (hw : 0 < w) (ha : 0 ≤ A) (hv : 0 ≤ V) (hd : ∀ m ∈ S, ∀ i < K, |d i m| ≤ A)
    (hs : ∀ k ≤ K, ∑ m ∈ S, (∑ i ∈ range k, d i m)^2 ≤ V^2*(S.card:ℝ)) :
    ∃ b : ℕ → ℝ, (∀ m ∈ S, 0 ≤ b m ∧ ∀ k ≤ K, |∑ i ∈ range k, d i m| ≤ b m) ∧
      (∑ m ∈ S, b m) ≤ (w*A + ((K/w+1:ℕ):ℝ)*V)*(S.card:ℝ) := by
  let f := fun j m => |∑ i ∈ range (w*j), d i m|
  let J := range (K/w+1)
  refine ⟨fun m => w*A + ∑ j ∈ J, f j m, ?_, ?_⟩
  · intro m hm
    refine ⟨add_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    intro k hk
    have hj : k/w ∈ J := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk))
    have he := Nat.div_add_mod k w
    dsimp only
    rw [← he, sum_range_add, add_comm ((w : ℝ)*A)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact single_le_sum (f := fun j => f j m) (fun _ _ => abs_nonneg _) hj
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      trans ∑ _i ∈ range (k % w), A
      · refine sum_le_sum fun i hi => hd m hm _ ?_
        exact (Nat.add_lt_add_left (mem_range.mp hi) _).trans_le (he.le.trans hk)
      · rw [sum_const, nsmul_eq_mul, card_range]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt k hw).le) ha
  · have hj (j : ℕ) (hj : j ∈ J) : ∑ m ∈ S, f j m ≤ V * (S.card : ℝ) := by
      have hk : w*j ≤ K := (Nat.mul_le_mul_left w
        (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.mul_div_le K w)
      apply le_of_sq_le_sq _ (by positivity)
      calc
        _ ≤ (S.card : ℝ) * ∑ m ∈ S, (∑ i ∈ range (w*j), d i m)^2 := by
          simpa [f, sq_abs] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (f j)
        _ ≤ (S.card : ℝ) * (V^2 * S.card) := mul_le_mul_of_nonneg_left (hs _ hk) (Nat.cast_nonneg _)
        _ = _ := by ring
    rw [sum_add_distrib, sum_comm (s := S) (t := J)]
    refine (add_le_add le_rfl (sum_le_sum hj)).trans_eq ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, show J.card = K/w+1 from card_range _]
    ring

-- Section: AdjLower

-- A initial segment can drop by at most w*A before the next grid point. Use the
-- previous sample for a lower bound and the next one for an upper bound.
theorem lower_prefix (S : Finset ℕ) (K w : ℕ) (d : ℕ → ℕ → ℝ) (A V : ℝ)
    (hw : 0 < w) (ha : 0 ≤ A) (hv : 0 ≤ V) (hd : ∀ m ∈ S, ∀ i < K, -A ≤ d i m)
    (hs : ∀ k ≤ K, ∑ m ∈ S, (∑ i ∈ range k, d i m)^2 ≤ V^2*(S.card:ℝ)) :
    ∃ b : ℕ → ℝ, (∀ m ∈ S, 0 ≤ b m ∧ ∀ k ≤ K, |∑ i ∈ range k, d i m| ≤ b m) ∧
      (∑ m ∈ S, b m) ≤ (w*A + ((K/w+2:ℕ):ℝ)*V)*(S.card:ℝ) := by
  let grid := fun j => min (w*j) K
  let f := fun j m => |∑ i ∈ range (grid j), d i m|
  let J := range (K/w+2)
  refine ⟨fun m => w*A + ∑ j ∈ J, f j m, ?_, ?_⟩
  · intro m hm
    refine ⟨add_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    have drop (a b : ℕ) (hab : a ≤ b) (hb : b ≤ K) (hl : b-a ≤ w) :
        (∑ i ∈ range a, d i m) - w*A ≤ ∑ i ∈ range b, d i m := by
      rw [← Nat.add_sub_of_le hab, sum_range_add, sub_eq_add_neg]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ -((b-a : ℕ) : ℝ)*A := by
          rw [neg_mul]
          exact neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) ha)
        _ = ∑ _i ∈ range (b-a), -A := by rw [sum_const, nsmul_eq_mul, card_range, mul_neg, neg_mul]
        _ ≤ _ := by
          refine sum_le_sum fun i hi => hd m hm _ ?_
          have := mem_range.mp hi
          omega
    have sample (j : ℕ) (hj : j < K/w+2) :
        |∑ i ∈ range (grid j), d i m| ≤ ∑ t ∈ J, f t m :=
      single_le_sum (f := fun t => f t m) (fun _ _ => abs_nonneg _) (mem_range.mpr hj)
    intro k hk
    have hq : k/w ≤ K/w := Nat.div_le_div_right hk
    have he := Nat.div_add_mod k w
    have hr := Nat.mod_lt k hw
    apply abs_le.mpr
    constructor
    · have h₁ := drop (grid (k/w)) k (by unfold grid; omega) hk (by unfold grid; omega)
      have h₂ := (abs_le.mp (sample (k/w) (by omega))).1
      linarith only [h₁, h₂]
    · have h₁ := drop k (grid (k/w+1)) (by unfold grid; rw [Nat.mul_succ]; omega)
        (min_le_right _ _) (by unfold grid; rw [Nat.mul_succ]; omega)
      have h₂ := (abs_le.mp (sample (k/w+1) (by omega))).2
      linarith only [h₁, h₂]
  · have hj (j : ℕ) (_hj : j ∈ J) : ∑ m ∈ S, f j m ≤ V * (S.card : ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      calc
        _ ≤ (S.card : ℝ) * ∑ m ∈ S, (∑ i ∈ range (grid j), d i m)^2 := by
          simpa [f, sq_abs] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (f j)
        _ ≤ (S.card : ℝ) * (V^2 * S.card) :=
          mul_le_mul_of_nonneg_left (hs (grid j) (min_le_right _ _)) (Nat.cast_nonneg _)
        _ = _ := by ring
    rw [sum_add_distrib, sum_comm (s := S) (t := J)]
    refine (add_le_add le_rfl (sum_le_sum hj)).trans_eq ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, show J.card = K/w+2 from card_range _]
    ring

end GoldbachCircleToolkit.PoissonExcessEnvelope
