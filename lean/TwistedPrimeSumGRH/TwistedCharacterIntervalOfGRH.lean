import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisLindelofDirichletFromGrh.Littlewood
import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletSeries.HalfIntegerPerron
import Conjectures.EmberEdisonNumberTheory.HalfIntegerPerron.AnalyticNumberTheory.DirichletSeries.PerronRectangle

/-
Copyright (c) 2026 ZC635. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The adapted material below retains its MIT notice.

Uniform twisted character sums on intervals
--------------------------------------------
TwistedCharacterInterval.norm_sum_Ioc_le_of takes GRH explicitly, with the
same type as TwistedGRH.GRHH. The hypothesis is written out to avoid importing
the prime-sum development. This module can be used without Main.
The constant is independent of the modulus, character, real twist and endpoints.

The proof obtains a linear bound from the Mellin transform of the partial
sums, translates the L-function to a fixed evaluation height, and applies
Littlewood's argument with the crude constant kept explicit. A half-integer
Perron contour then gives the interval estimate.

Sources and adaptation
* The majorant and lower bound at real part 2 adapt the estimates of Mark
  Vladimir Prizmic in LindelofGRH/Dirichlet.lean. The proof here compares
  tails with HasSum.norm_le_of_bounded. We import his Littlewood estimates.
  https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/d8f3b6f06e7462ff68f4ef4a4bb251174a681e3c/LindelofGRH/Dirichlet.lean
  https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11082
* Perron integrals and truncation theorems are imported from the accepted
  HalfIntegerPerron modules by lixiang90 and contributors.
  See docs/attribution.d/TwistedCharacterInterval.md for revisions.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-! ## Linear growth from periodic partial sums -/

section
open Complex Finset MeasureTheory Filter Asymptotics
open scoped Topology

namespace TwistedCharacterInterval.Growth

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}

/-- Discard complete periods before applying the triangle inequality. -/
private lemma norm_character_sum_le (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ (q : ℝ) := by
  let S := fun m ↦ ∑ k ∈ range m, χ (↑(1 + k : ℕ))
  have hp : Function.Periodic S q := by
    intro m
    dsimp [S]
    rw [sum_range_add, add_eq_left]
    let e := Equiv.addLeft (1 + (m : ZMod q))
    rw [← χ.sum_eq_zero_of_ne_one hχ, ← Equiv.sum_comp e χ]
    exact sum_bij' (fun k _ ↦ (k : ZMod q)) (fun a _ ↦ a.val) (fun _ _ ↦ mem_univ _)
      (fun a _ ↦ mem_range.mpr a.val_lt) (fun _ h ↦ ZMod.val_natCast_of_lt (mem_range.mp h))
      (fun a _ ↦ ZMod.natCast_zmod_val a) (fun k _ ↦ by simp [e])
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  change ‖S n‖ ≤ _
  rw [← hp.map_mod_nat n]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ (1 : ℝ))
    (fun k _ ↦ χ.norm_le_one _)).trans ?_)
  simpa using (Nat.mod_lt n (NeZero.pos q)).le

/-- The partial summation formula extends to the open right half-plane. -/
private theorem LFunction_eq_integral (hχ : χ ≠ 1) (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
  let A := fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, χ k
  have ha (t : ℝ) (ht : t < 1) : A t = 0 := by simp [A, Nat.floor_eq_zero.mpr ht]
  have hm (z : ℂ) : mellin A (-z) =
      ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-(z + 1)) := by
    rw [mellin, ← integral_Ici_eq_integral_Ioi (x := (1 : ℝ)),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Set.Ici_subset_Ioi.mpr zero_lt_one) (fun t ht ↦ by
          rw [ha t (lt_of_not_ge ht.2), smul_zero])]
    simp only [smul_eq_mul, neg_add, sub_eq_add_neg, mul_comm (A _)]
  rw [← hm]
  have hu : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := fun z ↦ z * mellin A (-z))
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hu)
    (DifferentiableOn.analyticOnNhd ?_ hu) (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 2) (by simp) ?_ hs
  · intro z hz
    have hn : DifferentiableAt ℂ (fun z : ℂ ↦ -z) z := differentiableAt_id.neg
    suffices hd : DifferentiableAt ℂ (mellin A) (-z) from
      (differentiableAt_id.mul (hd.comp z hn)).differentiableWithinAt
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z).re - 1)
      ?_ ?_ (by simpa using hz) ?_ (by linarith)
    · refine LocallyIntegrableOn.mono_set (s := Set.Ici 0) ?_ Set.Ioi_subset_Ici_self
      simpa [A] using locallyIntegrableOn_mul_sum_Icc (fun k ↦ χ k) (m := 1)
        (le_refl 0) (locallyIntegrableOn_const (1 : ℂ))
    · exact isBigO_iff.mpr ⟨q, Eventually.of_forall fun t ↦ by
        simpa [A] using norm_character_sum_le hχ ⌊t⌋₊⟩
    · refine isBigO_iff.mpr ⟨0, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht
      simp [ha t ht]
  · filter_upwards [continuous_re.continuousAt.preimage_mem_nhds
      (lt_mem_nhds (show 1 < (2 : ℂ).re by simp))] with z hz
    change 1 < z.re at hz
    rw [hm, χ.LFunction_eq_LSeries hz]
    exact LSeries_eq_mul_integral _ (le_refl 0) (zero_lt_one.trans hz)
      (χ.LSeriesSummable_of_one_lt_re hz) (isBigO_iff.mpr ⟨q, Eventually.of_forall fun n ↦ by
        simpa using norm_character_sum_le hχ n⟩)

/-- Linear growth in the modulus and in the height, with explicit dependence on the real part. -/
private theorem norm_LFunction_le_div_re (hχ : χ ≠ 1) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  have he : -(s.re + 1) < -1 := by linarith
  rw [LFunction_eq_integral hχ hs, norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (q : ℝ)) ?_)
    (norm_nonneg s)).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right (norm_character_sum_le hχ _) (Real.rpow_nonneg ht'.le _)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow,
      show -(s.re + 1) + 1 = -s.re by ring, neg_div_neg_eq]
    exact le_of_eq (by ring)

/-- Uniform growth for real part at least one quarter. -/
private theorem norm_LFunction_le (hχ : χ ≠ 1) (hs : 1 / 4 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ (q : ℝ) * (‖s‖ * 4) := by
  have h : 0 < s.re := by linarith
  refine (norm_LFunction_le_div_re hχ h).trans ?_
  rw [div_le_iff₀ h, ← mul_assoc, mul_assoc _ 4]
  exact le_mul_of_one_le_right (by positivity) (by linarith)

end TwistedCharacterInterval.Growth
end

/-! ## Absolute convergence and a lower bound at real part two -/

namespace TwistedCharacterInterval.Growth

open Complex LindelofGRH

variable {q : ℕ} {s : ℂ}

private lemma term_majorant (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : n ≠ 0) :
    ‖LSeries.term (χ ·) s n‖ ≤ (n : ℝ) ^ (-s.re) := by
  rw [LSeries.norm_term_eq, ite_eq_right hn, Real.rpow_neg (Nat.cast_nonneg n),
    div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

private lemma mass (χ : DirichletCharacter ℂ q) (hs : 5 / 4 ≤ s.re) :
    (∑' n : ℕ, ‖LSeries.term (χ ·) s n‖) ≤ Mz := by
  have h := (χ.LSeriesSummable_of_one_lt_re (show 1 < s.re by linarith)).norm
  rw [h.tsum_eq_zero_add, LSeries.term_zero, norm_zero, zero_add]
  refine ((summable_nat_add_iff 1).mpr h).tsum_le_tsum ?_ summable_Mz
  intro n
  refine (term_majorant χ (Nat.succ_ne_zero n)).trans ?_
  rw [Nat.cast_add_one]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg hs)

private lemma lower_at_two (χ : DirichletCharacter ℂ q) (t : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖LSeries (χ ·) (2 + t * I)‖ := by
  let z : ℂ := 2 + t * I
  have hh : z.re = 2 := by simp [z]
  have h := χ.LSeriesSummable_of_one_lt_re (show 1 < z.re by rw [hh]; norm_num)
  have hr : HasSum (fun n : ℕ ↦ LSeries.term (χ ·) z (n + 2))
      (LSeries (χ ·) z - 1) := by
    have h1 : LSeries.term (χ ·) z 1 = 1 := by simp [LSeries.term_of_ne_zero]
    simpa [LSeries, Finset.sum_range_succ, h1] using (hasSum_nat_add_iff' 2).mpr h.hasSum
  have ht : HasSum (fun n : ℕ ↦ 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have htail : ‖LSeries (χ ·) z - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    apply hr.norm_le_of_bounded ht
    intro n
    refine (term_majorant χ (by omega : n + 2 ≠ 0)).trans ?_
    rw [hh, Real.rpow_neg (by positivity), one_div]
    norm_cast
  have hrev := norm_sub_norm_le (1 : ℂ) (LSeries (χ ·) z)
  rw [norm_one, norm_sub_rev] at hrev
  change 2 - Real.pi ^ 2 / 6 ≤ ‖LSeries (χ ·) z‖
  linarith only [htail, hrev]

end TwistedCharacterInterval.Growth

/-! ## A small power of the constant in Littlewood's estimate -/

namespace TwistedCharacterInterval

section
open LindelofGRH

/-- Apply the Littlewood estimate at fixed height, uniformly in the function and
the constant in its crude bound. All dependence on that constant is in `C ^ ε`. -/
private theorem uniform_log_bound {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 4) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ F : ℂ → ℂ, LindelofGRH.Hyp F → ∀ C : ℝ, 1 ≤ C →
      (∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 2 ≤ s.im → ‖F s‖ ≤ C * (s.im + 5)) →
      ∀ w : ℂ, 1 / 2 + δ ≤ w.re → w.re ≤ 3 / 2 → w.im = 10 → ‖F w‖ ≤ A * C ^ ε := by
  have hB : 0 < B₁ := lt_of_lt_of_le zero_lt_one one_le_B₁
  let K := max (12 / δ * (Real.log 17 + 1 + B₀)) B₁
  have hK : 0 < K := lt_of_lt_of_le hB (le_max_right _ _)
  let D := B₁ ^ (1 - θd δ) * K ^ θd δ
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hB _) (Real.rpow_pos_of_pos hK _)
  let T := 1 + (D / ε) ^ (1 / (1 - θd δ))
  have hT : 1 ≤ T := le_add_of_nonneg_right (Real.rpow_nonneg (div_pos hD he).le _)
  refine ⟨Real.exp (ε * T), Real.exp_pos _, ?_⟩
  intro F hF C hC hcrude w hw₁ hw₂ him
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hl := Real.log_nonneg hC
  have hl₁ : 1 ≤ Real.log C + 1 := le_add_of_nonneg_left hl
  have hmax : max (bt C δ 10) B₁ ≤ K * (Real.log C + 1) := by
    apply max_le
    · unfold bt
      rw [show (10 : ℝ) + 7 = 17 by norm_num, Real.log_mul hc.ne' (by norm_num)]
      have h17 : 0 ≤ Real.log 17 := Real.log_nonneg (by norm_num)
      rw [abs_of_nonneg (add_nonneg hl h17)]
      calc
        _ ≤ 12 / δ * ((Real.log 17 + 1 + B₀) * (Real.log C + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith only [mul_nonneg (add_nonneg h17 B₀_nonneg) hl]
        _ ≤ K * (Real.log C + 1) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (show B₁ ≤ K from le_max_right _ _).trans (le_mul_of_one_le_right hK.le hl₁)
  -- Adding the threshold to log C covers small and large C in the same estimate.
  let L := T + Real.log C
  have hL : Real.log C + 1 ≤ L := by unfold L; linarith only [hT]
  have hL₀ : 0 ≤ L := zero_le_one.trans (hl₁.trans hL)
  have hsub : D * L ^ θd δ ≤ ε * L := by
    apply sublinear hD (θd_lt_one hd hd') he
    unfold L T
    linarith only [hl]
  obtain ⟨G, hG, hnorm⟩ := log_F_bound hF hd hd' hc hcrude hw₁ hw₂ him.ge
  rw [him] at hnorm
  rw [← hG, Complex.norm_exp, Real.rpow_def_of_pos hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    G.re ≤ ‖G‖ := Complex.re_le_norm _
    _ ≤ B₁ ^ (1 - θd δ) * (max (bt C δ 10) B₁) ^ θd δ := hnorm
    _ ≤ B₁ ^ (1 - θd δ) * (K * L) ^ θd δ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hB.le _)
      exact Real.rpow_le_rpow (hB.le.trans (le_max_right _ _))
        (hmax.trans (mul_le_mul_of_nonneg_left hL hK.le)) (θd_nonneg hd hd')
    _ = D * L ^ θd δ := by rw [Real.mul_rpow hK.le hL₀, ← mul_assoc]
    _ ≤ ε * L := hsub
    _ = ε * T + Real.log C * ε := by unfold L; ring

end

/-! ## Vertical translations -/

noncomputable section
open Complex
variable {q : ℕ} [NeZero q]

private def translated (χ : DirichletCharacter ℂ q) (a : ℝ) (z : ℂ) : ℂ :=
  χ.LFunction (z + (a : ℂ) * I)

private def crudeScale (q : ℕ) (a : ℝ) : ℝ := 4 * q * (|a| + 1)

private lemma crudeScale_one_le (q : ℕ) [NeZero q] (a : ℝ) : 1 ≤ crudeScale q a := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q : 0 < q)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hq) (by linarith [abs_nonneg a])

private lemma translated_bound {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1) (a : ℝ)
    (s : ℂ) (hs : 1 / 4 ≤ s.re) (hs' : s.re ≤ 4) (ht : 2 ≤ s.im) :
    ‖translated χ a s‖ ≤ crudeScale q a * (s.im + 5) := by
  have hnorm : ‖s + (a : ℂ) * I‖ ≤ (|a| + 1) * (s.im + 5) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (show 0 ≤ s.re by linarith), abs_of_nonneg (show 0 ≤ s.im by linarith)] at h
    nlinarith [abs_nonneg a, mul_nonneg (abs_nonneg a) (show 0 ≤ s.im by linarith)]
  have hre : 1 / 4 ≤ (s + (a : ℂ) * I).re := by simpa using hs
  refine (Growth.norm_LFunction_le hc hre).trans ?_
  calc
    _ ≤ (q : ℝ) * (((|a| + 1) * (s.im + 5)) * 4) := by gcongr
    _ = crudeScale q a * (s.im + 5) := by unfold crudeScale; ring

private lemma translated_hyp {χ : DirichletCharacter ℂ q} (hc : χ ≠ 1)
    (hnz : ∀ z : ℂ, 1 / 2 < z.re → χ.LFunction z ≠ 0) (a : ℝ) :
    LindelofGRH.Hyp (translated χ a) where
  diff s _ _ := by
    have h := DirichletCharacter.differentiableAt_LFunction χ (s + (a : ℂ) * I) (Or.inr hc)
    exact h.comp s ((differentiableAt_id (𝕜 := ℂ)).add_const ((a : ℂ) * I))
  ne s hr _ := hnz _ (by simpa using hr)
  upper s hs _ := by
    have h : 5 / 4 ≤ (s + (a : ℂ) * I).re := by simpa using hs
    unfold translated
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith)]
    exact (norm_tsum_le_tsum_norm
      (χ.LSeriesSummable_of_one_lt_re (show 1 < (s + (a : ℂ) * I).re by linarith)).norm).trans
        (Growth.mass χ h)
  lower t _ := by
    unfold translated
    rw [add_assoc, ← add_mul, ← Complex.ofReal_add,
        DirichletCharacter.LFunction_eq_LSeries χ (by simp)]
    exact Growth.lower_at_two χ (t + a)
  crude := ⟨crudeScale q a, lt_of_lt_of_le zero_lt_one (crudeScale_one_le q a),
    translated_bound hc a⟩

end

/-! ## A uniform strip bound -/

section

open Complex

/-- Translate the function vertically so that every evaluation is at height 10.
The crude bound grows at most linearly in q times the height of the translation. -/
private theorem uniform_on_strip {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (∀ z : ℂ, 1/2 < z.re → χ.LFunction z ≠ 0) →
      ∀ z : ℂ, 1/2 + δ ≤ z.re → z.re ≤ 3/2 →
      ‖χ.LFunction z‖ ≤ A * ((q : ℝ) * (1 + |z.im|)) ^ ε := by
  obtain ⟨A, hA, hlog⟩ := uniform_log_bound hd hd' he
  refine ⟨A * 44 ^ ε, by positivity, ?_⟩
  intro q _ χ hχ hnz z hz hz'
  let w : ℂ := ⟨z.re, 10⟩
  let a := z.im - 10
  have hwa : w + (a : ℂ) * I = z := by
    apply Complex.ext <;> simp [w, a]
  have h := hlog _ (translated_hyp hχ hnz a) _ (crudeScale_one_le q a)
    (translated_bound hχ a) w hz hz' rfl
  unfold translated at h
  rw [hwa] at h
  have hs : crudeScale q a ≤ 44 * (q * (1 + |z.im|)) := by
    have hsub : |z.im - 10| ≤ |z.im| + 10 := by simpa using (abs_sub_le z.im 0 (10 : ℝ))
    have hshift : |a| + 1 ≤ 11 * (1 + |z.im|) := by
      unfold a; linarith [abs_nonneg z.im]
    calc
      _ ≤ 4 * q * (11 * (1 + |z.im|)) := mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = _ := by ring
  have hsc := zero_le_one.trans (crudeScale_one_le q a)
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsc hs he.le) hA.le).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 44) (by positivity), mul_assoc]

end

/-! ## Dirichlet series with an imaginary twist -/

section

variable {q : ℕ} [NeZero q]

private noncomputable def twistedCoeff (χ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (n : ℂ) ^ (-(u : ℂ) * Complex.I)

omit [NeZero q] in
private theorem twisted_le (χ : DirichletCharacter ℂ q) (u : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖twistedCoeff χ u n‖ ≤ 1 := by
  rw [twistedCoeff, norm_mul, Complex.norm_natCast_cpow_of_pos hn]
  simpa using χ.norm_le_one (n : ZMod q)

omit [NeZero q] in
private theorem twisted_term (χ : DirichletCharacter ℂ q) (u : ℝ) (s : ℂ) :
    LSeries.term (twistedCoeff χ u) s = LSeries.term (χ ·) (s + (u : ℂ) * Complex.I) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twistedCoeff, neg_mul,
    Complex.cpow_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn),
    mul_comm ((n : ℂ) ^ s), ← div_div, ← div_eq_mul_inv]

private theorem twisted_eval (χ : DirichletCharacter ℂ q) (u : ℝ) (s : ℂ) (hs : 1 < s.re) :
    LSeries (twistedCoeff χ u) s = χ.LFunction (s + (u : ℂ) * Complex.I) := by
  have hs' : 1 < (s + (u : ℂ) * Complex.I).re := by simpa using hs
  rw [χ.LFunction_eq_LSeries hs', LSeries, twisted_term]
  rfl

omit [NeZero q] in
private theorem twisted_summable (χ : DirichletCharacter ℂ q) (u : ℝ) :
    LSeriesSummable (twistedCoeff χ u) ((3/2 : ℝ) : ℂ) :=
  LSeriesSummable_of_bounded_of_one_lt_real
    (fun _ hn => twisted_le χ u (Nat.one_le_iff_ne_zero.mpr hn)) (by norm_num)

omit [NeZero q] in
private theorem twisted_mass (χ : DirichletCharacter ℂ q) (u : ℝ) :
    (∑' n : ℕ, ‖LSeries.term (twistedCoeff χ u) ((3/2 : ℝ) : ℂ) n‖) ≤ LindelofGRH.Mz := by
  rw [twisted_term]
  exact Growth.mass χ (by norm_num)

end

/-! ## A half-integer Perron contour -/

section

open Complex AnalyticNumberTheory.DirichletSeries

/-- Perron's formula on the half-integer immediately after the requested prefix.
The two edges at height ±T share a bound with the left-hand vertical edge. -/
private theorem perron_prefix {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hc : χ ≠ 1)
    (u : ℝ) (hN : 2 ≤ N) {δ A : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) (hA : 0 < A)
    (hb : ∀ z : ℂ, 1/2 + δ ≤ z.re → z.re ≤ 3/2 →
      ‖χ.LFunction z‖ ≤ A * ((q : ℝ) * (1 + |z.im|)) ^ δ) :
    let x : ℝ := (N : ℝ) + 1/2
    let σ : ℝ := 1/2 + δ
    let T : ℝ := x^2
    let c : ℝ := 3/2
    let B : ℝ := A * ((q : ℝ)*(1+|u|+T))^δ
    ‖∑ n ∈ Finset.Icc 1 N, twistedCoeff χ u n‖ ≤
      (Real.sqrt 2 / Real.pi)*B*x^σ*Real.log (1+T/σ) +
        ((c-σ)/(Real.pi*T))*B*x^c +
        ((x^c/(Real.pi*T*Real.log 2))*LindelofGRH.Mz +
          (64/Real.pi)*(x*1*Real.log (2*x)/T)) := by
  intro x σ T c B
  have hx : 2 ≤ x := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [x]; linarith
  have hf : ⌊x⌋₊ = N := by
    apply Nat.floor_eq_iff (by linarith : 0 ≤ x) |>.mpr
    dsimp [x]; constructor <;> linarith
  have ht : 2 ≤ T := by dsimp [T]; nlinarith
  have ht' : 0 < T := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσc : σ ≤ c := by dsimp [σ, c]; linarith
  have edge : ∀ r t : ℝ, σ ≤ r → r ≤ c → |t| ≤ T →
      ‖translated χ u ((r : ℂ) + (t : ℂ) * I)‖ ≤ B := by
    intro r t h₁ h₂ h₃
    refine (hb ((r : ℂ) + (t : ℂ) * I + (u : ℂ) * I)
      (by simpa [σ] using h₁) (by simpa [c] using h₂)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hd.le) hA.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
    linarith [abs_add_le t u]
  have hdiff : Differentiable ℂ (translated χ u) := by
    intro s
    have h := DirichletCharacter.differentiableAt_LFunction χ (s + (u : ℂ) * I) (Or.inr hc)
    exact h.comp s ((differentiableAt_id (𝕜 := ℂ)).add_const ((u : ℂ) * I))
  have hc' : 1 < c := by norm_num [c]
  have hcont := norm_dirichletContourIntegral_le_of_rectangle
    (a := twistedCoeff χ u) (F := translated χ u)
    (by linarith : 1 ≤ x) hσ hσc ht' hB hB hdiff.differentiableOn
    (fun t => twisted_eval χ u _ (by simpa using hc'))
    (fun t ht₁ => edge σ t le_rfl hσc (abs_le.mpr ht₁))
    (fun r hr => edge r T hr.1 hr.2 (abs_of_pos ht').le)
    (fun r hr => edge r (-T) hr.1 hr.2 (by rw [abs_neg, abs_of_pos ht']))
  have herr := perron_halfInteger_error_le hN hc' (by norm_num [c]) ht
    (twisted_summable χ u) (zero_le_one : (0 : ℝ) ≤ 1)
    (fun n hn => twisted_le χ u (Finset.mem_Icc.mp hn).1)
  change ‖dirichletContourIntegral (twistedCoeff χ u) x c T -
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, twistedCoeff χ u n‖ ≤ _ at herr
  rw [hf] at herr
  let P := dirichletContourIntegral (twistedCoeff χ u) x c T
  let S := ∑ n ∈ Finset.Icc 1 N, twistedCoeff χ u n
  have htri := norm_sub_le P (P - S)
  rw [sub_sub_cancel] at htri
  refine htri.trans (add_le_add hcont (herr.trans (add_le_add ?_ le_rfl)))
  exact mul_le_mul_of_nonneg_left (twisted_mass χ u)
    (by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity)

end

/-! ## Absorbing the error terms -/

section

private lemma growth_log_le {δ x : ℝ} (hd : 0 < δ) (hx : 2 ≤ x) :
    Real.log (1 + x ^ 2 / (1 / 2 + δ)) ≤ 4 / δ * x ^ δ := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₂ : 4 ≤ x ^ 2 := by nlinarith only [hx]
  have ht : x ^ 2 / (1 / 2 + δ) ≤ 2 * x ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 / 2 + δ)).2
    linarith only [mul_nonneg (sq_nonneg x) hd.le]
  calc
    _ ≤ Real.log (x ^ 4) := by
      apply Real.log_le_log (by positivity)
      linarith only [ht, hx₂, mul_le_mul_of_nonneg_right hx₂ (sq_nonneg x)]
    _ = 4 * Real.log x := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ 4 * (x ^ δ / δ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx₀.le hd) (by norm_num)
    _ = _ := by ring

private lemma growth_scale_le {δ x q u : ℝ} (hd : 0 < δ) (hx : 2 ≤ x)
    (hq : 1 ≤ q) (hu : 1 ≤ u) :
    (q * (u + x ^ 2)) ^ δ ≤ (2 : ℝ) ^ δ * (q * u * x) ^ (2 * δ) := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hx₂ : 1 ≤ x ^ 2 := by nlinarith only [hx]
  have hu₂ : u + x ^ 2 ≤ 2 * (u * x ^ 2) := by
    rw [two_mul]
    exact add_le_add (le_mul_of_one_le_right hu₀.le hx₂)
      (le_mul_of_one_le_left (sq_nonneg x) hu)
  have hqu : 1 ≤ q * u := hu.trans (le_mul_of_one_le_left hu₀.le hq)
  have hY : 0 ≤ q * u * x := by positivity
  rw [Real.rpow_mul hY, Real.rpow_two, ← Real.mul_rpow (by norm_num) (sq_nonneg _)]
  apply Real.rpow_le_rpow (by positivity) _ hd.le
  calc
    _ ≤ q * (2 * (u * x ^ 2)) := mul_le_mul_of_nonneg_left hu₂ hq₀.le
    _ = 2 * (q * u * x * x) := by ring
    _ ≤ 2 * (q * u * x) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx₀.le hqu) hY) (by norm_num)

/-- Combine the vertical and horizontal contour bounds and the two truncation
errors at height x². The constant is independent of x, q and u. -/
private theorem growth_budget {δ ε A M : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/4)
    (he : 4*δ ≤ ε) (ha : 0 < A) (hm : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x q u : ℝ, 2 ≤ x → 1 ≤ q → 1 ≤ u →
      let σ : ℝ := 1/2 + δ
      let T : ℝ := x^2
      let c : ℝ := 3/2
      let B : ℝ := A * (q*(u+T))^δ
      (Real.sqrt 2 / Real.pi)*B*x^σ*Real.log (1+T/σ) +
        ((c-σ)/(Real.pi*T))*B*x^c +
        ((x^c/(Real.pi*T*Real.log 2))*M + (64/Real.pi)*(x*1*Real.log (2*x)/T)) ≤
        C*Real.sqrt x*(q*u*x)^ε := by
  let D := A * (2 : ℝ) ^ δ
  let V := Real.sqrt 2 / Real.pi * D * (4 / δ)
  let H := (3 / 2 - (1 / 2 + δ)) / Real.pi * D
  let R := M / (Real.pi * Real.log 2)
  let S := 64 / Real.pi * 2
  have hπ := Real.pi_pos
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 3 / 2 - (1 / 2 + δ) := by linarith only [hd1]
  have hD : 0 < D := by unfold D; positivity
  have hV : 0 < V := by unfold V; positivity
  have hH : 0 < H := by unfold H; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 < S := by unfold S; positivity
  refine ⟨V + H + (R + S), by positivity, ?_⟩
  intro x q u hx hq hu σ T c B
  let Y := q * u * x
  let W := Real.sqrt x * Y ^ ε
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hxy : x ≤ Y := le_mul_of_one_le_left hx₀.le
    (hu.trans (le_mul_of_one_le_left hu₀.le hq))
  have hY₁ : 1 ≤ Y := hx₁.trans hxy
  have hY : 0 < Y := hx₀.trans_le hxy
  have hT : 0 < T := by unfold T; positivity
  have hW : Y ^ ε ≤ W := le_mul_of_one_le_left (Real.rpow_nonneg hY.le _)
    (Real.one_le_sqrt.mpr hx₁)
  have hW₁ : 1 ≤ W := (Real.one_le_rpow hY₁ (by linarith only [hd, he] : 0 ≤ ε)).trans hW
  have hB : B ≤ D * Y ^ (2 * δ) := by
    unfold D
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (growth_scale_le hd hx hq hu) ha.le
  have hpow : x ^ δ ≤ Y ^ δ := Real.rpow_le_rpow hx₀.le hxy hd.le
  have hσ : x ^ σ ≤ Real.sqrt x * Y ^ δ := by
    unfold σ
    rw [Real.rpow_add hx₀, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg x)
  have hlog : Real.log (1 + T / σ) ≤ 4 / δ * Y ^ δ :=
    (growth_log_le hd hx).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hv : Real.sqrt 2 / Real.pi * B * x ^ σ * Real.log (1 + T / σ) ≤ V * W := by
    have hs : 0 < σ := by unfold σ; positivity
    have hl : 0 ≤ Real.log (1 + T / σ) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ Real.sqrt 2 / Real.pi * (D * Y ^ (2 * δ)) * (Real.sqrt x * Y ^ δ) *
          (4 / δ * Y ^ δ) := by
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity))
          hσ (by positivity) (by positivity)) hlog hl (by positivity)
      _ = V * (Real.sqrt x * Y ^ (4 * δ)) := by
        rw [show 4 * δ = 2 * δ + δ + δ by ring, Real.rpow_add hY, Real.rpow_add hY]
        unfold V
        ring
      _ ≤ V * W := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY₁ he)
          (Real.sqrt_nonneg x)) hV.le
  have hc : x ^ c / T ≤ 1 := by
    apply (div_le_iff₀ hT).2
    rw [one_mul, show T = x ^ (2 : ℝ) from (Real.rpow_two x).symm]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by unfold c; norm_num)
  have hh : (c - σ) / (Real.pi * T) * B * x ^ c ≤ H * W := by
    have hg : 0 ≤ (c - σ) / Real.pi := div_nonneg hgap.le hπ.le
    have hY₂ : Y ^ (2 * δ) ≤ W :=
      (Real.rpow_le_rpow_of_exponent_le hY₁ (by linarith only [hd, he] : 2 * δ ≤ ε)).trans hW
    calc
      _ = (c - σ) / Real.pi * B * (x ^ c / T) := by rw [div_mul_eq_div_div]; ring
      _ ≤ (c - σ) / Real.pi * (D * Y ^ (2 * δ)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hB hg) hc (by positivity) (by positivity)
      _ = H * Y ^ (2 * δ) := by rw [mul_one, ← mul_assoc]
      _ ≤ H * W := mul_le_mul_of_nonneg_left hY₂ hH.le
  have hr : x ^ c / (Real.pi * T * Real.log 2) * M ≤ R * W := by
    calc
      _ = R * (x ^ c / T) := by unfold R; simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ R * W := mul_le_mul_of_nonneg_left (hc.trans hW₁) hR
  have ht : x * 1 * Real.log (2 * x) / T ≤ 2 := by
    rw [mul_one, div_le_iff₀ hT]
    calc
      _ ≤ x * (2 * x) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) hx₀.le
      _ = 2 * T := by unfold T; ring
  have hs : 64 / Real.pi * (x * 1 * Real.log (2 * x) / T) ≤ S * W :=
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 64 / Real.pi)).trans
      (le_mul_of_one_le_right hS.le hW₁)
  exact (add_le_add (add_le_add hv hh) (add_le_add hr hs)).trans_eq (by unfold W Y; ring)

end

/-! ## Differences of prefixes -/

section

private theorem prefix_mono {ε C y x q v : ℝ} (he : 0 < ε) (hc : 0 < C)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    C * Real.sqrt y * (q * v * y) ^ ε ≤ (C + 1) * Real.sqrt x * (q * v * x) ^ ε := by
  have hx := hy.trans hxy
  exact mul_le_mul
    (mul_le_mul (by linarith : C ≤ C+1) (Real.sqrt_le_sqrt hxy)
      (Real.sqrt_nonneg _) (by positivity))
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hxy (by positivity)) he.le)
    (by positivity) (by positivity)

/-- A single constant works simultaneously for all conductors, twists and
intervals (L,R] up to X. We allow imprimitive characters throughout. -/
private theorem short_of_nonvanishing {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      (∀ z : ℂ, 1/2 < z.re → χ.LFunction z ≠ 0) →
      ∀ (u X : ℝ) (L R : ℕ), 1 ≤ X → (R : ℝ) ≤ X →
      ‖∑ k ∈ Finset.Ioc L R, twistedCoeff χ u k‖ ≤
        C * Real.sqrt (X + 1) * ((q : ℝ) * (1 + |u|) * (X + 1)) ^ ε := by
  let δ := min (ε/4) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd' : δ ≤ 1/4 := min_le_right _ _
  have he' : 4 * δ ≤ ε := by linarith [show δ ≤ ε / 4 from min_le_left _ _]
  obtain ⟨A, hA, hb⟩ := uniform_on_strip hd hd' hd
  have hm : 0 ≤ LindelofGRH.Mz := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  obtain ⟨C, hC, hg⟩ := growth_budget hd hd' he' hA hm
  refine ⟨2 * (C+1), by positivity, ?_⟩
  intro q _ χ hc hnz u X L R hX hR
  have hX' : 1 ≤ X + 1 := by linarith
  have hu : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q : 0 < q)
  let Z := ((q : ℝ) * (1 + |u|) * (X + 1)) ^ ε
  let W := (C + 1) * Real.sqrt (X + 1) * Z
  have hW : 1 ≤ W := by
    refine one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.mpr hX')) ?_
    exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hq hu) hX') he.le
  have pref : ∀ N : ℕ, (N : ℝ) ≤ X →
      ‖∑ n ∈ Finset.Icc 1 N, twistedCoeff χ u n‖ ≤ W := by
    intro N hNX
    by_cases hN : 2 ≤ N
    · have hx : 2 ≤ (N : ℝ) + 1/2 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      refine (perron_prefix χ hc u hN hd hd' hA (hb q χ hc hnz)).trans ?_
      refine (hg _ _ _ hx hq hu).trans ?_
      exact prefix_mono he hC (by positivity) (by linarith)
        (Nat.cast_nonneg q) (by positivity)
    · refine le_trans ?_ hW
      interval_cases N
      · simp
      · simpa using twisted_le χ u (n := 1) le_rfl
  have hgoal : 2 * (C + 1) * Real.sqrt (X + 1) * Z = W + W := by unfold W; ring
  rw [hgoal]
  by_cases hLR : L ≤ R
  · have hun : Finset.Icc 1 L ∪ Finset.Ioc L R = Finset.Icc (1 : ℕ) R := by
      ext i
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hdj : Disjoint (Finset.Icc 1 L) (Finset.Ioc L R) := by
      simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hs : ∑ k ∈ Finset.Ioc L R, twistedCoeff χ u k =
        (∑ k ∈ Finset.Icc 1 R, twistedCoeff χ u k) -
        ∑ k ∈ Finset.Icc 1 L, twistedCoeff χ u k := by
      rw [← hun, Finset.sum_union hdj, add_sub_cancel_left]
    rw [hs]
    exact (norm_sub_le _ _).trans (add_le_add (pref _ hR)
      (pref _ ((Nat.cast_le.mpr hLR).trans hR)))
  · rw [Finset.Ioc_eq_empty (by omega : ¬ L < R), Finset.sum_empty, norm_zero]
    linarith

end

/-! ## The interval estimate -/

/-- Under the explicit GRH hypothesis `hGRH`, twisted character sums on (L, R]
satisfy a uniform square-root bound. One may pass `hGRH : TwistedGRH.GRHH`.
The character may be imprimitive. Here X bounds the right endpoint. The
constant depends only on ε, even when the twist u and modulus q vary together. -/
theorem norm_sum_Ioc_le_of
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → χ.LFunction s ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (u X : ℝ) (L R : ℕ), 1 ≤ X → (R : ℝ) ≤ X →
      ‖∑ k ∈ Finset.Ioc L R, χ (k : ZMod q) * (k : ℂ) ^ (-(u : ℂ) * Complex.I)‖ ≤
        C * Real.sqrt X * ((q : ℝ) * (1 + |u|) * X) ^ ε := by
  obtain ⟨C, hC, h⟩ := short_of_nonvanishing he
  refine ⟨C * Real.sqrt 2 * 2 ^ ε, by positivity, ?_⟩
  intro q _ χ hc u X L R hX hR
  refine (h q χ hc (fun s hs ↦ hGRH q χ s hs (Or.inl hc))
    u X L R hX hR).trans ?_
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hx2 : X + 1 ≤ 2 * X := by linarith
  calc
    _ ≤ C * Real.sqrt (2 * X) * ((q : ℝ) * (1 + |u|) * (2 * X)) ^ ε := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (q : ℝ) * (1 + |u|) * (2 * X) = 2 * (q * (1 + |u|) * X) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      ring

end TwistedCharacterInterval
