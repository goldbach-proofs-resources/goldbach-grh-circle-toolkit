import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# Tensor-Adelic Soft-Max, Dual-Error Threshold, CAT(0) Midpoint, and Orbit-Vanishing Primitives

This module provides self-contained, unconditional, pure-Mathlib (Mathlib imports only)
algebraic and analytic primitives inspired by the foundational toolkit methods in OpenAI's
December 2026 release (`openai/math`, Family 382: *Arithmetic tensor geometry*, *Adelic
comparison for tensors and Hodge filtrations*, and *Monodromy and algebraic relations among
periods*).

**Important provenance and scope notice**: No unrefereed conjectures, external axioms, or
upstream proof bodies are imported or assumed. Every theorem below is an independently proved,
standard-axiom (`propext`, `Classical.choice`, `Quot.sound`) reusable building block applicable
across analytic number theory, Goldbach/sieve explicit bounds, additive combinatorics,
Diophantine/radical estimates, and algebraic-orbit arguments.

## Main declarations

* **Soft-max direct-sum combinators** (`softMax`, `finsetSoftMax`):
  `softMax_comm`, `max_lt_softMax`, `softMax_le_max_add_log_two`, `softMax_mono`,
  `softMax_assoc`, `softMax_scale`, `finsetSoftMax_const_zero`, `le_finsetSoftMax`,
  `finsetSoftMax_le_add_log_card`.
* **Dual-error noise threshold & linear stability** (`criticalNoiseThreshold`):
  `criticalNoiseThreshold_pos`, `criticalNoiseThreshold_lt_one`,
  `criticalNoiseThreshold_one`, `noise_ratio_lt_two_rpow_iff`,
  `dual_error_cost_lower_bound`.
* **Euclidean CAT(0) midpoint identity & contraction**:
  `euclid_cat0_midpoint_eq`, `euclid_cat0_midpoint_le`.
* **Finite-place adelic product-formula balance**:
  `adelic_product_formula_arch_le`, `adelic_product_formula_with_shift`.
* **Group-orbit vanishing transfer**:
  `orbit_vanishing_transfer`, `orbit_vanishing_iff`.

Independently authored by @ClaydenPyridine; Apache-2.0; Mathlib only.
-/

noncomputable section

namespace GoldbachCircleToolkit.TensorAdelicSoftMax

open Finset

/-! ### 1. Soft-max (log-sum-exp) direct-sum combinators -/

/-- Binary soft-max combinator `w * log (exp (a / w) + exp (b / w))` for weight `w > 0`. -/
def softMax (w a b : ℝ) : ℝ :=
  w * Real.log (Real.exp (a / w) + Real.exp (b / w))

/-- Finite-index soft-max combinator `w * log (∑ i ∈ s, exp (f i / w))`. -/
def finsetSoftMax {ι : Type*} (w : ℝ) (s : Finset ι) (f : ι → ℝ) : ℝ :=
  w * Real.log (∑ i ∈ s, Real.exp (f i / w))

theorem softMax_comm (w a b : ℝ) : softMax w a b = softMax w b a := by
  simp only [softMax, add_comm]

theorem max_lt_softMax {w : ℝ} (hw : 0 < w) (a b : ℝ) : max a b < softMax w a b := by
  unfold softMax
  have hsum_gt : Real.exp (max a b / w) < Real.exp (a / w) + Real.exp (b / w) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.exp_pos (a / w)]
    · rw [max_eq_left hba]
      linarith [Real.exp_pos (b / w)]
  have hlog : max a b / w < Real.log (Real.exp (a / w) + Real.exp (b / w)) := by
    calc
      max a b / w = Real.log (Real.exp (max a b / w)) := (Real.log_exp _).symm
      _ < Real.log (Real.exp (a / w) + Real.exp (b / w)) :=
        Real.log_lt_log (Real.exp_pos _) hsum_gt
  have hmul := mul_lt_mul_of_pos_left hlog hw
  rwa [mul_div_cancel₀ _ hw.ne'] at hmul

theorem softMax_le_max_add_log_two {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    softMax w a b ≤ max a b + w * Real.log 2 := by
  unfold softMax
  have ha : Real.exp (a / w) ≤ Real.exp (max a b / w) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b) hw.le)
  have hb : Real.exp (b / w) ≤ Real.exp (max a b / w) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right a b) hw.le)
  have hsum : Real.exp (a / w) + Real.exp (b / w) ≤ 2 * Real.exp (max a b / w) := by
    linarith
  have hpos : 0 < Real.exp (a / w) + Real.exp (b / w) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog : Real.log (Real.exp (a / w) + Real.exp (b / w)) ≤ Real.log 2 + max a b / w := by
    calc
      Real.log (Real.exp (a / w) + Real.exp (b / w))
          ≤ Real.log (2 * Real.exp (max a b / w)) := Real.log_le_log hpos hsum
      _ = Real.log 2 + Real.log (Real.exp (max a b / w)) :=
          Real.log_mul (by norm_num) (Real.exp_pos _).ne'
      _ = Real.log 2 + max a b / w := by rw [Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog hw.le
  calc
    w * Real.log (Real.exp (a / w) + Real.exp (b / w))
        ≤ w * (Real.log 2 + max a b / w) := hmul
    _ = max a b + w * Real.log 2 := by
        rw [mul_add, mul_div_cancel₀ _ hw.ne', add_comm]

theorem softMax_mono {w a₁ a₂ b₁ b₂ : ℝ} (hw : 0 < w) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    softMax w a₁ b₁ ≤ softMax w a₂ b₂ := by
  unfold softMax
  apply mul_le_mul_of_nonneg_left _ hw.le
  apply Real.log_le_log (add_pos (Real.exp_pos _) (Real.exp_pos _))
  exact add_le_add
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ha hw.le))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hb hw.le))

theorem softMax_assoc {w : ℝ} (hw : 0 < w) (a b c : ℝ) :
    softMax w (softMax w a b) c = softMax w a (softMax w b c) := by
  unfold softMax
  have h1 : 0 < Real.exp (a / w) + Real.exp (b / w) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h2 : 0 < Real.exp (b / w) + Real.exp (c / w) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [mul_div_cancel_left₀ _ hw.ne', mul_div_cancel_left₀ _ hw.ne',
      Real.exp_log h1, Real.exp_log h2, add_assoc]

theorem softMax_scale {t : ℝ} (ht : 0 < t) (w a b : ℝ) :
    softMax (t * w) (t * a) (t * b) = t * softMax w a b := by
  unfold softMax
  rw [mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ ht.ne', mul_assoc]

theorem finsetSoftMax_const_zero {ι : Type*} (w : ℝ) (s : Finset ι) :
    finsetSoftMax w s (fun _ => 0) = w * Real.log (s.card : ℝ) := by
  simp [finsetSoftMax]

theorem le_finsetSoftMax {ι : Type*} {w : ℝ} (hw : 0 < w) {s : Finset ι} {f : ι → ℝ}
    {i : ι} (hi : i ∈ s) :
    f i ≤ finsetSoftMax w s f := by
  unfold finsetSoftMax
  have hterm : Real.exp (f i / w) ≤ ∑ j ∈ s, Real.exp (f j / w) :=
    Finset.single_le_sum (f := fun j => Real.exp (f j / w))
      (fun j _ => (Real.exp_pos _).le) hi
  have hlog : f i / w ≤ Real.log (∑ j ∈ s, Real.exp (f j / w)) := by
    calc
      f i / w = Real.log (Real.exp (f i / w)) := (Real.log_exp _).symm
      _ ≤ Real.log (∑ j ∈ s, Real.exp (f j / w)) := Real.log_le_log (Real.exp_pos _) hterm
  have hmul := mul_le_mul_of_nonneg_left hlog hw.le
  rwa [mul_div_cancel₀ _ hw.ne'] at hmul

theorem finsetSoftMax_le_add_log_card {ι : Type*} {w M : ℝ} (hw : 0 < w) {s : Finset ι}
    (hs : s.Nonempty) {f : ι → ℝ} (hf : ∀ i ∈ s, f i ≤ M) :
    finsetSoftMax w s f ≤ M + w * Real.log (s.card : ℝ) := by
  unfold finsetSoftMax
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (f i / w) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hsum_le : ∑ i ∈ s, Real.exp (f i / w) ≤ (s.card : ℝ) * Real.exp (M / w) := by
    calc
      ∑ i ∈ s, Real.exp (f i / w)
          ≤ ∑ _i ∈ s, Real.exp (M / w) :=
        Finset.sum_le_sum (fun i hi =>
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hf i hi) hw.le))
      _ = (s.card : ℝ) * Real.exp (M / w) := by simp
  have hlog : Real.log (∑ i ∈ s, Real.exp (f i / w)) ≤ Real.log (s.card : ℝ) + M / w := by
    calc
      Real.log (∑ i ∈ s, Real.exp (f i / w))
          ≤ Real.log ((s.card : ℝ) * Real.exp (M / w)) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log (s.card : ℝ) + Real.log (Real.exp (M / w)) :=
          Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log (s.card : ℝ) + M / w := by rw [Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog hw.le
  calc
    w * Real.log (∑ i ∈ s, Real.exp (f i / w))
        ≤ w * (Real.log (s.card : ℝ) + M / w) := hmul
    _ = M + w * Real.log (s.card : ℝ) := by
        rw [mul_add, mul_div_cancel₀ _ hw.ne', add_comm]

/-! ### 2. Dual-error noise threshold and linear stability -/

/-- Critical Euclidean noise threshold `(2^q - 1) / sqrt (1 + (2^q - 1)^2)` for the
    two-error (Frobenius vs `2^q`-divisible) cut-rank positivity region. -/
def criticalNoiseThreshold (q : ℝ) : ℝ :=
  ((2 : ℝ) ^ q - 1) / Real.sqrt (1 + ((2 : ℝ) ^ q - 1) ^ 2)

theorem criticalNoiseThreshold_pos {q : ℝ} (hq : 0 < q) : 0 < criticalNoiseThreshold q := by
  unfold criticalNoiseThreshold
  have h2q : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
  have hnum : 0 < (2 : ℝ) ^ q - 1 := sub_pos.mpr h2q
  have hden : 0 < Real.sqrt (1 + ((2 : ℝ) ^ q - 1) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  exact div_pos hnum hden

theorem criticalNoiseThreshold_lt_one {q : ℝ} (hq : 0 < q) : criticalNoiseThreshold q < 1 := by
  unfold criticalNoiseThreshold
  set t : ℝ := (2 : ℝ) ^ q - 1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq)
  have hden : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one hden]
  have hsq : t ^ 2 < 1 + t ^ 2 := by linarith
  calc
    t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
    _ < Real.sqrt (1 + t ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg t) hsq

theorem criticalNoiseThreshold_one : criticalNoiseThreshold 1 = 1 / Real.sqrt 2 := by
  unfold criticalNoiseThreshold
  norm_num

/-- Exact equivalence for the non-triviality condition `1 + ε / sqrt (1 - ε^2) < 2^q` in the
    two-error cut-rank lower bound (`0 ≤ ε < 1`, `0 < q`). -/
theorem noise_ratio_lt_two_rpow_iff {ε q : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hq : 0 < q) :
    1 + ε / Real.sqrt (1 - ε ^ 2) < (2 : ℝ) ^ q ↔ ε < criticalNoiseThreshold q := by
  set t : ℝ := (2 : ℝ) ^ q - 1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hq)
  have h1m : 0 < 1 - ε ^ 2 := by nlinarith
  have hsq_e : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1m
  have hsq_t : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlhs : 1 + ε / Real.sqrt (1 - ε ^ 2) < (2 : ℝ) ^ q ↔ ε / Real.sqrt (1 - ε ^ 2) < t := by
    constructor <;> intro h <;> linarith
  rw [hlhs, div_lt_iff₀ hsq_e]
  unfold criticalNoiseThreshold
  change ε < t * Real.sqrt (1 - ε ^ 2) ↔ ε < t / Real.sqrt (1 + t ^ 2)
  rw [lt_div_iff₀ hsq_t]
  have hsq_equiv : ε ^ 2 < t ^ 2 * (1 - ε ^ 2) ↔ ε ^ 2 * (1 + t ^ 2) < t ^ 2 := by
    constructor <;> intro h <;> nlinarith
  have hA : ε < t * Real.sqrt (1 - ε ^ 2) ↔ ε ^ 2 < t ^ 2 * (1 - ε ^ 2) := by
    have hnn : 0 ≤ t * Real.sqrt (1 - ε ^ 2) := mul_nonneg ht.le hsq_e.le
    rw [← sq_lt_sq₀ hε0 hnn, mul_pow, Real.sq_sqrt h1m.le]
  have hB : ε * Real.sqrt (1 + t ^ 2) < t ↔ ε ^ 2 * (1 + t ^ 2) < t ^ 2 := by
    have hnn : 0 ≤ ε * Real.sqrt (1 + t ^ 2) := mul_nonneg hε0 hsq_t.le
    rw [← sq_lt_sq₀ hnn ht.le, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hA, hB]
  exact hsq_equiv

/-- Algebraic rearrangement of the dual-error planar cost inequality:
    from `(1 - α - β) * (PY - PZ) ≤ (α + β) * D + Δ` with `α + β < 1`,
    extract an explicit lower bound on `PZ`. -/
theorem dual_error_cost_lower_bound {α β PY PZ D Δ : ℝ} (hαβ : α + β < 1)
    (hgap : (1 - α - β) * (PY - PZ) ≤ (α + β) * D + Δ) :
    PY - ((α + β) * D + Δ) / (1 - α - β) ≤ PZ := by
  have hpos : 0 < 1 - α - β := by linarith
  have hdiv : PY - PZ ≤ ((α + β) * D + Δ) / (1 - α - β) := by
    rw [le_div_iff₀ hpos]
    linarith
  linarith

/-! ### 3. Euclidean CAT(0) Bruhat–Tits midpoint identity & contraction -/

/-- Exact Bruhat–Tits CAT(0) midpoint identity in any real inner product space. -/
theorem euclid_cat0_midpoint_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z x y : E) :
    ‖z - ((1 / 2 : ℝ) • (x + y))‖ ^ 2 =
      (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + (1 / 2 : ℝ) * ‖z - y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
  have h1 : (z - x) + (z - y) = (2 : ℝ) • (z - ((1 / 2 : ℝ) • (x + y))) := by
    module
  have h2 : (z - x) - (z - y) = y - x := by abel
  have hpar := parallelogram_law_with_norm ℝ (z - x) (z - y)
  rw [h1, h2, norm_smul, Real.norm_ofNat, mul_pow, norm_sub_rev y x] at hpar
  linarith

/-- Bruhat–Tits CAT(0) midpoint inequality in any real inner product space. -/
theorem euclid_cat0_midpoint_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z x y : E) :
    ‖z - ((1 / 2 : ℝ) • (x + y))‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖z - x‖ ^ 2 + (1 / 2 : ℝ) * ‖z - y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 :=
  (euclid_cat0_midpoint_eq z x y).le

/-! ### 4. Finite-place adelic product-formula balance -/

/-- If a valuation functional `φ` obeys the product formula `∑_{v ∈ sInf ∪ sFin} φ v = 0` on
    disjoint Archimedean/finite place sets and `φ v + d v ≥ 0` on `sFin`, then the Archimedean
    total is bounded above by the finite-place defect sum `∑_{v ∈ sFin} d v`. -/
theorem adelic_product_formula_arch_le {V : Type*} [DecidableEq V] {sInf sFin : Finset V}
    (hdisj : Disjoint sInf sFin) {φ d : V → ℝ}
    (hprod : ∑ v ∈ sInf ∪ sFin, φ v = 0)
    (hfin : ∀ v ∈ sFin, 0 ≤ φ v + d v) :
    ∑ v ∈ sInf, φ v ≤ ∑ v ∈ sFin, d v := by
  rw [Finset.sum_union hdisj] at hprod
  have hsum_nonneg : 0 ≤ ∑ v ∈ sFin, (φ v + d v) :=
    Finset.sum_nonneg (fun v hv => hfin v hv)
  rw [Finset.sum_add_distrib] at hsum_nonneg
  linarith

/-- Shifted version allowing a Hodge/filtration overhead `H` on the total valuation sum. -/
theorem adelic_product_formula_with_shift {V : Type*} [DecidableEq V] {sInf sFin : Finset V}
    (hdisj : Disjoint sInf sFin) {φ d : V → ℝ} {H : ℝ}
    (hprod : ∑ v ∈ sInf ∪ sFin, φ v ≤ H)
    (hfin : ∀ v ∈ sFin, 0 ≤ φ v + d v) :
    ∑ v ∈ sInf, φ v ≤ H + ∑ v ∈ sFin, d v := by
  rw [Finset.sum_union hdisj] at hprod
  have hsum_nonneg : 0 ≤ ∑ v ∈ sFin, (φ v + d v) :=
    Finset.sum_nonneg (fun v hv => hfin v hv)
  rw [Finset.sum_add_distrib] at hsum_nonneg
  linarith

/-! ### 5. Group-orbit vanishing transfer (monodromy algebraic core) -/

/-- If every relation in a family `I` holds along the `G`-translates `g • x`, then every relation
    in `I` vanishes on the entire group orbit `MulAction.orbit G x`. -/
theorem orbit_vanishing_transfer {G X P : Type*} [Group G] [MulAction G X]
    (eval : P → X → Prop) {x : X} {I : Set P}
    (hstable : ∀ g : G, ∀ p ∈ I, eval p (g • x)) :
    ∀ y ∈ MulAction.orbit G x, ∀ p ∈ I, eval p y := by
  rintro y ⟨g, rfl⟩ p hp
  exact hstable g p hp

/-- Exact characterization of orbit-wide vanishing in terms of `G`-translate invariance. -/
theorem orbit_vanishing_iff {G X P : Type*} [Group G] [MulAction G X]
    (eval : P → X → Prop) (x : X) (I : Set P) :
    (∀ g : G, ∀ p ∈ I, eval p (g • x)) ↔
      (∀ y ∈ MulAction.orbit G x, ∀ p ∈ I, eval p y) := by
  constructor
  · exact orbit_vanishing_transfer eval
  · intro h g p hp
    exact h (g • x) ⟨g, rfl⟩ p hp

end GoldbachCircleToolkit.TensorAdelicSoftMax
