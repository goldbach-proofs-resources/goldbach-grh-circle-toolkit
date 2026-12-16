import Mathlib

/-!
# Basic inequalities for finite products and finite sums of real numbers

Nine short lemmas that the task files of CGandGameEngineLearner/goldbach-proofs keep proving
over and over as local helpers, collected under one name so that they can be cited instead.

* `prod_le_prod_nonneg`, `real_prod_le_one`: a pointwise comparison of nonnegative real
  factors compares the products, and a product of factors in `[0, 1]` is at most one.  Both
  are the library's `Finset.prod_le_prod₀` and `Finset.prod_le_one₀`, which are hard to find
  under those names; the versions without the circle need a type class that the real numbers
  do not carry.
* `finset_prod_rpow`: a real power of a product of nonnegative factors is the product of
  the powers.
* `prod_one_sub_ge_one_sub_sum`: the Weierstrass form `1 - ∑ a i ≤ ∏ (1 - a i)` for
  `0 ≤ a i ≤ 1`, with no assumption on the sum.
* `abs_finset_prod_le_one_int`: a product of integers of absolute value at most one has
  absolute value at most one.
* `log_power_over_power`: `(log n) ^ k / n ^ s` tends to zero along the naturals.
* `ev_rpow`: `a * u ^ p ≤ u ^ q` eventually, when `p < q`.
* `rpow_eq_sqrt_rpow_mul_two`: `x ^ r = (sqrt x) ^ (2 * r)` for `0 ≤ x`.
* `nat_log_two_le`: `Nat.log 2 u ≤ 2 * log u`.

## Attribution

**Adapted.**  The statements are those of the upstream files named in
`docs/attribution.d/RealProdSumBasicKit.md` (CGandGameEngineLearner/goldbach-proofs,
Apache-2.0).  The proofs of `finset_prod_rpow`, `prod_one_sub_ge_one_sub_sum`,
`log_power_over_power`, `ev_rpow`, `rpow_eq_sqrt_rpow_mul_two` and `nat_log_two_le` are
upstream's; `prod_le_prod_nonneg`, `real_prod_le_one` and `abs_finset_prod_le_one_int` are
proved through library lemmas instead of by induction on the set.
-/

namespace GoldbachCircleToolkit.RealProdSumBasic

open Finset Filter Topology
open scoped BigOperators

/-! ### Products of nonnegative real factors -/

/-- A pointwise comparison of nonnegative real factors compares the products.  This is the
library's `Finset.prod_le_prod₀`; it is restated because that name is hard to find, and
because `Finset.prod_le_prod` without the nonnegativity hypothesis does not apply to the
real numbers.  `MajorArcGRH.prod_le_prod_subset`, in the conditional tier, is the
subset-monotonicity form of the same comparison. -/
theorem prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
  Finset.prod_le_prod₀ h0 h

/-- A product of real factors in `[0, 1]` is at most one: the library's
`Finset.prod_le_one₀`, under a name that is easier to find. -/
theorem real_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  Finset.prod_le_one₀ h0 h1

/-- A real power of a product of nonnegative factors is the product of the powers.  The
library has this for a natural exponent (`Finset.prod_pow`); for a real exponent the
multiplicativity `Real.mul_rpow` needs both factors nonnegative, which is where the
hypothesis enters. -/
theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- The Weierstrass form of the product of the factors `1 - a i`: for `0 ≤ a i ≤ 1`,
`1 - ∑ a i ≤ ∏ (1 - a i)`, with no assumption on the sum (once the sum exceeds one the
left side is negative and the right side is nonnegative).
`GoldbachCircleToolkit.FiniteProductBounds.one_sub_sum_le_prod_one_sub` is the same
inequality under the extra hypothesis `∑ a i ≤ 1`. -/
theorem prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 := ha0 x (Finset.mem_insert_self x s)
    have hx1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

/-- A product of integers each of absolute value at most one has absolute value at most
one.  `Finset.abs_prod` moves the absolute value onto the factors and `Finset.prod_le_one₀`
finishes. -/
theorem abs_finset_prod_le_one_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) hf

/-! ### Powers and the logarithm -/

/-- A power of the logarithm divided by a positive power tends to zero along the naturals.
The library's `isLittleO_log_rpow_rpow_atTop` is the real version; this is its restriction to
the natural numbers, with `Real.rpow_natCast` applied. -/
theorem log_power_over_power (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (Real.log n) ^ k / (n : ℝ) ^ s) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- Eventually, `u ^ q` dominates `a * u ^ p` when `p < q`, whatever the sign of `a` and of
`p`.  `GoldbachCircleToolkit.EpsilonPowerBounds.eventually_mul_rpow_le` is the version along
the natural numbers, with `q = p + δ`. -/
theorem ev_rpow (a p q : ℝ) (hpq : p < q) :
    ∀ᶠ u : ℝ in Filter.atTop, a * u ^ p ≤ u ^ q := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < q - p)).eventually_ge_atTop a] with u hu ha
  have h : u ^ q = u ^ (q - p) * u ^ p := by rw [← Real.rpow_add hu]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hu.le _)

/-- A real power of a nonnegative number is the `2 r`-th power of its square root. -/
theorem rpow_eq_sqrt_rpow_mul_two {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    x ^ r = (Real.sqrt x) ^ (2 * r) := by
  rw [Real.rpow_mul (Real.sqrt_nonneg x), Real.rpow_two, Real.sq_sqrt hx]

/-- The base-two natural logarithm is at most twice the natural logarithm: from
`Real.natLog_le_logb` and the lower bound `Real.log_two_gt_d9` on `log 2`. -/
theorem nat_log_two_le {u : ℕ} (hu : 1 ≤ u) :
    (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb u 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]

end GoldbachCircleToolkit.RealProdSumBasic
