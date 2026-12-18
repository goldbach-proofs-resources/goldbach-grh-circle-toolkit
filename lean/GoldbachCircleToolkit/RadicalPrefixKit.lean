/-
Radical-prefix product bounds for odd-perfect abundancy (pure Mathlib).

For a nonempty finite set `A` of primes `p ≥ 5` whose reciprocal-deficiency product
`∏ p ∈ A, (1 - 1/p)` is at most `1/2` while deleting the maximum crosses above `1/2`,
the prime product `∏ p ∈ A, p` is bounded by `(8/5)^(2^|A|) - (8/5)^(2^(|A|-1))` when
`5 ∈ A`, and by the same expression with base `3/2` in the rough variant when `5 ∉ A`.

Main results:
* `radical_prefix_bound_five`: the bound with base `8/5` under the hypothesis `5 ∈ A`;
* `radical_prefix_bound_rough`: the bound with base `8/5` or `3/2` according to `5 ∈ A`.

The two main theorems are adapted (not an independent rewrite) from the platform modules
`Conjectures.OddPerfect.BlueFiveStartRadicalPrefix` and
`Conjectures.OddPerfect.RoughStartRadicalPrefix` (Apache-2.0, `goldbach-proofs`; see the
repository `LICENSE`), which are original Lean formalizations of the same statements for
the odd-perfect-number programme. The private helper lemmas are carried over from those
modules; the 23 helpers shared by both are byte-identical there and appear here once.
Full attribution lives in `docs/attribution.d/RadicalPrefixKit.md`.

Mathematical source: the elementary prefix-product ("Stone's theorem") argument of the
odd-perfect-number programme. Pure Mathlib; no extra assumptions and no `radical`
definition.
-/
import Mathlib

namespace GoldbachCircleToolkit.RadicalPrefixKit

open Finset

private noncomputable def F (r : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 ^ r) - x ^ (2 ^ (r - 1))

private lemma pow_two_eq_add_self {r : ℕ} (hr : 1 ≤ r) :
    2 ^ r = 2 ^ (r - 1) + 2 ^ (r - 1) := by
  have h : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
  conv_lhs => rw [h, pow_succ]
  ring

private lemma F_eq_sq_sub {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    F r x = (x ^ (2 ^ (r - 1))) ^ 2 - x ^ (2 ^ (r - 1)) := by
  unfold F
  rw [pow_two_eq_add_self hr, pow_add, sq]

private lemma F_mono {r : ℕ} (hr : 1 ≤ r) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    F r x ≤ F r y := by
  rw [F_eq_sq_sub hr, F_eq_sq_sub hr]
  set u := x ^ (2 ^ (r - 1))
  set v := y ^ (2 ^ (r - 1))
  have hu : 1 ≤ u := one_le_pow₀ hx
  have huv : u ≤ v := pow_le_pow_left₀ (by linarith) hxy _
  nlinarith

private lemma F_pow_two_pow {r l : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    F r (x ^ (2 ^ l)) = F (r + l) x := by
  unfold F
  rw [← pow_mul, ← pow_mul]
  have h1 : 2 ^ l * 2 ^ r = 2 ^ (r + l) := by rw [← pow_add, add_comm]
  have h2 : 2 ^ l * 2 ^ (r - 1) = 2 ^ (r + l - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [h1, h2]

private lemma mul_F_le_F {r : ℕ} (hr : 1 ≤ r) {d α T : ℝ}
    (hd : 1 ≤ d) (hα : 1 ≤ α) (hT : 1 ≤ T) (hbound : d * α ^ (2 ^ r) ≤ T ^ (2 ^ r)) :
    d * F r α ≤ F r T := by
  rw [F_eq_sq_sub hr, F_eq_sq_sub hr]
  set X := α ^ (2 ^ (r - 1))
  set Y := T ^ (2 ^ (r - 1))
  have hX : 1 ≤ X := one_le_pow₀ hα
  have hY : 1 ≤ Y := one_le_pow₀ hT
  have hsq : d * X ^ 2 ≤ Y ^ 2 := by
    simpa only [X, Y, ← pow_mul, show 2 ^ (r - 1) * 2 = 2 ^ r by
      rw [pow_two_eq_add_self hr]; ring] using hbound
  rcases le_or_gt Y (d * X) with hle | hlt
  · nlinarith
  · have hXY : X ≤ Y := by nlinarith
    have hdX2 : d * X ^ 2 ≤ d * X * Y := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hXY (by positivity)
    nlinarith

private lemma log_one_sub_inv_step {y z : ℝ} (hy : 1 < y) (hz : 1 < z) :
    (Real.log y - Real.log z) / (y - 1) ≤ Real.log (1 - 1 / y) - Real.log (1 - 1 / z) := by
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hz1 : 0 < z - 1 := by linarith
  have h1 : Real.log ((y * (z - 1)) / (z * (y - 1))) ≤ (y * (z - 1)) / (z * (y - 1)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (y / z) ≤ y / z - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2' : Real.log (y / z) / (y - 1) ≤ (y / z - 1) / (y - 1) :=
    div_le_div_of_nonneg_right h2 hy1.le
  have hlog1 : Real.log ((y * (z - 1)) / (z * (y - 1))) =
      Real.log (1 - 1 / z) - Real.log (1 - 1 / y) := by
    have heq : (y * (z - 1)) / (z * (y - 1)) = (1 - 1 / z) / (1 - 1 / y) := by
      field_simp
    have hzne : 1 - 1 / z ≠ 0 := (sub_pos.mpr ((div_lt_one hz0).mpr hz)).ne'
    have hyne : 1 - 1 / y ≠ 0 := (sub_pos.mpr ((div_lt_one hy0).mpr hy)).ne'
    rw [heq, Real.log_div hzne hyne]
  have hlog2 : Real.log (y / z) = Real.log y - Real.log z :=
    Real.log_div hy0.ne' hz0.ne'
  have hcancel : ((y * (z - 1)) / (z * (y - 1)) - 1) + (y / z - 1) / (y - 1) = 0 := by
    field_simp
    ring
  rw [hlog1] at h1
  rw [hlog2] at h2'
  linarith

private lemma abel_sum (m : ℕ) (c d : ℕ → ℝ) :
    ∑ i ∈ range (m + 1), c i * d i =
      c m * (∑ i ∈ range (m + 1), d i) +
      ∑ l ∈ range m, (c l - c (l + 1)) * (∑ i ∈ range (l + 1), d i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun l => (c l - c (l + 1)) * _),
      sum_range_succ (f := d) (n := m + 1)]
    ring

private lemma cook_lemma_strict {k : ℕ} (hk : 1 ≤ k) {z y : ℕ → ℝ}
    (hz1 : ∀ i < k, 1 < z i) (hy1 : ∀ i < k, 1 < y i)
    (hymono : ∀ i j, i ≤ j → j < k → y i ≤ y j)
    (hpref : ∀ l, 1 ≤ l → l ≤ k → ∏ i ∈ range l, z i < ∏ i ∈ range l, y i) :
    ∏ i ∈ range k, (1 - 1 / z i) < ∏ i ∈ range k, (1 - 1 / y i) := by
  have hzpos : ∀ i ∈ range k, 0 < z i := fun i hi => by linarith [hz1 i (mem_range.mp hi)]
  have hypos : ∀ i ∈ range k, 0 < y i := fun i hi => by linarith [hy1 i (mem_range.mp hi)]
  have hz1sub : ∀ i ∈ range k, 0 < 1 - 1 / z i := fun i hi => by
    have := hz1 i (mem_range.mp hi)
    rw [sub_pos, div_lt_one (by linarith)]
    exact this
  have hy1sub : ∀ i ∈ range k, 0 < 1 - 1 / y i := fun i hi => by
    have := hy1 i (mem_range.mp hi)
    rw [sub_pos, div_lt_one (by linarith)]
    exact this
  have hprodz : 0 < ∏ i ∈ range k, (1 - 1 / z i) := prod_pos hz1sub
  have hprody : 0 < ∏ i ∈ range k, (1 - 1 / y i) := prod_pos hy1sub
  rw [← Real.log_lt_log_iff hprodz hprody,
    Real.log_prod (fun i hi => (hz1sub i hi).ne'),
    Real.log_prod (fun i hi => (hy1sub i hi).ne')]
  have hstep : ∑ i ∈ range k, (1 / (y i - 1)) * (Real.log (y i) - Real.log (z i)) ≤
      ∑ i ∈ range k, (Real.log (1 - 1 / y i) - Real.log (1 - 1 / z i)) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    simpa only [one_div_mul_eq_div] using log_one_sub_inv_step (hy1 i hi') (hz1 i hi')
  have hdiff_pos : ∀ l, 1 ≤ l → l ≤ k →
      0 < ∑ i ∈ range l, (Real.log (y i) - Real.log (z i)) := by
    intro l hl1 hlk
    have hzp : 0 < ∏ i ∈ range l, z i := prod_pos (fun i hi => hzpos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk)))
    have hyp : 0 < ∏ i ∈ range l, y i := prod_pos (fun i hi => hypos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk)))
    have hlt := (Real.log_lt_log_iff hzp hyp).mpr (hpref l hl1 hlk)
    rw [Real.log_prod (fun i hi => (hzpos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk))).ne'),
      Real.log_prod (fun i hi => (hypos i (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) hlk))).ne')] at hlt
    rw [sum_sub_distrib]
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have habel := abel_sum m (fun i => 1 / (y i - 1)) (fun i => Real.log (y i) - Real.log (z i))
  have hlast : 0 < (1 / (y m - 1)) * ∑ i ∈ range (m + 1), (Real.log (y i) - Real.log (z i)) := by
    apply mul_pos
    · have := hy1 m (by omega)
      positivity
    · exact hdiff_pos (m + 1) (by omega) le_rfl
  have hrest : 0 ≤ ∑ l ∈ range m, (1 / (y l - 1) - 1 / (y (l + 1) - 1)) *
      ∑ i ∈ range (l + 1), (Real.log (y i) - Real.log (z i)) := by
    apply sum_nonneg
    intro l hl
    have hl' := mem_range.mp hl
    apply mul_nonneg
    · have hyl : 0 < y l - 1 := by linarith [hy1 l (by omega)]
      have hyl1 : 0 < y (l + 1) - 1 := by linarith [hy1 (l + 1) (by omega)]
      have hle : y l - 1 ≤ y (l + 1) - 1 := by linarith [hymono l (l + 1) (by omega) (by omega)]
      have := one_div_le_one_div_of_le hyl hle
      linarith
    · exact (hdiff_pos (l + 1) (by omega) (by omega)).le
  rw [sum_sub_distrib] at hstep
  linarith

private lemma exists_prefix_prod_le {k : ℕ} (hk : 1 ≤ k) {z y : ℕ → ℝ}
    (hz1 : ∀ i < k, 1 < z i) (hy1 : ∀ i < k, 1 < y i)
    (hymono : ∀ i j, i ≤ j → j < k → y i ≤ y j)
    (hprod : ∏ i ∈ range k, (1 - 1 / y i) ≤ ∏ i ∈ range k, (1 - 1 / z i)) :
    ∃ l, 1 ≤ l ∧ l ≤ k ∧ ∏ i ∈ range l, y i ≤ ∏ i ∈ range l, z i := by
  by_contra h
  push Not at h
  exact not_lt_of_ge hprod (cook_lemma_strict hk hz1 hy1 hymono h)

private noncomputable def cal (r : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  if i + 1 < r then 1 + α ^ (2 ^ i) else α ^ (2 ^ i)

private lemma cal_gt_one {r : ℕ} {α : ℝ} (hα : 2 ≤ α) (i : ℕ) :
    1 < cal r α i := by
  unfold cal
  have hp : 2 ≤ α ^ (2 ^ i) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ α ^ 1 := by linarith
      _ ≤ α ^ (2 ^ i) := pow_le_pow_right₀ (by linarith) (Nat.one_le_two_pow)
  split_ifs <;> linarith

private lemma prod_cal_prefix {r : ℕ} {α : ℝ} {l : ℕ} (hl : l < r) :
    (α - 1) * ∏ i ∈ range l, cal r α i = α ^ (2 ^ l) - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, ← mul_assoc, ih (by omega)]
    have hlt : l + 1 < r := hl
    simp only [cal, hlt, ↓reduceIte]
    rw [pow_succ, pow_mul, sq]
    ring

private lemma prod_cal_full {r : ℕ} (hr : 1 ≤ r) (α : ℝ) :
    (α - 1) * ∏ i ∈ range r, cal r α i = F r α := by
  have hsplit : ∏ i ∈ range r, cal r α i = (∏ i ∈ range (r - 1), cal r α i) * cal r α (r - 1) := by
    rw [← prod_range_succ, Nat.sub_add_cancel hr]
  rw [hsplit, ← mul_assoc, prod_cal_prefix (by omega)]
  have hnot : ¬ ((r - 1) + 1 < r) := by omega
  simp only [cal, hnot, ↓reduceIte]
  rw [F_eq_sq_sub hr]
  ring

private lemma sum_two_pow (m : ℕ) : ∑ i ∈ range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

private lemma prod_one_sub_inv_cal {r : ℕ} (hr : 1 ≤ r) {α : ℝ} (hα : 2 ≤ α) :
    ∏ i ∈ range r, (1 - 1 / cal r α i) = (α - 1) / α := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hterm : ∀ i ∈ range (r - 1),
      1 - 1 / cal r α i = α ^ (2 ^ i) / cal r α i := by
    intro i hi
    have hi' : i + 1 < r := by have := mem_range.mp hi; omega
    simp only [cal, hi', ↓reduceIte]
    have hpos : 0 < 1 + α ^ (2 ^ i) := by positivity
    field_simp
    ring
  have hsplit : ∏ i ∈ range r, (1 - 1 / cal r α i) =
      (∏ i ∈ range (r - 1), (1 - 1 / cal r α i)) * (1 - 1 / cal r α (r - 1)) := by
    rw [← prod_range_succ, Nat.sub_add_cancel hr]
  rw [hsplit, prod_congr rfl hterm, prod_div_distrib]
  have hnum : ∏ i ∈ range (r - 1), α ^ (2 ^ i) = α ^ (2 ^ (r - 1) - 1) := by
    rw [prod_pow_eq_pow_sum, sum_two_pow]
  have hden_eq := prod_cal_prefix (r := r) (α := α) (l := r - 1) (by omega)
  have hlast_cal : cal r α (r - 1) = α ^ (2 ^ (r - 1)) := by
    have hnot : ¬ (r - 1 + 1 < r) := by omega
    simp only [cal, hnot, ↓reduceIte]
  have hpow_split : α ^ (2 ^ (r - 1)) = α * α ^ (2 ^ (r - 1) - 1) := by
    have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ, mul_comm]
  rw [hnum, hlast_cal]
  have hpow_ne : α ^ (2 ^ (r - 1) - 1) ≠ 0 := pow_ne_zero _ hα0.ne'
  have hsub_ne : α ^ (2 ^ (r - 1)) - 1 ≠ 0 := by
    have : 2 ≤ α ^ (2 ^ (r - 1)) := by
      calc (2 : ℝ) ≤ α ^ 1 := by simp [hα]
        _ ≤ α ^ (2 ^ (r - 1)) := pow_le_pow_right₀ (by linarith) Nat.one_le_two_pow
    linarith
  have hden_val : ∏ i ∈ range (r - 1), cal r α i = (α ^ (2 ^ (r - 1)) - 1) / (α - 1) := by
    rw [eq_div_iff hα1.ne', mul_comm]
    exact hden_eq
  rw [hden_val, hpow_split]
  have hsub_ne' : α * α ^ (2 ^ (r - 1) - 1) - 1 ≠ 0 := by rwa [← hpow_split]
  have hsub_ne'' : α ^ (2 ^ (r - 1) - 1) * α - 1 ≠ 0 := by rwa [mul_comm]
  field_simp [hsub_ne', hsub_ne'']

private lemma prod_le_one_range (n : ℕ) (f : ℕ → ℝ)
    (h0 : ∀ i < n, 0 ≤ f i) (h1 : ∀ i < n, f i ≤ 1) :
    ∏ i ∈ range n, f i ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    have hprev := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have hprev0 : 0 ≤ ∏ i ∈ range n, f i := prod_nonneg (fun i hi => h0 i (by have := mem_range.mp hi; omega))
    have hfn0 := h0 n (by omega)
    have hfn1 := h1 n (by omega)
    nlinarith

private lemma pow_le_prod_range (n : ℕ) (c : ℝ) (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hle : ∀ i < n, c ≤ f i) :
    c ^ n ≤ ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, prod_range_succ]
    have hprod0 : 0 ≤ ∏ i ∈ range n, f i :=
      prod_nonneg (fun i hi => hc.trans (hle i (by have := mem_range.mp hi; omega)))
    exact mul_le_mul (ih (fun i hi => hle i (by omega))) (hle n (by omega)) hc hprod0

private lemma usual_bound :
    ∀ r : ℕ, 1 ≤ r →
    ∀ (a b : ℕ), 1 ≤ a → a < b →
    ∀ (y : ℕ → ℕ), (∀ i < r, 2 ≤ y i) →
    (∀ i j, i ≤ j → j < r → y i ≤ y j) →
    (∏ i ∈ range r, (1 - 1 / (y i : ℝ))) ≤ (a : ℝ) / b →
    (a : ℝ) / b < (∏ i ∈ range (r - 1), (1 - 1 / (y i : ℝ))) →
    (a : ℝ) * ∏ i ∈ range r, (y i : ℝ) ≤ F r ((a : ℝ) + 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr a b ha hab y hy2 hymono hle hgt
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hα : (2 : ℝ) ≤ (a : ℝ) + 1 := by linarith
    have hfrac : (a : ℝ) / b ≤ ((a : ℝ) + 1 - 1) / ((a : ℝ) + 1) := by
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      rw [add_sub_cancel_right]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hab'
    have hprod_le : ∏ i ∈ range r, (1 - 1 / (y i : ℝ)) ≤
        ∏ i ∈ range r, (1 - 1 / cal r ((a : ℝ) + 1) i) := by
      rw [prod_one_sub_inv_cal hr hα]
      exact hle.trans hfrac
    obtain ⟨l, hl1, hlr, hpref⟩ := exists_prefix_prod_le (z := cal r ((a : ℝ) + 1)) (y := fun i => (y i : ℝ)) hr
      (fun i _ => cal_gt_one hα i)
      (fun i hi => by exact_mod_cast (show 1 < y i by have := hy2 i hi; omega))
      (fun i j hij hj => by exact_mod_cast hymono i j hij hj)
      hprod_le
    rcases eq_or_lt_of_le hlr with rfl | hlt
    · have hfull := prod_cal_full hr ((a : ℝ) + 1)
      rw [add_sub_cancel_right] at hfull
      calc (a : ℝ) * ∏ i ∈ range l, (y i : ℝ)
          ≤ (a : ℝ) * ∏ i ∈ range l, cal l ((a : ℝ) + 1) i :=
            mul_le_mul_of_nonneg_left hpref (by positivity)
        _ = F l ((a : ℝ) + 1) := hfull
    · let a' : ℕ := a * ∏ i ∈ range l, y i
      let b' : ℕ := b * ∏ i ∈ range l, (y i - 1)
      have hy_pos : ∀ i ∈ range r, 0 < y i := fun i hi => by have := hy2 i (mem_range.mp hi); omega
      have hy_sub_pos : ∀ i ∈ range r, 0 < y i - 1 := fun i hi => by have := hy2 i (mem_range.mp hi); omega
      have h1sub_eq : ∀ i ∈ range r, (1 - 1 / (y i : ℝ)) = ((y i - 1 : ℕ) : ℝ) / (y i : ℝ) := by
        intro i hi
        have h2 := hy2 i (mem_range.mp hi)
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hyne : (y i : ℝ) ≠ 0 := by exact_mod_cast (show y i ≠ 0 by omega)
        field_simp
      have hpref_prod_eq : ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) =
          (∏ i ∈ range l, ((y i - 1 : ℕ) : ℝ)) / (∏ i ∈ range l, (y i : ℝ)) := by
        rw [← prod_div_distrib]
        exact prod_congr rfl (fun i hi => h1sub_eq i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))
      have hpref_pos : 0 < ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) :=
        prod_pos (fun i hi => by
          have h2 : (2 : ℝ) ≤ y i := by exact_mod_cast hy2 i (lt_trans (mem_range.mp hi) hlt)
          rw [sub_pos, div_lt_one (by linarith)]; linarith)
      have hmid_le : ∏ i ∈ range (r - 1), (1 - 1 / (y i : ℝ)) ≤
          ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) := by
        have hsplit : r - 1 = l + (r - 1 - l) := by omega
        rw [hsplit, prod_range_add]
        have htail_le : ∏ i ∈ range (r - 1 - l), (1 - 1 / (y (l + i) : ℝ)) ≤ 1 := by
          apply prod_le_one_range
          · intro i hi
            have h2 : (2 : ℝ) ≤ y (l + i) := by exact_mod_cast hy2 (l + i) (by omega)
            rw [sub_nonneg, div_le_one (by linarith)]; linarith
          · intro i hi
            have h2 : (2 : ℝ) ≤ y (l + i) := by exact_mod_cast hy2 (l + i) (by omega)
            linarith [show (0 : ℝ) < 1 / (y (l + i) : ℝ) by positivity]
        nlinarith
      have hgt_pref : (a : ℝ) / b < ∏ i ∈ range l, (1 - 1 / (y i : ℝ)) := lt_of_lt_of_le hgt hmid_le
      have ha'1 : 1 ≤ a' := by
        apply Nat.mul_pos (by omega)
        exact Finset.prod_pos (fun i hi => hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))
      have ha'b' : a' < b' := by
        have hR : (a' : ℝ) < (b' : ℝ) := by
          simp only [a', b', Nat.cast_mul, Nat.cast_prod]
          rw [hpref_prod_eq] at hgt_pref
          have hden1 : 0 < ∏ i ∈ range l, (y i : ℝ) :=
            prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))
          rw [div_lt_div_iff₀ hbR hden1] at hgt_pref
          linarith
        exact_mod_cast hR
      have htail_eq : (a' : ℝ) / b' = ((a : ℝ) / b) / (∏ i ∈ range l, (1 - 1 / (y i : ℝ))) := by
        simp only [a', b', Nat.cast_mul, Nat.cast_prod, hpref_prod_eq]
        have hden1 : (∏ i ∈ range l, (y i : ℝ)) ≠ 0 :=
          (prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))).ne'
        have hden2 : (∏ i ∈ range l, ((y i - 1 : ℕ) : ℝ)) ≠ 0 :=
          (prod_pos (fun i hi => by exact_mod_cast hy_sub_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hlt)))).ne'
        field_simp
      have htail_le : ∏ i ∈ range (r - l), (1 - 1 / (y (l + i) : ℝ)) ≤ (a' : ℝ) / b' := by
        rw [htail_eq, le_div_iff₀ hpref_pos, mul_comm, ← prod_range_add, Nat.add_sub_of_le hlt.le]
        exact hle
      have htail_gt : (a' : ℝ) / b' < ∏ i ∈ range (r - l - 1), (1 - 1 / (y (l + i) : ℝ)) := by
        rw [htail_eq, div_lt_iff₀ hpref_pos, mul_comm, ← prod_range_add,
          show l + (r - l - 1) = r - 1 by omega]
        exact hgt
      have hsub := ih (r - l) (by omega) (by omega) a' b' ha'1 ha'b'
        (fun i => y (l + i))
        (fun i hi => hy2 (l + i) (by omega))
        (fun i j hij hj => hymono (l + i) (l + j) (by omega) (by omega))
        htail_le htail_gt
      have hprod_split : (a : ℝ) * ∏ i ∈ range r, (y i : ℝ) =
          (a' : ℝ) * ∏ i ∈ range (r - l), (y (l + i) : ℝ) := by
        have hr_eq : r = l + (r - l) := by omega
        conv_lhs => rw [hr_eq, prod_range_add]
        simp only [a', Nat.cast_mul, Nat.cast_prod]
        ring
      have ha'_bound : (a' : ℝ) + 1 ≤ ((a : ℝ) + 1) ^ (2 ^ l) := by
        have hcal_pref := prod_cal_prefix (r := r) (α := (a : ℝ) + 1) hlt
        rw [add_sub_cancel_right] at hcal_pref
        have ha'_le : (a' : ℝ) ≤ (a : ℝ) * ∏ i ∈ range l, cal r ((a : ℝ) + 1) i := by
          simp only [a', Nat.cast_mul, Nat.cast_prod]
          exact mul_le_mul_of_nonneg_left hpref (by positivity)
        linarith
      calc (a : ℝ) * ∏ i ∈ range r, (y i : ℝ)
          = (a' : ℝ) * ∏ i ∈ range (r - l), (y (l + i) : ℝ) := hprod_split
        _ ≤ F (r - l) ((a' : ℝ) + 1) := hsub
        _ ≤ F (r - l) (((a : ℝ) + 1) ^ (2 ^ l)) :=
            F_mono (by omega) (by exact_mod_cast (show 1 ≤ a' + 1 by omega)) ha'_bound
        _ = F r ((a : ℝ) + 1) := by
            rw [F_pow_two_pow (by omega), Nat.sub_add_cancel hlt.le]

private lemma stone_theorem1 {m : ℕ} (hm : 1 ≤ m) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hda : d ≤ a)
    {y : ℕ → ℕ} (hy2 : ∀ i < m, 2 ≤ y i)
    (hymono : ∀ i j, i ≤ j → j < m → y i ≤ y j)
    (hle : (∏ i ∈ range m, (1 - 1 / (y i : ℝ))) ≤ (a : ℝ) / ((a : ℝ) + d))
    (hgt : (a : ℝ) / ((a : ℝ) + d) < (∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)))) :
    ∃ κ, 1 ≤ κ ∧ κ ≤ m ∧
      (∏ i ∈ range κ, (y i : ℝ) ≤ ∏ i ∈ range κ, cal m (((a : ℝ) + d) / d) i) ∧
      (∀ T : ℝ, 1 ≤ T → (d : ℝ) * (((a : ℝ) + d) / d) ^ (2 ^ κ) ≤ T ^ (2 ^ κ) →
        (a : ℝ) * ∏ i ∈ range m, (y i : ℝ) ≤ F m T) := by
  set α : ℝ := ((a : ℝ) + d) / d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα2 : 2 ≤ α := by
    rw [show α = ((a : ℝ) + d) / d from rfl, le_div_iff₀ hd0]
    have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
    linarith
  have hα_sub : α - 1 = (a : ℝ) / d := by
    dsimp only [α]
    field_simp
    ring
  have hcal_prod : ∏ i ∈ range m, (1 - 1 / cal m α i) = (a : ℝ) / ((a : ℝ) + d) := by
    rw [prod_one_sub_inv_cal hm hα2, hα_sub]
    dsimp only [α]
    field_simp
  obtain ⟨κ, hκ1, hκm, hκpref⟩ := exists_prefix_prod_le (z := cal m α) (y := fun i => (y i : ℝ)) hm
    (fun i _ => cal_gt_one hα2 i)
    (fun i hi => by exact_mod_cast (show 1 < y i by have := hy2 i hi; omega))
    (fun i j hij hj => by exact_mod_cast hymono i j hij hj)
    (by rw [hcal_prod]; exact hle)
  refine ⟨κ, hκ1, hκm, hκpref, ?_⟩
  intro T hT hbound
  rcases eq_or_lt_of_le hκm with rfl | hκlt
  · have hfull := prod_cal_full hm α
    rw [hα_sub] at hfull
    have ha_eq : (a : ℝ) * ∏ i ∈ range κ, cal κ α i = (d : ℝ) * F κ α := by
      have : (a : ℝ) / d * ∏ i ∈ range κ, cal κ α i = F κ α := hfull
      have h' := congrArg (fun t => (d : ℝ) * t) this
      rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne'] at h'
      exact h'
    calc (a : ℝ) * ∏ i ∈ range κ, (y i : ℝ)
        ≤ (a : ℝ) * ∏ i ∈ range κ, cal κ α i :=
          mul_le_mul_of_nonneg_left hκpref (by positivity)
      _ = (d : ℝ) * F κ α := ha_eq
      _ ≤ F κ T := mul_F_le_F hm hd1 (by linarith) hT hbound
  · let a' : ℕ := a * ∏ i ∈ range κ, y i
    let b' : ℕ := (a + d) * ∏ i ∈ range κ, (y i - 1)
    have hy_pos : ∀ i ∈ range m, 0 < y i := fun i hi => by have := hy2 i (mem_range.mp hi); omega
    have hy_sub_pos : ∀ i ∈ range m, 0 < y i - 1 := fun i hi => by have := hy2 i (mem_range.mp hi); omega
    have h1sub_eq : ∀ i ∈ range m, (1 - 1 / (y i : ℝ)) = ((y i - 1 : ℕ) : ℝ) / (y i : ℝ) := by
      intro i hi
      have h2 := hy2 i (mem_range.mp hi)
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hyne : (y i : ℝ) ≠ 0 := by exact_mod_cast (show y i ≠ 0 by omega)
      field_simp
    have hpref_prod_eq : ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) =
        (∏ i ∈ range κ, ((y i - 1 : ℕ) : ℝ)) / (∏ i ∈ range κ, (y i : ℝ)) := by
      rw [← prod_div_distrib]
      exact prod_congr rfl (fun i hi => h1sub_eq i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))
    have hpref_pos : 0 < ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) :=
      prod_pos (fun i hi => by
        have h2 : (2 : ℝ) ≤ y i := by exact_mod_cast hy2 i (lt_trans (mem_range.mp hi) hκlt)
        rw [sub_pos, div_lt_one (by linarith)]; linarith)
    have hmid_le : ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) ≤
        ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) := by
      have hsplit : m - 1 = κ + (m - 1 - κ) := by omega
      rw [hsplit, prod_range_add]
      have htail_le : ∏ i ∈ range (m - 1 - κ), (1 - 1 / (y (κ + i) : ℝ)) ≤ 1 := by
        apply prod_le_one_range
        · intro i hi
          have h2 : (2 : ℝ) ≤ y (κ + i) := by exact_mod_cast hy2 (κ + i) (by omega)
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · intro i hi
          have h2 : (2 : ℝ) ≤ y (κ + i) := by exact_mod_cast hy2 (κ + i) (by omega)
          linarith [show (0 : ℝ) < 1 / (y (κ + i) : ℝ) by positivity]
      nlinarith
    have hgt_pref : (a : ℝ) / ((a : ℝ) + d) < ∏ i ∈ range κ, (1 - 1 / (y i : ℝ)) :=
      lt_of_lt_of_le hgt hmid_le
    have ha'1 : 1 ≤ a' := by
      apply Nat.mul_pos (by omega)
      exact Finset.prod_pos (fun i hi => hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))
    have ha'b' : a' < b' := by
      have hR : (a' : ℝ) < (b' : ℝ) := by
        simp only [a', b', Nat.cast_mul, Nat.cast_add, Nat.cast_prod]
        rw [hpref_prod_eq] at hgt_pref
        have hden1 : 0 < ∏ i ∈ range κ, (y i : ℝ) :=
          prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))
        rw [div_lt_div_iff₀ (by positivity) hden1] at hgt_pref
        linarith
      exact_mod_cast hR
    have htail_eq : (a' : ℝ) / b' = ((a : ℝ) / ((a : ℝ) + d)) / (∏ i ∈ range κ, (1 - 1 / (y i : ℝ))) := by
      simp only [a', b', Nat.cast_mul, Nat.cast_add, Nat.cast_prod, hpref_prod_eq]
      have hden1 : (∏ i ∈ range κ, (y i : ℝ)) ≠ 0 :=
        (prod_pos (fun i hi => by exact_mod_cast hy_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))).ne'
      have hden2 : (∏ i ∈ range κ, ((y i - 1 : ℕ) : ℝ)) ≠ 0 :=
        (prod_pos (fun i hi => by exact_mod_cast hy_sub_pos i (mem_range.mpr (lt_trans (mem_range.mp hi) hκlt)))).ne'
      field_simp
    have htail_le : ∏ i ∈ range (m - κ), (1 - 1 / (y (κ + i) : ℝ)) ≤ (a' : ℝ) / b' := by
      rw [htail_eq, le_div_iff₀ hpref_pos, mul_comm, ← prod_range_add, Nat.add_sub_of_le hκlt.le]
      exact hle
    have htail_gt : (a' : ℝ) / b' < ∏ i ∈ range (m - κ - 1), (1 - 1 / (y (κ + i) : ℝ)) := by
      rw [htail_eq, div_lt_iff₀ hpref_pos, mul_comm, ← prod_range_add,
        show κ + (m - κ - 1) = m - 1 by omega]
      exact hgt
    have hsub := usual_bound (m - κ) (by omega) a' b' ha'1 ha'b'
      (fun i => y (κ + i))
      (fun i hi => hy2 (κ + i) (by omega))
      (fun i j hij hj => hymono (κ + i) (κ + j) (by omega) (by omega))
      htail_le htail_gt
    have hprod_split : (a : ℝ) * ∏ i ∈ range m, (y i : ℝ) =
        (a' : ℝ) * ∏ i ∈ range (m - κ), (y (κ + i) : ℝ) := by
      have hm_eq : m = κ + (m - κ) := by omega
      conv_lhs => rw [hm_eq, prod_range_add]
      simp only [a', Nat.cast_mul, Nat.cast_prod]
      ring
    have ha'_bound : (a' : ℝ) + 1 ≤ T ^ (2 ^ κ) := by
      have hcal_pref := prod_cal_prefix (r := m) (α := α) hκlt
      rw [hα_sub] at hcal_pref
      have ha_cal : (a : ℝ) * ∏ i ∈ range κ, cal m α i = (d : ℝ) * (α ^ (2 ^ κ) - 1) := by
        have h' := congrArg (fun t => (d : ℝ) * t) hcal_pref
        rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne'] at h'
        exact h'
      have ha'_le : (a' : ℝ) ≤ (a : ℝ) * ∏ i ∈ range κ, cal m α i := by
        simp only [a', Nat.cast_mul, Nat.cast_prod]
        exact mul_le_mul_of_nonneg_left hκpref (by positivity)
      linarith
    calc (a : ℝ) * ∏ i ∈ range m, (y i : ℝ)
        = (a' : ℝ) * ∏ i ∈ range (m - κ), (y (κ + i) : ℝ) := hprod_split
      _ ≤ F (m - κ) ((a' : ℝ) + 1) := hsub
      _ ≤ F (m - κ) (T ^ (2 ^ κ)) :=
          F_mono (by omega) (by exact_mod_cast (show 1 ≤ a' + 1 by omega)) ha'_bound
      _ = F m T := by
          rw [F_pow_two_pow (by omega), Nat.sub_add_cancel hκlt.le]

private lemma three_pow_le_two_pow_two_pow {n : ℕ} (hn : 3 ≤ n) :
    (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h2k : (3 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
      have h1 : (3 : ℝ) ≤ (3 : ℝ) ^ k := by
        calc (3 : ℝ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by rw [pow_succ, mul_comm]
      _ ≤ (2 : ℝ) ^ (2 ^ k) * (2 : ℝ) ^ (2 ^ k) :=
          mul_le_mul h2k ih (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 ^ (k + 1)) := by rw [← pow_add, pow_succ, mul_two]

private lemma prod_cal_le_ratio_mul_pow {m κ : ℕ} (hκ1 : 1 ≤ κ) (hκm : κ ≤ m)
    {α : ℝ} (hα : 2 ≤ α) :
    ∏ i ∈ range κ, cal m α i ≤ α ^ (2 ^ κ) / (α - 1) := by
  have hα1 : 0 < α - 1 := by linarith
  rw [le_div_iff₀ hα1, mul_comm]
  rcases eq_or_lt_of_le hκm with rfl | hlt
  · rw [prod_cal_full hκ1 α, F]
    have : 0 ≤ α ^ (2 ^ (κ - 1)) := by positivity
    linarith
  · rw [prod_cal_prefix hlt]
    linarith

private lemma next_prime_ge {p q : ℕ} (_hp : p.Prime) (hq : q.Prime) (h : p < q) :
    (p = 5 → 7 ≤ q) ∧ (p = 7 → 11 ≤ q) ∧ (p ≥ 11 → 13 ≤ q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp5; subst hp5
    by_contra hlt
    have : q = 6 := by omega
    subst this; exact absurd hq (by decide)
  · intro hp7; subst hp7
    by_contra hlt
    have : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases this with rfl | rfl | rfl <;> exact absurd hq (by decide)
  · intro hp11
    by_contra hlt
    have : q = 12 := by omega
    subst this; exact absurd hq (by decide)


private lemma next_prime_ge_seven {p q : ℕ} (_hp : p.Prime) (hq : q.Prime) (h : p < q) :
    (7 ≤ p → 11 ≤ q) ∧ (11 ≤ p → 13 ≤ q) ∧ (13 ≤ p → 17 ≤ q) ∧ (17 ≤ p → 19 ≤ q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp7
    by_contra hlt
    have hq_cases : q = 8 ∨ q = 9 ∨ q = 10 := by omega
    rcases hq_cases with rfl | rfl | rfl <;> exact absurd hq (by decide)
  · intro hp11
    by_contra hlt
    have : q = 12 := by omega
    subst this; exact absurd hq (by decide)
  · intro hp13
    by_contra hlt
    have hq_cases : q = 14 ∨ q = 15 ∨ q = 16 := by omega
    rcases hq_cases with rfl | rfl | rfl <;> exact absurd hq (by decide)
  · intro hp17
    by_contra hlt
    have : q = 18 := by omega
    subst this; exact absurd hq (by decide)

/-- **Radical-prefix bound, five-start case.** Let `A` be a nonempty finite set of primes
`p ≥ 5` with `5 ∈ A`. If `∏ p ∈ A, (1 - 1/p) ≤ 1/2` while deleting the maximum makes the
product exceed `1/2`, then `∏ p ∈ A, p ≤ (8/5)^(2^|A|) - (8/5)^(2^(|A|-1))`. -/
theorem radical_prefix_bound_five (A : Finset ℕ) (hne : A.Nonempty) (h5 : 5 ∈ A)
    (hA : ∀ p ∈ A, 5 ≤ p ∧ p.Prime)
    (hle : (∏ p ∈ A, (1 - (1 : ℚ) / p)) ≤ 1 / 2)
    (hgt : (1 : ℚ) / 2 < ∏ p ∈ A.erase (A.max' hne), (1 - (1 : ℚ) / p)) :
    (∏ p ∈ A, (p : ℚ)) ≤ (8 / 5 : ℚ) ^ (2 ^ A.card) - (8 / 5 : ℚ) ^ (2 ^ (A.card - 1)) := by
  classical
  let k := A.card
  let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
  let pseq : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else 0
  have he_mem : ∀ i : Fin k, e i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
  have he_surj : ∀ p ∈ A, ∃ j : Fin k, e j = p := by
    intro p hp
    have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact this
  have he_prime : ∀ i : Fin k, (e i).Prime := fun i => (hA (e i) (he_mem i)).2
  have he_ge5 : ∀ i : Fin k, 5 ≤ e i := fun i => (hA (e i) (he_mem i)).1
  have hk1 : 1 ≤ k := hne.card_pos
  have he0 : e ⟨0, by omega⟩ = 5 := by
    obtain ⟨j, hj⟩ := he_surj 5 h5
    have h0j : e ⟨0, by omega⟩ ≤ e j := e.monotone (show (⟨0, by omega⟩ : Fin k) ≤ j from Nat.zero_le j.val)
    have h5le := he_ge5 ⟨0, by omega⟩
    omega
  have hpseq0 : pseq 0 = 5 := by
    have h0k : 0 < k := by omega
    simp [pseq, h0k, he0]
  have hprod_A_eq : ∀ f : ℕ → ℝ, ∏ p ∈ A, f p = ∏ i ∈ range k, f (pseq i) := by
    intro f
    have hset : A = (range k).image pseq := by
      ext p
      simp only [mem_image, mem_range]
      constructor
      · intro hp
        obtain ⟨j, rfl⟩ := he_surj p hp
        exact ⟨j.val, j.isLt, by simp [pseq, j.isLt]⟩
      · rintro ⟨i, hi, rfl⟩
        simp only [pseq, hi, ↓reduceDIte]
        exact he_mem ⟨i, hi⟩
    rw [hset, prod_image]
    intro i hi j hj hij
    have hik := mem_range.mp hi
    have hjk := mem_range.mp hj
    simp only [pseq, hik, hjk, ↓reduceDIte] at hij
    exact congrArg Fin.val (e.injective hij)
  have hmax_eq : A.max' hne = e ⟨k - 1, by omega⟩ := by
    apply le_antisymm
    · apply max'_le
      intro p hp
      obtain ⟨j, rfl⟩ := he_surj p hp
      exact e.monotone (show j ≤ ⟨k - 1, by omega⟩ by show j.val ≤ k - 1; have := j.isLt; omega)
    · exact le_max' A _ (he_mem ⟨k - 1, by omega⟩)
  have hprod_erase_eq : ∀ f : ℕ → ℝ,
      ∏ p ∈ A.erase (A.max' hne), f p = ∏ i ∈ range (k - 1), f (pseq i) := by
    intro f
    have hset : A.erase (A.max' hne) = (range (k - 1)).image pseq := by
      ext x
      simp only [mem_erase, mem_image, mem_range]
      constructor
      · rintro ⟨hne_max, hxA⟩
        obtain ⟨j, rfl⟩ := he_surj x hxA
        refine ⟨j.val, ?_, by simp [pseq, j.isLt]⟩
        by_contra hge
        have hjlt := j.isLt
        have hjlast : j = ⟨k - 1, by omega⟩ := by
          apply Fin.ext
          change j.val = k - 1
          omega
        exact hne_max (by rw [hmax_eq, hjlast])
      · rintro ⟨i, hi, rfl⟩
        have hik : i < k := by omega
        simp only [pseq, hik, ↓reduceDIte]
        refine ⟨?_, he_mem ⟨i, hik⟩⟩
        rw [hmax_eq]
        exact (e.strictMono (show (⟨i, hik⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp; omega)).ne
    rw [hset, prod_image]
    intro i hi j hj hij
    have hik : i < k := by have := mem_range.mp hi; omega
    have hjk : j < k := by have := mem_range.mp hj; omega
    simp only [pseq, hik, hjk, ↓reduceDIte] at hij
    exact congrArg Fin.val (e.injective hij)
  have hleR : ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) ≤ 1 / 2 := by
    have hQ : ((∏ p ∈ A, (1 - (1 : ℚ) / p) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hle
    simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat] at hQ
    rwa [hprod_A_eq] at hQ
  have hgtR : (1 : ℝ) / 2 < ∏ i ∈ range (k - 1), (1 - 1 / (pseq i : ℝ)) := by
    have hQ : ((1 / 2 : ℚ) : ℝ) < ((∏ p ∈ A.erase (A.max' hne), (1 - (1 : ℚ) / p) : ℚ) : ℝ) := by
      exact_mod_cast hgt
    simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_ofNat] at hQ
    rwa [hprod_erase_eq] at hQ
  have hk3 : 3 ≤ k := by
    by_contra hklt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with hk1' | hk2'
    · have h1 : range k = range 1 := by congr 1
      have : ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) = 4 / 5 := by
        rw [h1, prod_range_one, hpseq0]; norm_num
      linarith
    · have hp1_ge : 7 ≤ pseq 1 := by
        have h1k : 1 < k := by omega
        have hlt : e ⟨0, by omega⟩ < e ⟨1, h1k⟩ := e.strictMono (show (⟨0, by omega⟩ : Fin k) < ⟨1, h1k⟩ by simp)
        rw [he0] at hlt
        have := (next_prime_ge (by decide) (he_prime ⟨1, h1k⟩) hlt).1 rfl
        simpa [pseq, h1k] using this
      have h2r : range k = range 2 := by congr 1
      have hprod2 : (24 : ℝ) / 35 ≤ ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) := by
        rw [h2r, prod_range_succ, prod_range_one, hpseq0]
        have hp1R : (7 : ℝ) ≤ pseq 1 := by exact_mod_cast hp1_ge
        have : (6 : ℝ) / 7 ≤ 1 - 1 / (pseq 1 : ℝ) := by
          have := one_div_le_one_div_of_le (show (0 : ℝ) < 7 by norm_num) hp1R
          linarith
        linarith
      linarith
  -- Now k >= 3, set p2 = pseq 1 >= 7, m = k - 2 >= 1, y i = pseq (i + 2)
  let p2 := pseq 1
  have hp2_prime : p2.Prime := by
    have h1k : 1 < k := by omega
    simpa [p2, pseq, h1k] using he_prime ⟨1, h1k⟩
  have hp2_ge7 : 7 ≤ p2 := by
    have h1k : 1 < k := by omega
    have hlt : e ⟨0, by omega⟩ < e ⟨1, h1k⟩ := e.strictMono (show (⟨0, by omega⟩ : Fin k) < ⟨1, h1k⟩ by simp)
    rw [he0] at hlt
    simpa [p2, pseq, h1k] using (next_prime_ge (by decide) (he_prime ⟨1, h1k⟩) hlt).1 rfl
  let m := k - 2
  have hm1 : 1 ≤ m := by omega
  let y : ℕ → ℕ := fun i => pseq (i + 2)
  have hy_prime : ∀ i < m, (y i).Prime := by
    intro i hi
    have hik : i + 2 < k := by omega
    simpa [y, pseq, hik] using he_prime ⟨i + 2, hik⟩
  have hy_strict : ∀ i j, i < j → j < m → y i < y j := by
    intro i j hij hj
    have hi : i + 2 < k := by omega
    have hj' : j + 2 < k := by omega
    simpa [y, pseq, hi, hj'] using e.strictMono (show (⟨i + 2, hi⟩ : Fin k) < ⟨j + 2, hj'⟩ by simp; omega)
  have hy_gt_p2 : ∀ i < m, p2 < y i := by
    intro i hi
    have h1k : 1 < k := by omega
    have hik : i + 2 < k := by omega
    simp [y, p2, pseq, h1k, hik]
  have hy2 : ∀ i < m, 2 ≤ y i := fun i hi => (hy_prime i hi).two_le
  have hymono : ∀ i j, i ≤ j → j < m → y i ≤ y j := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hy_strict i j hlt hj).le
  -- Peel off pseq 0 = 5 and pseq 1 = p2 from hleR and hgtR
  let a := 5 * p2
  let d := 3 * p2 - 8
  have ha1 : 1 ≤ a := by omega
  have hd1 : 1 ≤ d := by omega
  have hda : d ≤ a := by omega
  have had_eq : (a : ℝ) + d = 8 * ((p2 : ℝ) - 1) := by
    have : a + d = 8 * p2 - 8 := by omega
    have h1 : (a : ℝ) + d = ((a + d : ℕ) : ℝ) := by norm_cast
    rw [h1, this, Nat.cast_sub (by omega)]
    push_cast; ring
  have hfirst2 : ∏ i ∈ range 2, (1 - 1 / (pseq i : ℝ)) = (4 / 5) * (1 - 1 / (p2 : ℝ)) := by
    rw [prod_range_succ, prod_range_one, hpseq0]
    dsimp only [p2]
    norm_num
  have hpeel_le : ∏ i ∈ range m, (1 - 1 / (y i : ℝ)) ≤ (a : ℝ) / ((a : ℝ) + d) := by
    have hrange : range k = range (2 + m) := by congr 1; omega
    have hsplit := hleR
    rw [hrange, prod_range_add, hfirst2] at hsplit
    have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast (show 0 < p2 by omega)
    have hcoeff : (4 / 5 : ℝ) * (1 - 1 / (p2 : ℝ)) = ((a : ℝ) + d) / (2 * (a : ℝ)) := by
      rw [had_eq]
      simp only [a, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    have htail_eq : ∏ i ∈ range m, (1 - 1 / (pseq (2 + i) : ℝ)) =
        ∏ i ∈ range m, (1 - 1 / (y i : ℝ)) := by
      apply prod_congr rfl; intro i _; simp [y, add_comm]
    rw [hcoeff, htail_eq] at hsplit
    have hpos_ad : (0 : ℝ) < (a : ℝ) + d := by positivity
    have hpos_2a : (0 : ℝ) < 2 * (a : ℝ) := by positivity
    rw [le_div_iff₀ hpos_ad]
    have h' := mul_le_mul_of_nonneg_left hsplit (show (0 : ℝ) ≤ 2 * (a : ℝ) by positivity)
    rw [← mul_assoc, mul_div_cancel₀ _ hpos_2a.ne'] at h'
    linarith
  have hpeel_gt : (a : ℝ) / ((a : ℝ) + d) < ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) := by
    have hrange : range (k - 1) = range (2 + (m - 1)) := by congr 1; omega
    have hsplit := hgtR
    rw [hrange, prod_range_add, hfirst2] at hsplit
    have hp2pos : (0 : ℝ) < p2 := by exact_mod_cast (show 0 < p2 by omega)
    have hcoeff : (4 / 5 : ℝ) * (1 - 1 / (p2 : ℝ)) = ((a : ℝ) + d) / (2 * (a : ℝ)) := by
      rw [had_eq]
      simp only [a, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    have htail_eq : ∏ i ∈ range (m - 1), (1 - 1 / (pseq (2 + i) : ℝ)) =
        ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) := by
      apply prod_congr rfl; intro i _; simp [y, add_comm]
    rw [hcoeff, htail_eq] at hsplit
    have hpos_ad : (0 : ℝ) < (a : ℝ) + d := by positivity
    have hpos_2a : (0 : ℝ) < 2 * (a : ℝ) := by positivity
    rw [div_lt_iff₀ hpos_ad]
    have h' := mul_lt_mul_of_pos_left hsplit hpos_2a
    rw [← mul_assoc, mul_div_cancel₀ _ hpos_2a.ne'] at h'
    linarith
  -- Apply Stone's Theorem 1
  obtain ⟨κ, hκ1, hκm, hκpref, hstone⟩ :=
    stone_theorem1 hm1 ha1 hd1 hda hy2 hymono hpeel_le hpeel_gt
  set α : ℝ := ((a : ℝ) + d) / d
  set T : ℝ := ((8 / 5 : ℝ) ^ 4)
  have hT1 : (1 : ℝ) ≤ T := by dsimp only [T]; norm_num
  have hα2 : 2 ≤ α := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hda' : (d : ℝ) ≤ a := by exact_mod_cast hda
    rw [show α = ((a : ℝ) + d) / d from rfl, le_div_iff₀ hd0]; linarith
  have hbound : (d : ℝ) * α ^ (2 ^ κ) ≤ T ^ (2 ^ κ) := by
    by_cases hp2_7 : p2 = 7
    · have ha35 : a = 35 := by omega
      have hd13 : d = 13 := by omega
      have hα_val : α = 48 / 13 := by
        dsimp only [α]; rw [ha35, hd13]; norm_num
      have hκ3 : 3 ≤ κ := by
        by_contra hκlt3
        have hκ12 : κ = 1 ∨ κ = 2 := by omega
        rcases hκ12 with hκ_eq | hκ_eq
        · rw [hκ_eq] at hκpref
          have hy0 : 11 ≤ y 0 := (next_prime_ge hp2_prime (hy_prime 0 (by omega)) (hy_gt_p2 0 (by omega))).2.1 hp2_7
          have hcal0 : cal m α 0 ≤ 1 + α := by
            unfold cal; simp only [pow_zero, pow_one]; split_ifs <;> linarith
          have h1 : (11 : ℝ) ≤ y 0 := by exact_mod_cast hy0
          rw [prod_range_one, prod_range_one] at hκpref
          rw [hα_val] at hcal0 hκpref
          linarith
        · rw [hκ_eq] at hκpref
          have hy0 : 11 ≤ y 0 := (next_prime_ge hp2_prime (hy_prime 0 (by omega)) (hy_gt_p2 0 (by omega))).2.1 hp2_7
          have hy1 : 13 ≤ y 1 := by
            have := hy_strict 0 1 (by decide) (by omega)
            exact (next_prime_ge (hy_prime 0 (by omega)) (hy_prime 1 (by omega)) this).2.2 hy0
          have hcal2 := prod_cal_le_ratio_mul_pow (m := m) (κ := 2) (by decide) (by omega) hα2
          have hle2 : ∏ i ∈ range 2, (y i : ℝ) ≤ α ^ (2 ^ 2) / (α - 1) := hκpref.trans hcal2
          rw [prod_range_succ, prod_range_one] at hle2
          have hlhs : (143 : ℝ) ≤ (y 0 : ℝ) * (y 1 : ℝ) := by
            have h0 : (11 : ℝ) ≤ y 0 := by exact_mod_cast hy0
            have h1 : (13 : ℝ) ≤ y 1 := by exact_mod_cast hy1
            nlinarith
          rw [hα_val] at hle2
          norm_num at hle2
          linarith
      have hbase : (13 : ℝ) * (48 / 13 : ℝ) ^ 8 ≤ T ^ 8 := by dsimp only [T]; norm_num
      have hαT : (48 / 13 : ℝ) ≤ T := by dsimp only [T]; norm_num
      have h8le : 8 ≤ 2 ^ κ := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hκ3
      rw [hd13, hα_val]
      have hsplit : 2 ^ κ = 8 + (2 ^ κ - 8) := by omega
      rw [hsplit, pow_add, pow_add, ← mul_assoc]
      exact mul_le_mul hbase (pow_le_pow_left₀ (by norm_num) hαT _) (by positivity) (by positivity)
    · have hp2_ge11 : 11 ≤ p2 := by
        by_contra hlt
        have : p2 = 8 ∨ p2 = 9 ∨ p2 = 10 := by omega
        rcases this with h | h | h <;> (rw [h] at hp2_prime; exact absurd hp2_prime (by decide))
      have hα_le : α ≤ 16 / 5 := by
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        rw [show α = ((a : ℝ) + d) / d from rfl, div_le_iff₀ hd0, had_eq]
        have hd_eq : (d : ℝ) = 3 * (p2 : ℝ) - 8 := by
          dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hp2R : (11 : ℝ) ≤ p2 := by exact_mod_cast hp2_ge11
        linarith
      have hκ3 : 3 ≤ κ := by
        by_contra hκlt3
        have hκ12 : κ = 1 ∨ κ = 2 := by omega
        rcases hκ12 with hκ_eq | hκ_eq
        · rw [hκ_eq] at hκpref
          have hy0 : 13 ≤ y 0 := (next_prime_ge hp2_prime (hy_prime 0 (by omega)) (hy_gt_p2 0 (by omega))).2.2 hp2_ge11
          have hcal0 : cal m α 0 ≤ 1 + α := by
            unfold cal; simp only [pow_zero, pow_one]; split_ifs <;> linarith
          have h1 : (13 : ℝ) ≤ y 0 := by exact_mod_cast hy0
          rw [prod_range_one, prod_range_one] at hκpref
          linarith
        · rw [hκ_eq] at hκpref
          have hy0 : 13 ≤ y 0 := (next_prime_ge hp2_prime (hy_prime 0 (by omega)) (hy_gt_p2 0 (by omega))).2.2 hp2_ge11
          have hy1 : 15 ≤ y 1 := by
            have := hy_strict 0 1 (by decide) (by omega)
            have hpr := hy_prime 1 (by omega)
            by_contra hlt
            have : y 1 = 14 := by omega
            rw [this] at hpr; exact absurd hpr (by decide)
          have hcal2 := prod_cal_le_ratio_mul_pow (m := m) (κ := 2) (by decide) (by omega) hα2
          have hcal2' : α ^ (2 ^ 2) / (α - 1) ≤ (16 / 5 : ℝ) ^ 4 := by
            have h1 : α ^ 4 ≤ (16 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hα_le 4
            have h2 : (1 : ℝ) ≤ α - 1 := by linarith
            calc α ^ (2 ^ 2) / (α - 1) ≤ α ^ 4 / 1 := by
                  simpa only [show 2 ^ 2 = 4 by decide] using
                    div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
              _ = α ^ 4 := div_one _
              _ ≤ (16 / 5 : ℝ) ^ 4 := h1
          have hle2 : ∏ i ∈ range 2, (y i : ℝ) ≤ (16 / 5 : ℝ) ^ 4 := hκpref.trans (hcal2.trans hcal2')
          rw [prod_range_succ, prod_range_one] at hle2
          have hlhs : (195 : ℝ) ≤ (y 0 : ℝ) * (y 1 : ℝ) := by
            have h0 : (13 : ℝ) ≤ y 0 := by exact_mod_cast hy0
            have h1 : (15 : ℝ) ≤ y 1 := by exact_mod_cast hy1
            nlinarith
          norm_num at hle2
          linarith
      -- Now for all p2 >= 11 and κ >= 3: unified algebraic closure!
      have hp2_pow : (p2 : ℝ) ^ κ ≤ α ^ (2 ^ κ) := by
        have hlhs : (p2 : ℝ) ^ κ ≤ ∏ i ∈ range κ, (y i : ℝ) := by
          apply pow_le_prod_range κ (p2 : ℝ) (by positivity)
          intro i hi
          exact_mod_cast (hy_gt_p2 i (lt_of_lt_of_le hi hκm)).le
        have hrhs : ∏ i ∈ range κ, cal m α i ≤ α ^ (2 ^ κ) := by
          have h1 := prod_cal_le_ratio_mul_pow hκ1 hκm hα2
          have h2 : (1 : ℝ) ≤ α - 1 := by linarith
          calc ∏ i ∈ range κ, cal m α i ≤ α ^ (2 ^ κ) / (α - 1) := h1
            _ ≤ α ^ (2 ^ κ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
            _ = α ^ (2 ^ κ) := div_one _
        exact hlhs.trans (hκpref.trans hrhs)
      have hd_le_3p2 : (d : ℝ) ≤ 3 * (p2 : ℝ) := by
        have : d ≤ 3 * p2 := by omega
        exact_mod_cast this
      have hd_pow : (d : ℝ) ^ κ ≤ (3 : ℝ) ^ κ * α ^ (2 ^ κ) := by
        calc (d : ℝ) ^ κ ≤ (3 * (p2 : ℝ)) ^ κ := pow_le_pow_left₀ (by positivity) hd_le_3p2 κ
          _ = (3 : ℝ) ^ κ * (p2 : ℝ) ^ κ := mul_pow _ _ _
          _ ≤ (3 : ℝ) ^ κ * α ^ (2 ^ κ) := mul_le_mul_of_nonneg_left hp2_pow (by positivity)
      have hT_div_α : (2 : ℝ) ≤ T / α := by
        rw [le_div_iff₀ (by linarith)]
        dsimp only [T]
        linarith
      have hratio_ge2 : (2 : ℝ) ≤ T ^ κ / α ^ (κ + 1) := by
        have h1 : (8 : ℝ) ≤ (T / α) ^ κ := by
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ κ := pow_le_pow_right₀ (by norm_num) hκ3
            _ ≤ (T / α) ^ κ := pow_le_pow_left₀ (by norm_num) hT_div_α κ
        have h2 : T ^ κ / α ^ (κ + 1) = (T / α) ^ κ / α := by
          rw [div_pow T α κ, div_div, ← pow_succ α κ]
        rw [h2, le_div_iff₀ (by linarith)]
        linarith
      have hpow_comp : (3 : ℝ) ^ κ ≤ (T ^ κ / α ^ (κ + 1)) ^ (2 ^ κ) := by
        calc (3 : ℝ) ^ κ ≤ (2 : ℝ) ^ (2 ^ κ) := three_pow_le_two_pow_two_pow hκ3
          _ ≤ (T ^ κ / α ^ (κ + 1)) ^ (2 ^ κ) := pow_le_pow_left₀ (by norm_num) hratio_ge2 _
      have hfinal_pow : ((d : ℝ) * α ^ (2 ^ κ)) ^ κ ≤ (T ^ (2 ^ κ)) ^ κ := by
        have hα_pos : 0 < (α ^ (κ + 1)) ^ (2 ^ κ) := by positivity
        have h3 : (3 : ℝ) ^ κ * α ^ ((κ + 1) * 2 ^ κ) ≤ (T ^ (2 ^ κ)) ^ κ := by
          rw [div_pow, le_div_iff₀ hα_pos] at hpow_comp
          have hL : (α ^ (κ + 1)) ^ (2 ^ κ) = α ^ ((κ + 1) * 2 ^ κ) := (pow_mul α (κ + 1) (2 ^ κ)).symm
          have hR : (T ^ κ) ^ (2 ^ κ) = (T ^ (2 ^ κ)) ^ κ := pow_right_comm T κ (2 ^ κ)
          rw [hL, hR] at hpow_comp
          exact hpow_comp
        calc ((d : ℝ) * α ^ (2 ^ κ)) ^ κ
            = (d : ℝ) ^ κ * α ^ (κ * 2 ^ κ) := by rw [mul_pow, ← pow_mul, mul_comm (2 ^ κ)]
          _ ≤ ((3 : ℝ) ^ κ * α ^ (2 ^ κ)) * α ^ (κ * 2 ^ κ) :=
              mul_le_mul_of_nonneg_right hd_pow (by positivity)
          _ = (3 : ℝ) ^ κ * α ^ ((κ + 1) * 2 ^ κ) := by
              rw [mul_assoc, ← pow_add, show 2 ^ κ + κ * 2 ^ κ = (κ + 1) * 2 ^ κ by ring]
          _ ≤ (T ^ (2 ^ κ)) ^ κ := h3
      exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hfinal_pow
  -- Combine Stone's Theorem 1 with product splitting!
  have hmain := hstone T hT1 hbound
  have hA_prod_R : (∏ p ∈ A, (p : ℝ)) = (a : ℝ) * ∏ i ∈ range m, (y i : ℝ) := by
    rw [hprod_A_eq]
    have hrange : range k = range (2 + m) := by congr 1; omega
    rw [hrange, prod_range_add, prod_range_succ, prod_range_one, hpseq0]
    simp only [a, p2, y, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [add_comm]
  have hFT_eq : F m T = (8 / 5 : ℝ) ^ (2 ^ k) - (8 / 5 : ℝ) ^ (2 ^ (k - 1)) := by
    have h4 : T = (8 / 5 : ℝ) ^ (2 ^ 2) := by dsimp only [T]; norm_num
    rw [h4, F_pow_two_pow hm1, show m + 2 = k by omega, F]
  have hfinalR : (∏ p ∈ A, (p : ℝ)) ≤ (8 / 5 : ℝ) ^ (2 ^ k) - (8 / 5 : ℝ) ^ (2 ^ (k - 1)) := by
    rw [hA_prod_R, ← hFT_eq]
    exact hmain
  have hcast : ((∏ p ∈ A, (p : ℚ) : ℚ) : ℝ) ≤
      (((8 / 5 : ℚ) ^ (2 ^ A.card) - (8 / 5 : ℚ) ^ (2 ^ (A.card - 1)) : ℚ) : ℝ) := by
    simpa only [Rat.cast_prod, Rat.cast_natCast, Rat.cast_sub, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat, k] using hfinalR
  exact_mod_cast hcast

/-- **Radical-prefix bound, rough-start case.** Let `A` be a nonempty finite set of primes
`p ≥ 5`. If `∏ p ∈ A, (1 - 1/p) ≤ 1/2` while deleting the maximum makes the product
exceed `1/2`, then `∏ p ∈ A, p` is bounded by the same expression as in
`radical_prefix_bound_five` when `5 ∈ A`, and by its base-`3/2` analogue otherwise. -/
theorem radical_prefix_bound_rough (A : Finset ℕ) (hne : A.Nonempty)
    (hA : ∀ p ∈ A, 5 ≤ p ∧ p.Prime)
    (hle : (∏ p ∈ A, (1 - (1 : ℚ) / p)) ≤ 1 / 2)
    (hgt : (1 : ℚ) / 2 < ∏ p ∈ A.erase (A.max' hne), (1 - (1 : ℚ) / p)) :
    (∏ p ∈ A, (p : ℚ)) ≤ (if 5 ∈ A then (8 / 5 : ℚ) else 3 / 2) ^ (2 ^ A.card)
      - (if 5 ∈ A then (8 / 5 : ℚ) else 3 / 2) ^ (2 ^ (A.card - 1)) := by
  classical
  by_cases h5 : 5 ∈ A
  · simp only [h5, ↓reduceIte]
    exact radical_prefix_bound_five A hne h5 hA hle hgt
  · simp only [h5, ↓reduceIte]
    let k := A.card
    let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
    let pseq : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else 0
    have he_mem : ∀ i : Fin k, e i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
    have he_surj : ∀ p ∈ A, ∃ j : Fin k, e j = p := by
      intro p hp
      have : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
      exact this
    have he_prime : ∀ i : Fin k, (e i).Prime := fun i => (hA (e i) (he_mem i)).2
    have he_ge7 : ∀ i : Fin k, 7 ≤ e i := by
      intro i
      have h5i := (hA (e i) (he_mem i)).1
      have hne5 : e i ≠ 5 := fun h => h5 (h ▸ he_mem i)
      have hne6 : e i ≠ 6 := fun h => absurd (h ▸ he_prime i) (by decide)
      omega
    have hk1 : 1 ≤ k := hne.card_pos
    have hprod_A_eq : ∀ f : ℕ → ℝ, ∏ p ∈ A, f p = ∏ i ∈ range k, f (pseq i) := by
      intro f
      have hset : A = (range k).image pseq := by
        ext p
        simp only [mem_image, mem_range]
        constructor
        · intro hp
          obtain ⟨j, rfl⟩ := he_surj p hp
          exact ⟨j.val, j.isLt, by simp [pseq, j.isLt]⟩
        · rintro ⟨i, hi, rfl⟩
          simp only [pseq, hi, ↓reduceDIte]
          exact he_mem ⟨i, hi⟩
      rw [hset, prod_image]
      intro i hi j hj hij
      have hik := mem_range.mp hi
      have hjk := mem_range.mp hj
      simp only [pseq, hik, hjk, ↓reduceDIte] at hij
      exact congrArg Fin.val (e.injective hij)
    have hmax_eq : A.max' hne = e ⟨k - 1, by omega⟩ := by
      apply le_antisymm
      · apply max'_le
        intro p hp
        obtain ⟨j, rfl⟩ := he_surj p hp
        exact e.monotone (show j ≤ ⟨k - 1, by omega⟩ by show j.val ≤ k - 1; have := j.isLt; omega)
      · exact le_max' A _ (he_mem ⟨k - 1, by omega⟩)
    have hprod_erase_eq : ∀ f : ℕ → ℝ,
        ∏ p ∈ A.erase (A.max' hne), f p = ∏ i ∈ range (k - 1), f (pseq i) := by
      intro f
      have hset : A.erase (A.max' hne) = (range (k - 1)).image pseq := by
        ext x
        simp only [mem_erase, mem_image, mem_range]
        constructor
        · rintro ⟨hne_max, hxA⟩
          obtain ⟨j, rfl⟩ := he_surj x hxA
          refine ⟨j.val, ?_, by simp [pseq, j.isLt]⟩
          by_contra hge
          have hjlt := j.isLt
          have hjlast : j = ⟨k - 1, by omega⟩ := by
            apply Fin.ext; change j.val = k - 1; omega
          exact hne_max (by rw [hmax_eq, hjlast])
        · rintro ⟨i, hi, rfl⟩
          have hik : i < k := by omega
          simp only [pseq, hik, ↓reduceDIte]
          refine ⟨?_, he_mem ⟨i, hik⟩⟩
          rw [hmax_eq]
          exact (e.strictMono (show (⟨i, hik⟩ : Fin k) < ⟨k - 1, by omega⟩ by simp; omega)).ne
      rw [hset, prod_image]
      intro i hi j hj hij
      have hik : i < k := by have := mem_range.mp hi; omega
      have hjk : j < k := by have := mem_range.mp hj; omega
      simp only [pseq, hik, hjk, ↓reduceDIte] at hij
      exact congrArg Fin.val (e.injective hij)
    have hleR : ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) ≤ 1 / 2 := by
      have hQ : ((∏ p ∈ A, (1 - (1 : ℚ) / p) : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hle
      simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_ofNat] at hQ
      rwa [hprod_A_eq] at hQ
    have hgtR : (1 : ℝ) / 2 < ∏ i ∈ range (k - 1), (1 - 1 / (pseq i : ℝ)) := by
      have hQ : ((1 / 2 : ℚ) : ℝ) < ((∏ p ∈ A.erase (A.max' hne), (1 - (1 : ℚ) / p) : ℚ) : ℝ) := by
        exact_mod_cast hgt
      simp only [Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_ofNat] at hQ
      rwa [hprod_erase_eq] at hQ
    have hpseq_ge7 : ∀ i < k, 7 ≤ pseq i := fun i hi => by
      simp only [pseq, hi, ↓reduceDIte]; exact he_ge7 ⟨i, hi⟩
    have hpseq_prime : ∀ i < k, (pseq i).Prime := fun i hi => by
      simp only [pseq, hi, ↓reduceDIte]; exact he_prime ⟨i, hi⟩
    have hpseq_strict : ∀ i j, i < j → j < k → pseq i < pseq j := fun i j hij hj => by
      have hi : i < k := by omega
      simp only [pseq, hi, hj, ↓reduceDIte]
      exact e.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ by exact hij)
    have hk3 : 3 ≤ k := by
      by_contra hklt
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with hk1' | hk2'
      · have h1 : range k = range 1 := by congr 1
        rw [h1, prod_range_one] at hleR
        have h0 : (7 : ℝ) ≤ pseq 0 := by exact_mod_cast hpseq_ge7 0 (by omega)
        have : 1 / (pseq 0 : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) h0
        linarith
      · have h2 : range k = range 2 := by congr 1
        rw [h2, prod_range_succ, prod_range_one] at hleR
        have h0 : (7 : ℝ) ≤ pseq 0 := by exact_mod_cast hpseq_ge7 0 (by omega)
        have h1nat : 11 ≤ pseq 1 :=
          (next_prime_ge_seven (hpseq_prime 0 (by omega)) (hpseq_prime 1 (by omega))
            (hpseq_strict 0 1 (by omega) (by omega))).1 (hpseq_ge7 0 (by omega))
        have h1 : (11 : ℝ) ≤ pseq 1 := by exact_mod_cast h1nat
        have ha : (6 : ℝ) / 7 ≤ 1 - 1 / (pseq 0 : ℝ) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7) h0; linarith
        have hb : (10 : ℝ) / 11 ≤ 1 - 1 / (pseq 1 : ℝ) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 11) h1; linarith
        have hprod : (6 : ℝ) / 7 * (10 / 11) ≤ (1 - 1 / (pseq 0 : ℝ)) * (1 - 1 / (pseq 1 : ℝ)) :=
          mul_le_mul ha hb (by norm_num) (by linarith)
        linarith
    -- Peel p0 >= 7 and p1 >= 11 into Stone's Theorem 1
    let p0 : ℕ := pseq 0
    let p1 : ℕ := pseq 1
    have hp0_ge7 : 7 ≤ p0 := hpseq_ge7 0 (by omega)
    have hp0_pr : p0.Prime := hpseq_prime 0 (by omega)
    have hp1_pr : p1.Prime := hpseq_prime 1 (by omega)
    have hp01 : p0 < p1 := hpseq_strict 0 1 (by omega) (by omega)
    have hp1_ge11 : 11 ≤ p1 := (next_prime_ge_seven hp0_pr hp1_pr hp01).1 hp0_ge7
    let m : ℕ := k - 2
    have hm1 : 1 ≤ m := by omega
    let y : ℕ → ℕ := fun i => pseq (i + 2)
    have hy_prime : ∀ i < m, (y i).Prime := fun i hi => hpseq_prime (i + 2) (by omega)
    have hy_strict : ∀ i j, i < j → j < m → y i < y j := fun i j hij hj =>
      hpseq_strict (i + 2) (j + 2) (by omega) (by omega)
    have hy_ge13 : ∀ i < m, 13 ≤ y i := by
      intro i hi
      have h0 : 13 ≤ y 0 :=
        (next_prime_ge_seven hp1_pr (hy_prime 0 (by omega)) (hpseq_strict 1 2 (by omega) (by omega))).2.1 hp1_ge11
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact h0
      · have := hy_strict 0 i hpos hi; omega
    have hy2 : ∀ i < m, 2 ≤ y i := fun i hi => le_trans (by norm_num) (hy_ge13 i hi)
    have hymono : ∀ i j, i ≤ j → j < m → y i ≤ y j := fun i j hij hj => by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hy_strict i j hlt hj).le
    let a : ℕ := p0 * p1
    let d : ℕ := (p0 - 2) * (p1 - 2) - 2
    have hm45 : 45 ≤ (p0 - 2) * (p1 - 2) :=
      le_trans (by norm_num) (Nat.mul_le_mul (show 5 ≤ p0 - 2 by omega) (show 9 ≤ p1 - 2 by omega))
    have hd_eq : (d : ℝ) = (p0 : ℝ) * p1 - 2 * p0 - 2 * p1 + 2 := by
      have h1 : 2 ≤ (p0 - 2) * (p1 - 2) := by omega
      simp only [d]
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have ha1 : 1 ≤ a := Nat.mul_pos (by omega) (by omega)
    have hd1 : 1 ≤ d := by omega
    have hda : d ≤ a := by
      have : (p0 - 2) * (p1 - 2) ≤ p0 * p1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hfac01 : (1 - 1 / (p0 : ℝ)) * (1 - 1 / (p1 : ℝ)) = ((a : ℝ) + d) / (2 * a) := by
      have hp0ne : (p0 : ℝ) ≠ 0 := by exact_mod_cast (show p0 ≠ 0 by omega)
      have hp1ne : (p1 : ℝ) ≠ 0 := by exact_mod_cast (show p1 ≠ 0 by omega)
      have haR : (a : ℝ) = (p0 : ℝ) * p1 := by exact_mod_cast rfl
      rw [hd_eq, haR]
      field_simp
      ring
    have hfac01_pos : 0 < (1 - 1 / (p0 : ℝ)) * (1 - 1 / (p1 : ℝ)) := by
      have hp0R : (7 : ℝ) ≤ p0 := by exact_mod_cast hp0_ge7
      have hp1R : (11 : ℝ) ≤ p1 := by exact_mod_cast hp1_ge11
      have h1 : 0 < 1 - 1 / (p0 : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      have h2 : 0 < 1 - 1 / (p1 : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      exact mul_pos h1 h2
    have hsplit_any : ∀ (f : ℕ → ℝ) (r : ℕ),
        ∏ i ∈ range (2 + r), f (pseq i) = (f p0 * f p1) * ∏ i ∈ range r, f (y i) := by
      intro f r
      rw [prod_range_add, prod_range_succ, prod_range_one]
      refine congrArg₂ (· * ·) rfl ?_
      refine prod_congr rfl fun i _ => ?_
      dsimp only [y]; rw [add_comm]
    have hprod_split_le : ∏ i ∈ range k, (1 - 1 / (pseq i : ℝ)) =
        ((1 - 1 / (p0 : ℝ)) * (1 - 1 / (p1 : ℝ))) * ∏ i ∈ range m, (1 - 1 / (y i : ℝ)) := by
      have hk_eq : k = 2 + m := by omega
      rw [hk_eq]
      exact hsplit_any (fun t => 1 - 1 / (t : ℝ)) m
    have hprod_split_gt : ∏ i ∈ range (k - 1), (1 - 1 / (pseq i : ℝ)) =
        ((1 - 1 / (p0 : ℝ)) * (1 - 1 / (p1 : ℝ))) * ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) := by
      have hk_eq : k - 1 = 2 + (m - 1) := by omega
      rw [hk_eq]
      exact hsplit_any (fun t => 1 - 1 / (t : ℝ)) (m - 1)
    have hle_tail : ∏ i ∈ range m, (1 - 1 / (y i : ℝ)) ≤ (a : ℝ) / ((a : ℝ) + d) := by
      rw [hprod_split_le, hfac01] at hleR
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have had0 : (0 : ℝ) < (a : ℝ) + d := by positivity
      rw [le_div_iff₀ had0]
      have := mul_le_mul_of_nonneg_left hleR (show (0 : ℝ) ≤ 2 * a by positivity)
      have hcancel : (2 * (a : ℝ)) * (((a : ℝ) + d) / (2 * a) * ∏ i ∈ range m, (1 - 1 / (y i : ℝ))) =
          ((a : ℝ) + d) * ∏ i ∈ range m, (1 - 1 / (y i : ℝ)) := by field_simp
      rw [hcancel] at this
      linarith
    have hgt_tail : (a : ℝ) / ((a : ℝ) + d) < ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) := by
      rw [hprod_split_gt, hfac01] at hgtR
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
      have had0 : (0 : ℝ) < (a : ℝ) + d := by positivity
      rw [div_lt_iff₀ had0]
      have := mul_lt_mul_of_pos_left hgtR (show (0 : ℝ) < 2 * a by positivity)
      have hcancel : (2 * (a : ℝ)) * (((a : ℝ) + d) / (2 * a) * ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ))) =
          ((a : ℝ) + d) * ∏ i ∈ range (m - 1), (1 - 1 / (y i : ℝ)) := by field_simp
      rw [hcancel] at this
      linarith
    obtain ⟨κ, hκ1, hκm, hκpref, hstone⟩ := stone_theorem1 hm1 ha1 hd1 hda hy2 hymono hle_tail hgt_tail
    set α : ℝ := ((a : ℝ) + d) / d
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hα2 : 2 ≤ α := by
      rw [show α = ((a : ℝ) + d) / d from rfl, le_div_iff₀ hd0]
      have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
      linarith
    have hα_le : α ≤ 120 / 43 := by
      rw [show α = ((a : ℝ) + d) / d from rfl, div_le_iff₀ hd0]
      have haR : (a : ℝ) = (p0 : ℝ) * p1 := by exact_mod_cast rfl
      have hp0R : (7 : ℝ) ≤ p0 := by exact_mod_cast hp0_ge7
      have hp1R : (11 : ℝ) ≤ p1 := by exact_mod_cast hp1_ge11
      rw [haR, hd_eq]
      nlinarith
    have hpref_pow : ∏ i ∈ range κ, (y i : ℝ) ≤ α ^ (2 ^ κ) := by
      have h1 := prod_cal_le_ratio_mul_pow hκ1 hκm hα2
      have h2 : α ^ (2 ^ κ) / (α - 1) ≤ α ^ (2 ^ κ) := div_le_self (by positivity) (by linarith)
      exact hκpref.trans (h1.trans h2)
    have hκ4 : 4 ≤ κ := by
      by_contra hlt
      have hcases : κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [prod_range_one] at hpref_pow
        have hy0 : (13 : ℝ) ≤ y 0 := by exact_mod_cast hy_ge13 0 (by omega)
        have hpow : α ^ (2 ^ 1) ≤ (120 / 43 : ℝ) ^ (2 ^ 1) := pow_le_pow_left₀ (by linarith) hα_le _
        have hcomb : (13 : ℝ) ≤ (120 / 43 : ℝ) ^ (2 ^ 1) := hy0.trans (hpref_pow.trans hpow)
        norm_num at hcomb
      · rw [prod_range_succ, prod_range_one] at hpref_pow
        have hy0 : 13 ≤ y 0 := hy_ge13 0 (by omega)
        have hy1 : 17 ≤ y 1 :=
          (next_prime_ge_seven (hy_prime 0 (by omega)) (hy_prime 1 (by omega))
            (hy_strict 0 1 (by omega) (by omega))).2.2.1 hy0
        have hy0R : (13 : ℝ) ≤ y 0 := by exact_mod_cast hy0
        have hy1R : (17 : ℝ) ≤ y 1 := by exact_mod_cast hy1
        have hprod : (221 : ℝ) ≤ (y 0 : ℝ) * y 1 := by nlinarith
        have hpow : α ^ (2 ^ 2) ≤ (120 / 43 : ℝ) ^ (2 ^ 2) := pow_le_pow_left₀ (by linarith) hα_le _
        have hcomb : (221 : ℝ) ≤ (120 / 43 : ℝ) ^ (2 ^ 2) := hprod.trans (hpref_pow.trans hpow)
        norm_num at hcomb
      · rw [prod_range_succ, prod_range_succ, prod_range_one] at hpref_pow
        have hy0 : 13 ≤ y 0 := hy_ge13 0 (by omega)
        have hy1 : 17 ≤ y 1 :=
          (next_prime_ge_seven (hy_prime 0 (by omega)) (hy_prime 1 (by omega))
            (hy_strict 0 1 (by omega) (by omega))).2.2.1 hy0
        have hy2n : 19 ≤ y 2 :=
          (next_prime_ge_seven (hy_prime 1 (by omega)) (hy_prime 2 (by omega))
            (hy_strict 1 2 (by omega) (by omega))).2.2.2 hy1
        have hy0R : (13 : ℝ) ≤ y 0 := by exact_mod_cast hy0
        have hy1R : (17 : ℝ) ≤ y 1 := by exact_mod_cast hy1
        have hy2R : (19 : ℝ) ≤ y 2 := by exact_mod_cast hy2n
        have hprod01 : (221 : ℝ) ≤ (y 0 : ℝ) * y 1 := by
          calc (221 : ℝ) = 13 * 17 := by norm_num
            _ ≤ (y 0 : ℝ) * y 1 := mul_le_mul hy0R hy1R (by norm_num) (by linarith)
        have hprod : (4199 : ℝ) ≤ (y 0 : ℝ) * y 1 * y 2 := by
          calc (4199 : ℝ) = 221 * 19 := by norm_num
            _ ≤ ((y 0 : ℝ) * y 1) * y 2 := mul_le_mul hprod01 hy2R (by norm_num) (by linarith)
        have hpow : α ^ (2 ^ 3) ≤ (120 / 43 : ℝ) ^ (2 ^ 3) := pow_le_pow_left₀ (by linarith) hα_le _
        have hcomb : (4199 : ℝ) ≤ (120 / 43 : ℝ) ^ (2 ^ 3) := hprod.trans (hpref_pow.trans hpow)
        norm_num at hcomb
    -- Unified algebraic closure for 4 <= κ with T = (3/2)^4 = 81/16
    set T : ℝ := (81 : ℝ) / 16
    have hT1 : 1 ≤ T := by norm_num [T]
    have hp1_pow_le : (p1 : ℝ) ^ κ ≤ α ^ (2 ^ κ) := by
      have h1 : (p1 : ℝ) ^ κ ≤ ∏ i ∈ range κ, (y i : ℝ) := by
        calc (p1 : ℝ) ^ κ = ∏ _i ∈ range κ, (p1 : ℝ) := by rw [prod_const, card_range]
          _ ≤ ∏ i ∈ range κ, (y i : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => by
                have hi' : i < m := lt_of_lt_of_le (mem_range.mp hi) hκm
                have := hpseq_strict 1 (i + 2) (by omega) (by omega)
                exact_mod_cast this.le
      exact h1.trans hpref_pow
    have hd_le_p1sq : (d : ℝ) ≤ (p1 : ℝ) ^ 2 := by
      have haR : (a : ℝ) = (p0 : ℝ) * p1 := by exact_mod_cast rfl
      have hdaR : (d : ℝ) ≤ a := by exact_mod_cast hda
      have hp01R : (p0 : ℝ) ≤ p1 := by exact_mod_cast hp01.le
      have hmul : (p0 : ℝ) * p1 ≤ (p1 : ℝ) * p1 := mul_le_mul_of_nonneg_right hp01R (by positivity)
      rw [← sq] at hmul
      exact hdaR.trans (haR ▸ hmul)
    have hd_pow_le : (d : ℝ) ^ κ ≤ α ^ (2 * 2 ^ κ) := by
      calc (d : ℝ) ^ κ ≤ ((p1 : ℝ) ^ 2) ^ κ := pow_le_pow_left₀ (by positivity) hd_le_p1sq κ
        _ = ((p1 : ℝ) ^ κ) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (α ^ (2 ^ κ)) ^ 2 := pow_le_pow_left₀ (by positivity) hp1_pow_le 2
        _ = α ^ (2 * 2 ^ κ) := by rw [← pow_mul, mul_comm]
    have hα_k2 : α ^ (κ + 2) ≤ T ^ κ := by
      have hratio : (1161 : ℝ) / 640 ≤ T / α := by
        rw [le_div_iff₀ (by linarith)]
        dsimp only [T]
        linarith
      have h4 : (1161 / 640 : ℝ) ^ 4 ≤ (T / α) ^ κ := by
        calc (1161 / 640 : ℝ) ^ 4 ≤ (1161 / 640 : ℝ) ^ κ :=
              pow_le_pow_right₀ (by norm_num) hκ4
          _ ≤ (T / α) ^ κ := pow_le_pow_left₀ (by norm_num) hratio κ
      have hαsq : α ^ 2 ≤ (120 / 43 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hα_le 2
      have hnum : (120 / 43 : ℝ) ^ 2 ≤ (1161 / 640 : ℝ) ^ 4 := by norm_num
      have hcmp : α ^ 2 ≤ (T / α) ^ κ := hαsq.trans (hnum.trans h4)
      have hdiv_pow : (T / α) ^ κ = T ^ κ / α ^ κ := div_pow T α κ
      rw [hdiv_pow, le_div_iff₀ (by positivity)] at hcmp
      calc α ^ (κ + 2) = α ^ 2 * α ^ κ := by rw [pow_add, mul_comm]
        _ ≤ T ^ κ := hcmp
    have hstone_cond : (d : ℝ) * α ^ (2 ^ κ) ≤ T ^ (2 ^ κ) := by
      refine le_of_pow_le_pow_left₀ (by omega : κ ≠ 0) (by positivity) ?_
      calc ((d : ℝ) * α ^ (2 ^ κ)) ^ κ
          = (d : ℝ) ^ κ * (α ^ (2 ^ κ)) ^ κ := mul_pow _ _ _
        _ ≤ α ^ (2 * 2 ^ κ) * (α ^ (2 ^ κ)) ^ κ :=
            mul_le_mul_of_nonneg_right hd_pow_le (by positivity)
        _ = (α ^ (κ + 2)) ^ (2 ^ κ) := by
            rw [← pow_mul, ← pow_add, ← pow_mul]
            congr 1; ring
        _ ≤ (T ^ κ) ^ (2 ^ κ) := pow_le_pow_left₀ (by positivity) hα_k2 _
        _ = (T ^ (2 ^ κ)) ^ κ := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hmainR := hstone T hT1 hstone_cond
    have hFT : F m T = (3 / 2 : ℝ) ^ (2 ^ k) - (3 / 2 : ℝ) ^ (2 ^ (k - 1)) := by
      have hTpow : T = (3 / 2 : ℝ) ^ (2 ^ 2) := by norm_num [T]
      rw [hTpow, F_pow_two_pow hm1]
      have hmk : m + 2 = k := by omega
      rw [hmk, F]
    have hprod_A_real : (∏ p ∈ A, (p : ℝ)) = (a : ℝ) * ∏ i ∈ range m, (y i : ℝ) := by
      rw [hprod_A_eq (fun p => (p : ℝ))]
      have hk_eq : k = 2 + m := by omega
      rw [hk_eq, hsplit_any (fun t => (t : ℝ)) m]
      have haR : (a : ℝ) = (p0 : ℝ) * p1 := by exact_mod_cast rfl
      rw [haR]
    have hgoalR : (∏ p ∈ A, (p : ℝ)) ≤ (3 / 2 : ℝ) ^ (2 ^ k) - (3 / 2 : ℝ) ^ (2 ^ (k - 1)) := by
      rw [hprod_A_real, ← hFT]; exact hmainR
    have hgoalQ : ((∏ p ∈ A, (p : ℚ) : ℚ) : ℝ) ≤ (((3 / 2 : ℚ) ^ (2 ^ k) - (3 / 2 : ℚ) ^ (2 ^ (k - 1)) : ℚ) : ℝ) := by
      push_cast; exact hgoalR
    exact_mod_cast hgoalQ

end GoldbachCircleToolkit.RadicalPrefixKit
