/- Copyright (c) 2026 hoot22. Released under Apache-2.0; see LICENSE. -/
import GoldbachCircleToolkit.BinaryWeightSplitKit
import GoldbachCircleToolkit.GridAliasBudgetKit
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Fourier bounds for fixed binary weight

Use `discrepancy` for one affine residue class modulo an odd number.
Use `gridLayer` for an L1 bound over a power - of - four grid, or `sample` to
transfer it to other frequencies given a bound on sums of kernel norms.
The estimates are absolute, not relative to the size of a sparse layer.
-/

namespace GoldbachCircleToolkit.BinaryLayerFourier
open Finset
open GoldbachCircleToolkit.BinaryWeightSplit (w wDouble wOdd complement)

private theorem high (n a : ℕ) (ha : a < 2 ^ n) : w (2 ^ n + a) = 1 + w a := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at ha
    rw [show a = 0 by omega]; decide
  | succ n ih =>
    rw [pow_succ'] at ha ⊢
    have e : a = 2 * (a/2) ∨ a = 2 * (a/2) + 1 := by omega
    rcases e with e | e
    · rw [e, ← mul_add, wDouble, wDouble, ih (a/2) (by omega)]
    · rw [e, ← add_assoc, ← mul_add, wOdd, wOdd, ih (a/2) (by omega)]

private theorem weightBound (n a : ℕ) (ha : a < 2 ^ n) : w a ≤ n := by
  have h := complement (m := n) (x := a) (y := 2 ^ n - 1 - a) (by omega)
  omega

/-- Generating product, with `u` marking the integer and `z` its binary weight. -/
def poly (n : ℕ) (u z : ℂ) : ℂ := ∏ i ∈ range n, (1 + z * u ^ (2 ^ i))

/-- Expand the product without a sum over subsets. -/
theorem expansion (n : ℕ) (u z : ℂ) :
    poly n u z = ∑ x ∈ range (2 ^ n), u ^ x * z ^ (w x) := by
  induction n with
  | zero => simp [poly, show w 0 = 0 by rfl]
  | succ n ih =>
    have h : poly (n + 1) u z = poly n u z * (1 + z * u ^ (2 ^ n)) := by
      unfold poly; rw [prod_range_succ]
    rw [h, ih, show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; omega, sum_range_add, mul_add, mul_one, sum_mul]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [high n x (mem_range.mp hx), pow_add, pow_add, pow_one]; ring

private theorem shift (n l : ℕ) (u z : ℂ) :
    poly (n + l) u z = poly n u z * poly l (u ^ (2 ^ n)) z := by
  unfold poly
  rw [prod_range_add]
  simp only [pow_add, pow_mul]

private theorem unitPow {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) : ‖u ^ k‖ = 1 := by
  rw [norm_pow, hu, one_pow]

private theorem plain (n : ℕ) {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖poly n u z‖ ≤ (2:ℝ) ^ n := by
  rw [expansion]
  apply (norm_sum_le _ _).trans
  simp [norm_pow, hu, hz]

private theorem periodic {u : ℂ} {m : ℕ} (pm : 0 < m) (hu : u ^ m = 1) (h : u ≠ 1) (n : ℕ) :
    ‖poly n u 1‖ < (m:ℝ) := by
  have hn : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu pm.ne'
  have he : u ^ (2 ^ n) = u ^ (2 ^ n % m) := by
    nth_rw 1 [← Nat.mod_add_div (2 ^ n) m]
    rw [pow_add, pow_mul, hu, one_pow, mul_one]
  have eq : poly n u 1 = ∑ x ∈ range (2 ^ n % m), u ^ x := by
    rw [expansion]
    simp only [one_pow, mul_one, geom_sum_eq h, he]
  rw [eq]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  simp only [norm_pow, hn, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.mod_lt (2 ^ n) pm

-- If all these factors were large, their product would exceed the period bound.
private theorem smallPair {m k : ℕ} {u : ℂ} (pm : 0 < m) (hk : m ≤ 2 ^ k)
    (hu : u ^ m = 1) (h : u ≠ 1) : ∃ i < 2 * k, ‖1 + u ^ (2 ^ i)‖ ≤ 3/2 := by
  by_contra! bad
  have low (n : ℕ) (hn : n ≤ 2 * k) : (3/2:ℝ) ^ n ≤ ‖poly n u 1‖ := by
    induction n with
    | zero => simp [poly]
    | succ n ih =>
      have e : poly (n + 1) u 1 = poly n u 1 * (1 + u ^ (2 ^ n)) := by
        unfold poly; rw [prod_range_succ, one_mul]
      rw [e, norm_mul, pow_succ]
      exact mul_le_mul (ih (by omega)) (bad n (by omega)).le (by norm_num) (norm_nonneg _)
  have e : (2:ℝ) ^ k ≤ (3/2:ℝ) ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm : (m:ℝ) ≤ 2 ^ k := by exact_mod_cast hk
  exact (periodic pm hu h (2 * k)).not_ge (hm.trans (e.trans (low _ le_rfl)))

-- Use two adjacent digits to retain cancellation for an arbitrary marker.
private theorem contraction {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (ht : ‖1 + u‖ ≤ 3/2) : ‖poly 2 u z‖ ≤ (7/8:ℝ) * 2 ^ 2 := by
  have eq : poly 2 u z = (1 + z * u * (1 + u)) + z ^ 2 * u ^ 3 := by
    simp [poly, prod_range_succ]; ring
  rw [eq]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_one, norm_mul, norm_mul, hu, hz, one_mul, one_mul, norm_mul, norm_pow, norm_pow, hz, hu]
  linarith

private theorem oneBlock {m k : ℕ} {u z : ℂ} (pm : 0 < m) (hk : m ≤ 2 ^ k)
    (hu : u ^ m = 1) (h : u ≠ 1) (hz : ‖z‖ = 1) :
    ‖poly (2 * k + 1) u z‖ ≤ (7/8:ℝ) * 2 ^ (2 * k + 1) := by
  have nu := Complex.norm_eq_one_of_pow_eq_one hu pm.ne'
  obtain ⟨i, hi, good⟩ := smallPair pm hk hu h
  let j := 2 * k + 1 - (i + 2)
  have e : 2 * k + 1 = i + (2 + j) := by unfold j; omega
  rw [e, shift, shift 2 j, norm_mul, norm_mul]
  have h1 := plain i nu hz
  have h2 := contraction (unitPow nu (2 ^ i)) hz good
  have h3 := plain j (unitPow (unitPow nu (2 ^ i)) (2 ^ 2)) hz
  apply (mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans
  rw [pow_add, pow_add]; exact le_of_eq (by ring)

private theorem stable {m : ℕ} {u : ℂ} (hm : Odd m) (hu : u ^ m = 1) (h : u ≠ 1) (i : ℕ) :
    u ^ (2 ^ i) ≠ 1 := by
  intro e
  have hv : Nat.Coprime (2 ^ i) m := (Nat.coprime_two_left.mpr hm).pow_left i
  have ord : orderOf u ∣ 2 ^ i := orderOf_dvd_of_pow_eq_one e
  have ord' : orderOf u ∣ m := orderOf_dvd_of_pow_eq_one hu
  have ho : orderOf u = 1 := Nat.eq_one_of_dvd_one (by
    rw [← hv.gcd_eq_one]; exact Nat.dvd_gcd ord ord')
  have := pow_orderOf_eq_one u
  rw [ho, pow_one] at this
  exact h this

/-- Uniform cancellation over all unit weight markers, with a fully explicit constant. -/
theorem polyBound {m k : ℕ} {u z : ℂ} (hm : Odd m) (hk : m ≤ 2 ^ k)
    (hu : u ^ m = 1) (h : u ≠ 1) (hz : ‖z‖ = 1) (n b : ℕ) (hb : b * (2 * k + 1) ≤ n) :
    ‖poly n u z‖ ≤ (2:ℝ) ^ n * (7/8) ^ b := by
  have pm : 0 < m := by obtain ⟨i, hi⟩ := hm; omega
  induction b generalizing n u with
  | zero =>
    rw [pow_zero, mul_one]; exact plain n (Complex.norm_eq_one_of_pow_eq_one hu pm.ne') hz
  | succ b ih =>
    let l := 2 * k + 1
    let r := n - l
    have e : n = l + r := by unfold r l; rw [Nat.succ_mul] at hb; omega
    have hr : b * (2 * k + 1) ≤ r := by rw [Nat.succ_mul] at hb; unfold l at e; omega
    have e1 : (u ^ (2 ^ l)) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
    have h1 := oneBlock pm hk hu h hz
    have h2 := ih e1 (stable hm hu h l) r hr
    rw [e, shift, norm_mul]
    apply (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans
    rw [pow_add, pow_succ]; unfold l; exact le_of_eq (by ring)

private theorem orth {m : ℕ} {u : ℂ} (pm : 0 < m) (hu : IsPrimitiveRoot u m) (x y : ℕ) :
    (∑ j ∈ range m, (u ^ j) ^ x / (u ^ j) ^ y) = if x % m = y % m then (m:ℂ) else 0 := by
  have h := GridAliasBudgetKit.root_average pm hu ((x : ℤ) - y)
  have e (j : ℕ) : (u ^ j) ^ x / (u ^ j) ^ y = (u ^ ((x : ℤ) - y)) ^ j := by
    rw [zpow_sub₀ (hu.ne_zero pm.ne'), zpow_natCast, zpow_natCast, div_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j x, mul_comm j y]
  simp_rw [e]
  simp only [← Nat.modEq_iff_dvd] at h
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pm.ne'
  have he := congrArg (fun t : ℂ => (m : ℂ) * t) h
  rw [mul_inv_cancel_left₀ hm] at he
  rw [he]
  by_cases heq : x % m = y % m
  · simp [Nat.ModEq, heq]
  · simp [Nat.ModEq, Ne.symm heq, heq]

/-- Unnormalised Fourier sum of one complete binary weight layer. -/
def layerSum (n r : ℕ) (u : ℂ) : ℂ := ∑ x ∈ range (2 ^ n) with w x = r, u ^ x

private theorem distribute (s : Finset ℕ) (f : ℕ → ℂ) (x : ℂ) :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by
  simp only [div_eq_mul_inv, sum_mul]

private theorem extract {n r : ℕ} {v : ℂ} (hr : r ≤ n) (hv : IsPrimitiveRoot v (n + 1)) (u : ℂ) :
    ∑ j ∈ range (n + 1), poly n u (v ^ j) / (v ^ j) ^ r = (↑(n + 1:ℕ):ℂ) * layerSum n r u := by
  simp_rw [expansion, distribute, mul_div_assoc]
  rw [sum_comm, layerSum, sum_filter, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum, orth (Nat.succ_pos n) hv, Nat.mod_eq_of_lt (Nat.lt_succ_of_le
    (weightBound n x (mem_range.mp hx))), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr)]
  split <;> ring

/-- Fourier bound for a complete layer without selecting representatives. -/
theorem layerBound {m k n r : ℕ} {u : ℂ} (hm : Odd m) (hk : m ≤ 2 ^ k)
    (hu : u ^ m = 1) (h : u ≠ 1) (hr : r ≤ n) (b : ℕ) (hb : b * (2 * k + 1) ≤ n) :
    ‖layerSum n r u‖ ≤ (2:ℝ) ^ n * (7/8) ^ b := by
  obtain ⟨v, hv⟩ : ∃ v : ℂ, IsPrimitiveRoot v (n + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  have hnorm := hv.norm'_eq_one (Nat.succ_ne_zero n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n + 1:ℕ) by positivity)
  rw [← Complex.norm_natCast (n + 1), ← norm_mul, ← extract hr hv, Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (n + 1), (2:ℝ) ^ n * (7/8) ^ b := by
      apply sum_le_sum
      intro j _
      rw [norm_div, unitPow (unitPow hnorm j) r, div_one]
      exact polyBound hm hk hu h (unitPow hnorm j) n b hb
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Integers with `n` available bits and exactly `r` ones. -/
def layer (n r : ℕ) := (range (2 ^ n)).filter fun x => w x = r

private theorem layerStep (n r : ℕ) :
    #(layer (n + 1) r) = #(layer n r) + (if r = 0 then 0 else #(layer n (r - 1))) := by
  unfold layer
  simp only [Finset.card_filter]
  rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; omega, sum_range_add]
  congr 1
  cases r with
  | zero =>
    simp only [ite_true]
    apply sum_eq_zero
    intro x hx
    rw [high n x (mem_range.mp hx)]
    simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
    apply sum_congr rfl
    intro x hx
    rw [high n x (mem_range.mp hx)]
    simp only [Nat.add_comm 1, Nat.add_right_cancel_iff]

/-- Exact size, including the empty layer for `r > n`. -/
theorem layerCard (n r : ℕ) : #(layer n r) = n.choose r := by
  induction n generalizing r with
  | zero =>
    unfold layer
    rw [Finset.card_filter, pow_zero, Finset.sum_range_one, show w 0 = 0 by rfl]
    cases r <;> simp
  | succ n ih =>
    rw [layerStep, ih, ih]
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_succ_succ, Nat.add_comm]

/-- Count a residue of an affine image of the whole weight layer. -/
def affineCount (n r m a c z : ℕ) := #((layer n r).filter fun x => (a * x + c) % m = z % m)

private theorem countExpansion {m : ℕ} {u : ℂ} (pm : 0 < m) (hu : IsPrimitiveRoot u m)
    (n r a c z : ℕ) :
    (m:ℂ) * affineCount n r m a c z = ∑ j ∈ range m, (u ^ j) ^ c / (u ^ j) ^ z * layerSum n r ((u ^ j) ^ a) := by
  unfold affineCount
  rw [← sum_boole, mul_sum]
  unfold layerSum
  simp_rw [mul_sum]
  rw [sum_comm]
  unfold layer
  apply sum_congr rfl
  intro x _
  have e : (m:ℂ) * (if (a * x + c) % m = z % m then 1 else 0) =
      ∑ j ∈ range m, (u ^ j) ^ (a * x + c) / (u ^ j) ^ z := by
    rw [orth pm hu]; split <;> simp
  rw [e]
  apply sum_congr rfl
  intro j _
  rw [pow_add, pow_mul, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Uniform absolute discrepancy bound for any invertible affine map, including
    reflected arguments. All constants and losses are explicit. -/
theorem discrepancy {m k n r a : ℕ} (hm : Odd m) (hk : m ≤ 2 ^ k) (ha : m.Coprime a)
    (hr : r ≤ n) (b : ℕ) (hb : b * (2 * k + 1) ≤ n) (c z : ℕ) :
    |(m:ℝ) * affineCount n r m a c z - n.choose r| ≤ ((m:ℝ) - 1) * 2 ^ n * (7/8) ^ b := by
  have pm : 0 < m := by obtain ⟨i, hi⟩ := hm; omega
  obtain ⟨u, hu⟩ : ∃ u : ℂ, IsPrimitiveRoot u m :=
    ⟨_, Complex.isPrimitiveRoot_exp _ pm.ne'⟩
  have hnorm := hu.norm'_eq_one pm.ne'
  let F (j : ℕ) := (u ^ j) ^ c / (u ^ j) ^ z * layerSum n r ((u ^ j) ^ a)
  have ez : F 0 = (n.choose r : ℂ) := by
    have hh : layerSum n r 1 = (n.choose r : ℂ) := by
      rw [← layerCard, layerSum, layer]; simp
    simp [F, hh]
  have ex : (m:ℂ) * affineCount n r m a c z - n.choose r = ∑ j ∈ range (m - 1), F (j + 1) := by
    rw [countExpansion pm hu, ← ez]
    change (∑ j ∈ range m, F j) - F 0 = _
    nth_rw 1 [← Nat.sub_add_cancel pm]
    rw [sum_range_succ', add_sub_cancel_right]
  have eq : |(m:ℝ) * affineCount n r m a c z - n.choose r| =
      ‖(m:ℂ) * affineCount n r m a c z - n.choose r‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; simp
  rw [eq, ex]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (m - 1), (2:ℝ) ^ n * (7/8) ^ b := by
      apply sum_le_sum
      intro j hj
      have lt := mem_range.mp hj
      have ne : (u ^ (j + 1)) ^ a ≠ 1 := by
        rw [← pow_mul, mul_comm]
        intro e
        have dv := ha.dvd_of_dvd_mul_left ((hu.pow_eq_one_iff_dvd _).mp e)
        have := Nat.le_of_dvd (Nat.succ_pos j) dv
        omega
      have root : ((u ^ (j + 1)) ^ a) ^ m = 1 := by
        rw [← pow_mul, ← pow_mul, ← mul_assoc, mul_comm _ m, pow_mul, hu.pow_eq_one, one_pow]
      unfold F
      rw [norm_mul, norm_div, unitPow (unitPow hnorm _) _, unitPow (unitPow hnorm _) _, one_div, inv_one, one_mul]
      exact layerBound hm hk root ne hr b hb
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub pm, Nat.cast_one, mul_assoc]

private theorem para {x : ℂ} (hx : ‖x‖ = 1) : ‖1 + x‖ ^ 2 + ‖1 - x‖ ^ 2 = 4 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub,
    Complex.normSq_one, ← Complex.sq_norm, hx]; ring

private theorem cross {x : ℂ} (hx : ‖x‖ = 1) :
    (‖1 + x‖ + ‖1 - x‖) ^ 2 = 4 + 2 * ‖1 - x ^ 2‖ := by
  have hp : ‖1 - x ^ 2‖ = ‖1 + x‖ * ‖1 - x‖ := by
    rw [← norm_mul, show (1 + x) * (1 - x) = 1 - x ^ 2 by ring]
  rw [hp]; linarith [para hx]

private theorem paired {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖1 + y‖ * (‖1 + x‖ + ‖1 - x‖) + ‖1 - y‖ * (‖1 + Complex.I * x‖ + ‖1 - Complex.I * x‖) ≤ 37/5 := by
  have hi : ‖Complex.I * x‖ = 1 := by rw [norm_mul, Complex.norm_I, hx, mul_one]
  have hi' := cross hi
  rw [mul_pow, Complex.I_sq, neg_one_mul, sub_neg_eq_add] at hi'
  have hs : ‖1 + x ^ 2‖ + ‖1 - x ^ 2‖ ≤ 283/100 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 283/100)).mp
    nlinarith [para (unitPow hx 2), sq_nonneg (‖1 + x ^ 2‖ - ‖1 - x ^ 2‖)]
  let a := ‖1 + y‖
  let b := ‖1 - y‖
  let c := ‖1 + x‖ + ‖1 - x‖
  let d := ‖1 + Complex.I * x‖ + ‖1 - Complex.I * x‖
  have he : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = 4 * (c ^ 2 + d ^ 2) := by
    rw [← para hy]; unfold a b; ring
  have hh : c ^ 2 + d ^ 2 ≤ 8 + 2 * (283/100) := by unfold c d; linarith [cross hx]
  apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 37/5)).mp
  change (a * c + b * d) ^ 2 ≤ _
  linarith [sq_nonneg (a * d - b * c)]

/-- A strict saving over the Cauchy bound of two per pair of bits,
    uniform in the phase of the weight marker. -/
theorem fourBranches {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖poly 2 u z‖ + ‖poly 2 (Complex.I * u) z‖ + ‖poly 2 (-u) z‖ +
    ‖poly 2 (-(Complex.I * u)) z‖ ≤ 4 * (37/20:ℝ) := by
  have hd (v : ℂ) : poly 2 v z = (1 + z * v) * (1 + z * v ^ 2) := by
    simp [poly, prod_range_succ]
  have a := paired (x := z * u) (y := z * u ^ 2) (by rw [norm_mul, hz, hu, mul_one])
    (by rw [norm_mul, hz, norm_pow, hu, one_pow, mul_one])
  simp only [hd, norm_mul, neg_sq, mul_pow, Complex.I_sq, neg_one_mul, mul_neg,
    show z * (Complex.I * u) = Complex.I * (z * u) by ring, ← sub_eq_add_neg]
  linarith

private theorem fourStep {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖poly (2 + n) u z‖ + ‖poly (2 + n) (Complex.I * u) z‖ + ‖poly (2 + n) (-u) z‖ +
    ‖poly (2 + n) (-(Complex.I * u)) z‖ ≤ 4 * (37/20:ℝ) * ‖poly n (u ^ 4) z‖ := by
  have h (v : ℂ) : ‖poly (2 + n) v z‖ = ‖poly 2 v z‖ * ‖poly n (v ^ 4) z‖ := by
    rw [shift, norm_mul]; rfl
  have hi : Complex.I ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have he (v : ℂ) : (-v) ^ 4 = v ^ 4 := by ring
  simp only [h, he, mul_pow, hi, one_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (fourBranches hu hz) (norm_nonneg _)

/-- A concrete primitive grid with the orientation used in the four-way split. -/
theorem orientedGrid (j : ℕ) : ∃ v : ℂ, IsPrimitiveRoot v (4 ^ j) ∧
    ∀ i : ℕ, j = i + 1 → v ^ (4 ^ i) = Complex.I := by
  refine ⟨_, Complex.isPrimitiveRoot_exp _ (by positivity), ?_⟩
  intro i hi
  rw [← Complex.exp_nat_mul, hi, pow_succ, Nat.cast_mul]
  have hp : (↑(4 ^ i:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [show (↑(4 ^ i:ℕ):ℂ) * (2 * Real.pi * Complex.I / (↑(4 ^ i:ℕ) * ↑(4:ℕ))) =
    Real.pi / 2 * Complex.I by norm_num; field_simp; ring, Complex.exp_pi_div_two_mul_I]

/-- Unnormalised grid sum. `orientedGrid` supplies the root for every `j`, including zero. -/
theorem grid {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (j : ℕ)
    (hi : ∀ i : ℕ, j = i + 1 → v ^ (4 ^ i) = Complex.I) :
    (∑ a ∈ range (4 ^ j), ‖poly (2 * j) (v ^ a) z‖) ≤ (4 * (37/20:ℝ)) ^ j := by
  induction j generalizing v with
  | zero => simp [poly]
  | succ j ih =>
    have hp := hi j rfl
    have hq : ∀ i : ℕ, j = i + 1 → (v ^ 4) ^ (4 ^ i) = Complex.I := by
      intro i ei
      rw [← pow_mul, ← pow_succ', ← ei, hp]
    have bound := ih (unitPow hv 4) hq
    let M := 4 ^ j
    let f (a : ℕ) := ‖poly (2 + 2 * j) (v ^ a) z‖
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, show (4:ℕ) ^ (j + 1) = M + (M + (M + M)) by
      rw [pow_succ]; unfold M; omega]
    change (∑ a ∈ range (M + (M + (M + M))), f a) ≤ _
    rw [sum_range_add, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4 * (37/20)))
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    have ev : v ^ M = Complex.I := hp
    have hh (u : ℂ) : Complex.I * (Complex.I * u) = -u := by
      rw [← mul_assoc, ← sq, Complex.I_sq, neg_one_mul]
    unfold f
    simp only [pow_add, ev, hh, mul_neg]
    rw [← add_assoc, ← add_assoc]
    rw [← pow_mul, mul_comm 4 a, pow_mul]
    exact fourStep (unitPow hv a) hz (2 * j)

/-- The L1 saving survives exact extraction of any weight layer. -/
theorem gridLayer {v : ℂ} (hv : ‖v‖ = 1) (j r : ℕ) (hr : r ≤ 2 * j)
    (hi : ∀ i : ℕ, j = i + 1 → v ^ (4 ^ i) = Complex.I) :
    (∑ a ∈ range (4 ^ j), ‖layerSum (2 * j) r (v ^ a)‖) ≤ (4 * (37/20:ℝ)) ^ j := by
  let n := 2 * j
  obtain ⟨w, hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w (n + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  have hnorm := hw.norm'_eq_one (Nat.succ_ne_zero n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n + 1:ℕ) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ range (4 ^ j), ∑ b ∈ range (n + 1), ‖poly n (v ^ a) (w ^ b)‖ := by
      apply sum_le_sum
      intro a _
      rw [← Complex.norm_natCast (n + 1), ← norm_mul, ← extract hr hw]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro b _
      rw [norm_div, unitPow (unitPow hnorm b) r, div_one]
    _ ≤ ∑ _b ∈ range (n + 1), (4 * (37/20:ℝ)) ^ j := by
      rw [sum_comm]; exact sum_le_sum fun b _ => grid hv (unitPow hnorm b) j hi
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Interpolation kernel on an arbitrary root-of-unity grid. -/
noncomputable def gridKernel (m : ℕ) (u v : ℂ) := ∑ y ∈ range m, u ^ y / v ^ y

/-- On the grid the kernel vanishes away from the matching residue. -/
theorem gridKernel_eq {m : ℕ} {v : ℂ} (pm : 0 < m) (hv : IsPrimitiveRoot v m) (a b : ℕ) :
    gridKernel m (v ^ a) (v ^ b) = if a % m = b % m then (m : ℂ) else 0 := by
  rw [← orth pm hv, gridKernel]
  apply sum_congr rfl
  intro y _
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a y, mul_comm b y]

/-- Recover any polynomial of degree below `m` from its values at the roots. -/
theorem interpolate {m : ℕ} {v : ℂ} (pm : 0 < m) (hv : IsPrimitiveRoot v m)
    (c : ℕ → ℂ) (u : ℂ) :
    (m:ℂ) * (∑ x ∈ range m, (u ^ x * c x)) =
    ∑ a ∈ range m, (∑ x ∈ range m, (v ^ a) ^ x * c x) * gridKernel m u (v ^ a) := by
  unfold gridKernel
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x hx
  simp_rw [mul_sum]
  rw [sum_comm]
  have he (y : ℕ) (hy : y ∈ range m) :
      (∑ a ∈ range m, (v ^ a) ^ x * c x * (u ^ y / (v ^ a) ^ y)) =
        if x = y then (m:ℂ) * (u ^ x * c x) else 0 := by
    have ef (a : ℕ) : (v ^ a) ^ x * c x * (u ^ y / (v ^ a) ^ y) =
        (v ^ a) ^ x / (v ^ a) ^ y * (u ^ y * c x) := by simp only [div_eq_mul_inv]; ring
    simp_rw [ef]
    rw [← sum_mul, orth pm hv, Nat.mod_eq_of_lt (mem_range.mp hx),
      Nat.mod_eq_of_lt (mem_range.mp hy)]
    split <;> simp_all only [zero_mul]
  rw [sum_congr rfl he]
  simp [hx]

/-- Sampling at an arbitrary finite set, given an upper bound on kernel sums.
    The extra bits are left unrestricted and cost their trivial factor. -/
theorem sample {ι : Type*} (T : Finset ι) (U : ι → ℂ) (hu : ∀ i ∈ T, ‖U i‖ = 1)
    {v : ℂ} (j l r : ℕ) (hr : r ≤ 2 * j + l) (hv : IsPrimitiveRoot v (4 ^ j))
    (hi : ∀ i : ℕ, j = i + 1 → v ^ (4 ^ i) = Complex.I) {K : ℝ} (hk : 0 ≤ K)
    (rows : ∀ a ∈ range (4 ^ j), ∑ i ∈ T, ‖gridKernel (4 ^ j) (U i) (v ^ a)‖ ≤ K) :
    (↑(4 ^ j:ℕ):ℝ) * (∑ i ∈ T, ‖layerSum (2 * j + l) r (U i)‖) ≤
      (2:ℝ) ^ l * (4 * (37/20:ℝ)) ^ j * K := by
  let m := 4 ^ j
  have pm : 0 < m := by unfold m; positivity
  have mg : 2 ^ (2 * j) = m := by rw [pow_mul]; rfl
  have short (z : ℂ) (hz : ‖z‖ = 1) : (m:ℝ) * (∑ i ∈ T, ‖poly (2 * j) (U i) z‖) ≤
      (4 * (37/20:ℝ)) ^ j * K := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ T, ∑ a ∈ range m, ‖poly (2 * j) (v ^ a) z‖ * ‖gridKernel m (U i) (v ^ a)‖ := by
        apply sum_le_sum
        intro i _
        simp only [expansion, mg, ← norm_mul]
        rw [← Complex.norm_natCast m, ← norm_mul, interpolate pm hv (fun x => z ^ (w x))]
        exact norm_sum_le _ _
      _ ≤ (∑ a ∈ range m, ‖poly (2 * j) (v ^ a) z‖) * K := by
        rw [sum_comm, sum_mul]
        apply sum_le_sum
        intro a ha
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (rows a ha) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (grid (hv.norm'_eq_one pm.ne') hz j hi) hk
  let n := 2 * j + l
  obtain ⟨q, hq⟩ : ∃ q : ℂ, IsPrimitiveRoot q (n + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero n)⟩
  have hnorm := hq.norm'_eq_one (Nat.succ_ne_zero n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(n + 1:ℕ) by positivity)
  rw [mul_left_comm, mul_sum, mul_sum]
  calc
    _ ≤ ∑ i ∈ T, ∑ a ∈ range (n + 1), 2 ^ l * ((m:ℝ) * ‖poly (2 * j) (U i) (q ^ a)‖) := by
      apply sum_le_sum
      intro i hT
      rw [← Complex.norm_natCast (n + 1), ← norm_mul, ← extract hr hq]
      apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      rw [mul_sum]
      apply sum_le_sum
      intro a _
      rw [norm_div, unitPow (unitPow hnorm a) r, div_one, shift, norm_mul, mul_left_comm (2 ^ l:ℝ),
        mul_comm (2 ^ l:ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (plain l (unitPow (hu i hT) _) (unitPow hnorm a)) (norm_nonneg _)) (by positivity)
    _ ≤ ∑ _a ∈ range (n + 1), (2:ℝ) ^ l * ((4 * (37/20:ℝ)) ^ j * K) := by
      rw [sum_comm]; apply sum_le_sum
      intro a _
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (short _ (unitPow hnorm a)) (by positivity)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc (2 ^ l:ℝ)]

end GoldbachCircleToolkit.BinaryLayerFourier
