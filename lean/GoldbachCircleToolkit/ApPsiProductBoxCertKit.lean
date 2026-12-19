import Mathlib

/-!
# Arithmetic Progression Chebyshev ψ(x; q, a) Product-Box Certificate Kit

Adapted and generalized from `fchvvjchvccj-cmyk / -goldbach-ap-prime-error-bounds`
(commit `a7ba2a5`, Apache-2.0 license, author `fchvvjchvccj-cmyk`; upstream
modules `Task99Certificate.lean`, `Task99Grid.lean`, and `Task99Sieve.lean`).

Copyright (c) 2026 fchvvjchvccj-cmyk (original Task99 dyadic product-box
certificate, adaptive grid checker, and segmented prime-power sieve);
generalization to arbitrary rational square-root radii and packaging for
`goldbach-grh-circle-toolkit` under Apache-2.0.

## Overview

Provides a pure-Mathlib, zero-axiom finite-range verification engine for
explicit square-root error bounds of the Chebyshev prime-power counting
function in arithmetic progressions:

  `|(∑ k ∈ Finset.range (n + 1) with k % q = a % q, Λ(k)) - n / φ(q)| ≤ (scaledRadius / 10^10) * √n`

Main components:
- `factor`, `factor_eq`, `factor_pos`, `log_factor`: exact prime-power base
  multiplier satisfying `Real.log (factor n) = Λ(n)`.
- `ProductBox`: dyadic interval `[lower * 2^exponent, upper * 2^exponent]` with
  outward-rounded multiplication (`ProductBox.mul`, `ProductBox.update`) and
  certified `Real.log` bounds (`ProductBox.log_bounds`).
- `classProduct`, `log_classProduct`, `classProduct_between`, `classProduct_mono`:
  exact residue-class product whose logarithm equals `ψ(n; q, a)`.
- Parameterized window certificate (`ProductBox.windowOK`, `ProductBox.bound_between`)
  supporting any rational radius `scaledRadius / 10^10`.
- Block-by-block and adaptive-stride grid checkers (`checkBlocks`, `checkClass`,
  `checkModulus`, `checkGrid`, `checkGridClass`, `checkGridModulus`) with
  kernel-checkable soundness theorems.
- Verified segmented prime-power sieve (`sieveWeights`, `weightFromBlock`,
  `weightFromBlock_eq`) usable as a shared weight oracle across all moduli.
-/

namespace GoldbachCircleToolkit.ApPsiProductBoxCert

/-- Prime-power base multiplier: returns `p` when `n = p^k` (`k ≥ 1`), and `1` otherwise. -/
def factor (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
  let p := n.minFac
  if p = n then p else if p ^ Nat.log p n = n then p else 1

theorem factor_eq (n : ℕ) : factor n = if IsPrimePow n then n.minFac else 1 := by
  by_cases hn : n ≤ 1
  · have hnp : ¬ IsPrimePow n := fun h => by have := h.two_le; omega
    simp [factor, hn, hnp]
  have hp := Nat.minFac_prime (n := n) (by omega)
  by_cases hprime : n.minFac = n
  · have hpp : IsPrimePow n := hprime ▸ hp.isPrimePow
    simp [factor, hn, hprime, hpp]
  have hiff : IsPrimePow n ↔ n.minFac ^ Nat.log n.minFac n = n := by
    constructor
    · intro h
      obtain ⟨p, k, hpr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
      rw [hpr.pow_minFac hk.ne', Nat.log_pow hpr.one_lt]
    · intro he
      refine (isPrimePow_nat_iff n).mpr ⟨n.minFac, Nat.log n.minFac n, hp, ?_, he⟩
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at he
      omega
  simp [factor, hn, hprime, hiff]

theorem factor_pos (n : ℕ) : 0 < factor n := by
  rw [factor_eq]
  split
  · exact Nat.minFac_pos _
  · decide

theorem log_factor (n : ℕ) :
    Real.log (factor n : ℝ) = ArithmeticFunction.vonMangoldt n := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow n <;> simp [factor_eq, h]

/-- Dyadic interval `[lower * 2^exponent, upper * 2^exponent]` enclosing an exact product. -/
structure ProductBox where
  lower : ℕ
  upper : ℕ
  exponent : ℕ

def ProductBox.contains (b : ProductBox) (p : ℕ) : Prop :=
  0 < b.lower ∧ b.lower * 2 ^ b.exponent ≤ p ∧ p ≤ b.upper * 2 ^ b.exponent

def ProductBox.one : ProductBox := ⟨1, 1, 0⟩

theorem ProductBox.one_contains : ProductBox.one.contains 1 := by
  norm_num [ProductBox.contains, ProductBox.one]

/-- Outward-rounded multiplication, shifting right by 48 bits when the lower mantissa reaches `2^112`. -/
def ProductBox.mul (b : ProductBox) (f : ℕ) : ProductBox :=
  let l := b.lower * f
  let u := b.upper * f
  if 2 ^ 112 ≤ l then ⟨l / 2 ^ 48, u / 2 ^ 48 + 1, b.exponent + 48⟩
  else ⟨l, u, b.exponent⟩

theorem ProductBox.contains_mul {b : ProductBox} {p f : ℕ}
    (h : b.contains p) (hf : 0 < f) : (b.mul f).contains (p * f) := by
  obtain ⟨hl, hlo, hhi⟩ := h
  have h₁ : b.lower * f * 2 ^ b.exponent ≤ p * f := by
    simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right f hlo
  have h₂ : p * f ≤ b.upper * f * 2 ^ b.exponent := by
    simpa only [Nat.mul_right_comm] using Nat.mul_le_mul_right f hhi
  dsimp only [ProductBox.mul]
  split
  · rename_i hsize
    refine ⟨Nat.div_pos ((by norm_num : 2 ^ 48 ≤ 2 ^ 112).trans hsize) (by decide), ?_, ?_⟩
    · dsimp only
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans h₁
    · dsimp only
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      apply h₂.trans
      apply Nat.mul_le_mul_right
      simpa only [Nat.add_mul, Nat.one_mul] using
        (Nat.lt_div_mul_add (a := b.upper * f) (by decide : 0 < 2 ^ 48)).le
  · exact ⟨Nat.mul_pos hl hf, h₁, h₂⟩

/-- Fast update skipping multiplication when `f = 1`. -/
def ProductBox.update (b : ProductBox) (f : ℕ) : ProductBox :=
  if f = 1 then b else b.mul f

theorem ProductBox.contains_update {b : ProductBox} {p f : ℕ}
    (h : b.contains p) (hf : 0 < f) : (b.update f).contains (p * f) := by
  by_cases he : f = 1
  · simpa [update, he] using h
  · simpa [update, he] using ProductBox.contains_mul h hf

/-- Exact product of prime-power bases in residue class `a mod q` up to `n`. -/
def classProduct (q a n : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (n + 1) with k % q = a % q, factor k

theorem log_classProduct (q a n : ℕ) :
    Real.log (classProduct q a n : ℝ) =
      ∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k := by
  rw [classProduct, Nat.cast_prod, Real.log_prod]
  · simp_rw [log_factor]
  · intro k _
    exact_mod_cast (factor_pos k).ne'

theorem classProduct_succ (q a n : ℕ) :
    classProduct q a (n + 1) =
      classProduct q a n * (if (n + 1) % q = a % q then factor (n + 1) else 1) := by
  simp only [classProduct, Finset.prod_filter, Finset.prod_range_succ]

theorem classProduct_mono (q a : ℕ) : Monotone (classProduct q a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [classProduct_succ]
  split
  · exact Nat.le_mul_of_pos_right _ (factor_pos _)
  · simp

theorem classProduct_before {q a n : ℕ} (ha : a < q) (hn : n < a) :
    classProduct q a n = 1 := by
  apply Finset.prod_eq_one
  intro k hk
  obtain ⟨hk, hm⟩ := Finset.mem_filter.mp hk
  have hkn := Finset.mem_range.mp hk
  have hka : k < a := by omega
  rw [Nat.mod_eq_of_lt (hka.trans ha), Nat.mod_eq_of_lt ha] at hm
  omega

/-- Between two consecutive candidates in the same residue class, `classProduct` is constant. -/
theorem classProduct_between {q a u n : ℕ} (hu : u % q = a % q) (hun : u ≤ n)
    (hn : n < u + q) : classProduct q a n = classProduct q a u := by
  induction n, hun using Nat.le_induction with
  | base => rfl
  | succ k huk ih =>
    rw [classProduct_succ, ite_eq_right, Nat.mul_one]
    · exact ih (by omega)
    · intro hk
      have hd : q ∣ k + 1 - u := Nat.ModEq.dvd' (show Nat.ModEq q u (k + 1) from hu.trans hk.symm)
      have := Nat.le_of_dvd (by omega : 0 < k + 1 - u) hd
      omega

private theorem classProduct_next {q a u : ℕ} (hq : 0 < q) (hm : u % q = a % q) :
    classProduct q a (u + q) = classProduct q a u * factor (u + q) := by
  have h := classProduct_succ q a (u + q - 1)
  rw [Nat.sub_add_cancel (by omega), ite_eq_left (by simpa using hm),
    classProduct_between (n := u + q - 1) hm (by omega) (by omega)] at h
  exact h

private theorem classProduct_first {q a : ℕ} (ha : a < q) (hap : 0 < a) :
    classProduct q a a = factor a := by
  have h := classProduct_succ q a (a - 1)
  rw [Nat.sub_add_cancel hap, ite_eq_left rfl, classProduct_before (n := a - 1) ha (by omega),
    one_mul] at h
  exact h

/-- Fixed decimal scale `10^10` for integer-arithmetic log and radius certificates. -/
abbrev scale : ℕ := 10000000000

def ProductBox.logLower (b : ProductBox) : ℕ := (b.lower.log2 + b.exponent) * 6931471803
def ProductBox.logUpper (b : ProductBox) : ℕ := (b.upper.log2 + b.exponent + 1) * 6931471808

theorem ProductBox.log_bounds {b : ProductBox} {p : ℕ} (h : b.contains p) :
    (b.logLower : ℝ) ≤ (scale : ℝ) * Real.log (p : ℝ) ∧
    (scale : ℝ) * Real.log (p : ℝ) ≤ (b.logUpper : ℝ) := by
  obtain ⟨hl, hlo, hhi⟩ := h
  have hp : 0 < p := lt_of_lt_of_le (Nat.mul_pos hl (by positivity)) hlo
  have hpowLo : 2 ^ (b.lower.log2 + b.exponent) ≤ p := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ ((Nat.le_log2 hl.ne').mp le_rfl)).trans hlo
  have hpowHi : p ≤ 2 ^ (b.upper.log2 + b.exponent + 1) := by
    rw [show b.upper.log2 + b.exponent + 1 = (b.upper.log2 + 1) + b.exponent by omega, pow_add]
    apply hhi.trans
    apply Nat.mul_le_mul_right
    have hu : 0 < b.upper := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hhi
      omega
    exact (lt_of_not_ge (fun hle => (Nat.not_succ_le_self _)
      ((Nat.le_log2 hu.ne').mpr hle))).le
  have h₁ := Real.log_le_log (x := (2 : ℝ) ^ (b.lower.log2 + b.exponent)) (by positivity)
    (show (2 : ℝ) ^ (b.lower.log2 + b.exponent) ≤ (p : ℝ) by exact_mod_cast hpowLo)
  have h₂ := Real.log_le_log (by exact_mod_cast hp : 0 < (p : ℝ))
    (show (p : ℝ) ≤ (2 : ℝ) ^ (b.upper.log2 + b.exponent + 1) by exact_mod_cast hpowHi)
  rw [Real.log_pow] at h₁ h₂
  have hlo₂ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (b.lower.log2 + b.exponent))
  have hhi₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (b.upper.log2 + b.exponent + 1))
  constructor
  · unfold ProductBox.logLower
    push_cast
    push_cast at hlo₂ h₁
    norm_num [scale] at *
    linarith
  · unfold ProductBox.logUpper
    push_cast
    push_cast at hhi₂ h₂
    norm_num [scale] at *
    linarith

/--
Boolean endpoint check for a closed window `[l, r]` with target radius `scaledRadius / 10^10`:
checks upper deviation at `l` using `right.logUpper` and lower deviation at `r` using `left.logLower`.
-/
def ProductBox.windowOK (scaledRadius : ℕ) (left right : ProductBox) (d l r : ℕ) : Bool :=
  let radius := (scaledRadius * d) ^ 2
  decide ((right.logUpper * d - l * scale) ^ 2 ≤ radius * l ∧
    (r * scale - left.logLower * d) ^ 2 ≤ radius * r)

def ProductBox.segmentOK (scaledRadius : ℕ) (b : ProductBox) (d l r : ℕ) : Bool :=
  b.windowOK scaledRadius b d l r

private theorem le_of_diff_sq {a b c n : ℕ} (h : (a - b) ^ 2 ≤ c ^ 2 * n) :
    (a : ℝ) ≤ b + c * Real.sqrt n := by
  by_cases hle : a ≤ b
  · exact (Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right (by positivity))
  have hs : ((a - b : ℕ) : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * n := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : b ≤ a), ← Real.sq_sqrt (n.cast_nonneg (α := ℝ)), ← mul_pow] at hs
  have hd : (0 : ℝ) ≤ a - (b : ℝ) := sub_nonneg.mpr (by exact_mod_cast (by omega : b ≤ a))
  linarith only [(sq_le_sq₀ hd (by positivity : (0 : ℝ) ≤ c * Real.sqrt n)).mp hs]

/-- Soundness of the parameterized two-endpoint window check over any closed interval `[l, r]`. -/
theorem ProductBox.bound_between {scaledRadius : ℕ} {left right : ProductBox} {lo p hi d l n r : ℕ}
    (hleft : left.contains lo) (hright : right.contains hi) (hlp : lo ≤ p) (hpr : p ≤ hi)
    (hd : 0 < d) (hl : l ≤ n) (hr : n ≤ r)
    (hc : left.windowOK scaledRadius right d l r = true) :
    |Real.log (p : ℝ) - (n : ℝ) / d| ≤ ((scaledRadius : ℝ) / (scale : ℝ)) * Real.sqrt (n : ℝ) := by
  obtain ⟨hu, hv⟩ := of_decide_eq_true hc
  have hposLo : 0 < lo := (Nat.mul_pos hleft.1 (by positivity)).trans_le hleft.2.1
  have hpos : 0 < p := hposLo.trans_le hlp
  have hlo := (log_bounds hleft).1.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (x := (lo : ℝ)) (y := (p : ℝ)) (by exact_mod_cast hposLo)
      (by exact_mod_cast hlp)) (by positivity))
  have hhi := (mul_le_mul_of_nonneg_left
    (Real.log_le_log (x := (p : ℝ)) (y := (hi : ℝ)) (by exact_mod_cast hpos)
      (by exact_mod_cast hpr)) (by positivity)).trans
      (log_bounds hright).2
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsc : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hlog := Real.log_nonneg (by exact_mod_cast hpos : (1 : ℝ) ≤ p)
  have huR : (right.logUpper : ℝ) * (d : ℝ) ≤
      (l : ℝ) * (scale : ℝ) + (scaledRadius : ℝ) * (d : ℝ) * Real.sqrt (l : ℝ) := by
    simpa [Nat.cast_mul] using le_of_diff_sq hu
  have hvR : (r : ℝ) * (scale : ℝ) ≤
      (left.logLower : ℝ) * (d : ℝ) + (scaledRadius : ℝ) * (d : ℝ) * Real.sqrt (r : ℝ) := by
    simpa [Nat.cast_mul] using le_of_diff_sq hv
  set R : ℝ := (scaledRadius : ℝ) / (scale : ℝ)
  have hR_mul : R * (scale : ℝ) = (scaledRadius : ℝ) := div_mul_cancel₀ _ hsc.ne'
  have hupper : Real.log (p : ℝ) - R * Real.sqrt l ≤ (l : ℝ) / d := by
    apply (le_div_iff₀ hdR).2
    have h1 : (scale : ℝ) * (Real.log (p : ℝ) * (d : ℝ)) ≤ (right.logUpper : ℝ) * (d : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_right hhi hdR.le]
    have h2 : (scale : ℝ) * ((Real.log (p : ℝ) - R * Real.sqrt l) * (d : ℝ)) ≤
        (scale : ℝ) * (l : ℝ) := by
      have hsub : (scale : ℝ) * (R * Real.sqrt l * (d : ℝ)) =
          (scaledRadius : ℝ) * (d : ℝ) * Real.sqrt l := by
        calc
          (scale : ℝ) * (R * Real.sqrt l * (d : ℝ))
              = (R * (scale : ℝ)) * (d : ℝ) * Real.sqrt l := by ring
          _ = (scaledRadius : ℝ) * (d : ℝ) * Real.sqrt l := by rw [hR_mul]
      linarith only [h1, huR, hsub]
    exact le_of_mul_le_mul_left h2 hsc
  have hlower : (r : ℝ) / d ≤ Real.log (p : ℝ) + R * Real.sqrt r := by
    apply (div_le_iff₀ hdR).2
    have h1 : (left.logLower : ℝ) * (d : ℝ) ≤ (scale : ℝ) * (Real.log (p : ℝ) * (d : ℝ)) := by
      nlinarith only [mul_le_mul_of_nonneg_right hlo hdR.le]
    have h2 : (scale : ℝ) * (r : ℝ) ≤
        (scale : ℝ) * ((Real.log (p : ℝ) + R * Real.sqrt r) * (d : ℝ)) := by
      have hsub : (scale : ℝ) * (R * Real.sqrt r * (d : ℝ)) =
          (scaledRadius : ℝ) * (d : ℝ) * Real.sqrt r := by
        calc
          (scale : ℝ) * (R * Real.sqrt r * (d : ℝ))
              = (R * (scale : ℝ)) * (d : ℝ) * Real.sqrt r := by ring
          _ = (scaledRadius : ℝ) * (d : ℝ) * Real.sqrt r := by rw [hR_mul]
      linarith only [h1, hvR, hsub]
    exact le_of_mul_le_mul_left h2 hsc
  have hln : (l : ℝ) ≤ n := by exact_mod_cast hl
  have hnr : (n : ℝ) ≤ r := by exact_mod_cast hr
  have hR_nonneg : 0 ≤ R := by positivity
  apply abs_le.mpr
  constructor
  · suffices hn : (n : ℝ) ≤ (Real.log (p : ℝ) + R * Real.sqrt n) * d by
      linarith only [(div_le_iff₀ hdR).mpr hn]
    have hnsq := Real.sq_sqrt (n.cast_nonneg (α := ℝ))
    by_cases hsmall : Real.sqrt n ≤ R * d
    · nlinarith only [hnsq, mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg (n : ℝ)),
        mul_nonneg hlog hdR.le]
    · have hdiff : 0 ≤ Real.sqrt r + Real.sqrt n - R * d := by
        linarith only [hsmall, Real.sqrt_nonneg (r : ℝ)]
      nlinarith only [hnsq, Real.sq_sqrt (r.cast_nonneg (α := ℝ)), (div_le_iff₀ hdR).mp hlower,
        mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hnr)) hdiff]
  · have hsqrt_le : R * Real.sqrt l ≤ R * Real.sqrt n :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hln) hR_nonneg
    linarith only [hupper, div_le_div_of_nonneg_right hln hdR.le, hsqrt_le]

theorem ProductBox.bound_inside {scaledRadius : ℕ} {b : ProductBox} {p d l n r : ℕ}
    (hp : b.contains p) (hd : 0 < d) (hl : l ≤ n) (hr : n ≤ r)
    (hc : b.segmentOK scaledRadius d l r = true) :
    |Real.log (p : ℝ) - (n : ℝ) / d| ≤ ((scaledRadius : ℝ) / (scale : ℝ)) * Real.sqrt (n : ℝ) :=
  ProductBox.bound_between hp hp le_rfl le_rfl hd hl hr hc

/-- Target square-root Chebyshev AP error bound at integer `n` with radius `scaledRadius / 10^10`. -/
def sqrtBoundAt (scaledRadius q a n : ℕ) : Prop :=
  |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
    (n : ℝ) / (q.totient : ℝ)| ≤ ((scaledRadius : ℝ) / (scale : ℝ)) * Real.sqrt (n : ℝ)

theorem sqrtBoundAt_mono {r₁ r₂ q a n : ℕ} (h : r₁ ≤ r₂)
    (hb : sqrtBoundAt r₁ q a n) : sqrtBoundAt r₂ q a n := by
  unfold sqrtBoundAt at *
  have hsc : (0 : ℝ) ≤ (scale : ℝ) := by positivity
  have hdiv : (r₁ : ℝ) / (scale : ℝ) ≤ (r₂ : ℝ) / (scale : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hsc
  exact hb.trans (mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg _))

theorem sqrtBoundAt_le_const {scaledRadius q a n : ℕ} {C : ℝ}
    (hC : (scaledRadius : ℝ) / (scale : ℝ) ≤ C) (hb : sqrtBoundAt scaledRadius q a n) :
    |(∑ k ∈ Finset.range (n + 1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / (q.totient : ℝ)| ≤ C * Real.sqrt (n : ℝ) :=
  hb.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

/-- Step-by-step block checker across one residue class. -/
def checkBlocks (scaledRadius q d limit : ℕ) : ℕ → ℕ → ProductBox → Bool
  | 0, _, _ => true
  | fuel + 1, u, b =>
    if limit < u then true else
    let next := u + q
    let r := min limit (next - 1)
    let after := b.mul (factor u)
    after.segmentOK scaledRadius d u r && checkBlocks scaledRadius q d limit fuel next after

theorem checkBlocks_sound {scaledRadius q a limit : ℕ} (hq : 0 < q) (fuel u : ℕ) (b : ProductBox)
    (hu : 0 < u) (hm : u % q = a % q) (hp : b.contains (classProduct q a (u - 1)))
    (hc : checkBlocks scaledRadius q q.totient limit fuel u b = true) {n : ℕ}
    (hstart : u ≤ n) (hlimit : n ≤ limit) (hfuel : n < u + fuel * q) :
    sqrtBoundAt scaledRadius q a n := by
  induction fuel generalizing u b with
  | zero => simp at hfuel; omega
  | succ fuel ih =>
    rw [checkBlocks, ite_eq_right (by omega)] at hc
    obtain ⟨hseg, hnext⟩ := Bool.and_eq_true_iff.mp hc
    have hprod : (b.mul (factor u)).contains (classProduct q a u) := by
      have h := ProductBox.contains_mul hp (factor_pos u)
      have heq : classProduct q a u = classProduct q a (u - 1) * factor u := by
        calc
          classProduct q a u = classProduct q a (u - 1 + 1) := by congr 1; omega
          _ = _ := by rw [classProduct_succ, Nat.sub_add_cancel hu, ite_eq_left hm]
      rwa [heq]
    by_cases hn : n < u + q
    · have hle : n ≤ min limit (u + q - 1) := le_min hlimit (by omega)
      unfold sqrtBoundAt
      rw [← log_classProduct, classProduct_between hm hstart hn]
      exact ProductBox.bound_inside hprod (Nat.totient_pos.mpr hq) hstart hle hseg
    · have hprior : classProduct q a (u + q - 1) = classProduct q a u :=
        classProduct_between hm (by omega) (by omega)
      apply ih (u + q) (b.mul (factor u)) (by omega) (by simpa using hm) (hprior ▸ hprod)
        hnext (by omega)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfuel

def checkClass (scaledRadius q a limit : ℕ) : Bool :=
  let d := q.totient
  ProductBox.one.segmentOK scaledRadius d 1 (min limit (a - 1)) &&
    checkBlocks scaledRadius q d limit (limit / q + 1) a ProductBox.one

theorem checkClass_sound {scaledRadius q a limit n : ℕ} (ha : a < q) (hap : 0 < a)
    (hn : 1 ≤ n) (hlimit : n ≤ limit) (hc : checkClass scaledRadius q a limit = true) :
    sqrtBoundAt scaledRadius q a n := by
  have hq : 0 < q := by omega
  simp only [checkClass, Bool.and_eq_true] at hc
  obtain ⟨hfirst, hrest⟩ := hc
  by_cases he : n < a
  · unfold sqrtBoundAt
    rw [← log_classProduct, classProduct_before ha he]
    exact ProductBox.bound_inside ProductBox.one_contains (Nat.totient_pos.mpr hq)
      hn (le_min hlimit (by omega)) hfirst
  · have hinit : ProductBox.one.contains (classProduct q a (a - 1)) := by
      rw [classProduct_before ha (by omega)]
      exact ProductBox.one_contains
    apply checkBlocks_sound hq (limit / q + 1) a ProductBox.one hap rfl hinit hrest
      (by omega) hlimit
    have hlast := Nat.lt_div_mul_add (a := limit) hq
    rw [Nat.add_mul, Nat.one_mul]
    omega

def checkModulus (scaledRadius limit q : ℕ) : Bool :=
  (List.range q).all fun a => if a.Coprime q then checkClass scaledRadius q a limit else true

theorem checkModulus_sound {scaledRadius limit q a n : ℕ} (hq : 1 < q)
    (hc : checkModulus scaledRadius limit q = true)
    (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hlimit : n ≤ limit) :
    sqrtBoundAt scaledRadius q a n := by
  have hclass := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  rw [ite_eq_left hcop] at hclass
  have hap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcop
    omega
  exact checkClass_sound ha hap hn hlimit hclass

/-- Advance a `ProductBox` by `k` consecutive candidates in the same residue class. -/
def advanceBox (weight : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → ProductBox → ProductBox
  | 0, _, b => b
  | k + 1, u, b => advanceBox weight q k (u + q) (b.update (weight (u + q)))

theorem advanceBox_contains {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {q a : ℕ} (hq : 0 < q) (k u : ℕ) (b : ProductBox)
    (hm : u % q = a % q) (hp : b.contains (classProduct q a u)) :
    (advanceBox weight q k u b).contains (classProduct q a (u + k * q)) := by
  induction k generalizing u b with
  | zero => simpa [advanceBox] using hp
  | succ k ih =>
    have hb : (b.update (weight (u + q))).contains (classProduct q a (u + q)) := by
      rw [hw, classProduct_next hq hm]
      exact ProductBox.contains_update hp (factor_pos _)
    simpa only [advanceBox, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using ih (u + q) _ (by simpa using hm) hb

/-- Adaptive window stride targeting `min(u/8, φ(q)√u/2) / q`, at least 1 step. -/
def gridStride (q d u : ℕ) : ℕ := max 1 (min (u / 8) (d * u.sqrt / 2) / q)

/-- Adaptive-grid window checker evaluating `windowOK` once per multi-step window. -/
def checkGrid (scaledRadius : ℕ) (weight : ℕ → ℕ) (q d limit : ℕ) :
    ℕ → ℕ → ProductBox → Bool
  | 0, _, _ => true
  | fuel + 1, u, left =>
    if limit < u then true else
    let extra := min (gridStride q d u - 1) ((limit - u) / q)
    let last := u + extra * q
    let right := advanceBox weight q extra u left
    let next := last + q
    left.windowOK scaledRadius right d u (min limit (next - 1)) &&
      (if limit < next then true else
        checkGrid scaledRadius weight q d limit fuel next (right.update (weight next)))

theorem checkGrid_sound {scaledRadius : ℕ} {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {q a limit : ℕ} (hq : 0 < q) (fuel u : ℕ) (left : ProductBox)
    (hm : u % q = a % q) (hp : left.contains (classProduct q a u))
    (hc : checkGrid scaledRadius weight q q.totient limit fuel u left = true) {n : ℕ}
    (hstart : u ≤ n) (hlimit : n ≤ limit) (hfuel : n < u + fuel * q) :
    sqrtBoundAt scaledRadius q a n := by
  induction fuel generalizing u left with
  | zero => simp at hfuel; omega
  | succ fuel ih =>
    let extra := min (gridStride q q.totient u - 1) ((limit - u) / q)
    let last := u + extra * q
    let right := advanceBox weight q extra u left
    have hlast : u ≤ last := Nat.le_add_right _ _
    have hmLast : last % q = a % q := by simpa [last] using hm
    have hpLast : right.contains (classProduct q a last) := advanceBox_contains hw hq _ _ _ hm hp
    rw [checkGrid, ite_eq_right (show ¬ limit < u by omega)] at hc
    obtain ⟨hseg, hrest⟩ := Bool.and_eq_true_iff.mp hc
    change left.windowOK scaledRadius right q.totient u (min limit (last + q - 1)) = true at hseg
    change (if limit < last + q then true else checkGrid scaledRadius weight q q.totient limit fuel
      (last + q) (right.update (weight (last + q)))) = true at hrest
    by_cases hn : n < last + q
    · have hupper : classProduct q a n ≤ classProduct q a last := by
        by_cases hl : n ≤ last
        · exact classProduct_mono q a hl
        · exact (classProduct_between hmLast (by omega) hn).le
      unfold sqrtBoundAt
      rw [← log_classProduct]
      exact ProductBox.bound_between hp hpLast (classProduct_mono q a hstart) hupper
        (Nat.totient_pos.mpr hq) hstart (le_min hlimit (by omega)) hseg
    · rw [ite_eq_right (by omega)] at hrest
      have hpNext : (right.update (weight (last + q))).contains (classProduct q a (last + q)) := by
        rw [hw, classProduct_next hq hmLast]
        exact ProductBox.contains_update hpLast (factor_pos _)
      rw [Nat.succ_mul] at hfuel
      exact ih (last + q) _ (by simpa using hmLast) hpNext hrest (by omega) (by omega)

def checkGridClass (scaledRadius : ℕ) (weight : ℕ → ℕ) (q a limit : ℕ) : Bool :=
  let d := q.totient
  ProductBox.one.segmentOK scaledRadius d 1 (min limit (a - 1)) &&
    checkGrid scaledRadius weight q d limit (limit / q + 1) a (ProductBox.one.update (weight a))

theorem checkGridClass_sound {scaledRadius : ℕ} {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {q a limit n : ℕ} (ha : a < q) (hap : 0 < a) (hn : 1 ≤ n) (hlimit : n ≤ limit)
    (hc : checkGridClass scaledRadius weight q a limit = true) :
    sqrtBoundAt scaledRadius q a n := by
  have hq : 0 < q := by omega
  simp only [checkGridClass, Bool.and_eq_true] at hc
  obtain ⟨hfirst, hrest⟩ := hc
  by_cases he : n < a
  · unfold sqrtBoundAt
    rw [← log_classProduct, classProduct_before ha he]
    exact ProductBox.bound_inside ProductBox.one_contains (Nat.totient_pos.mpr hq)
      hn (le_min hlimit (by omega)) hfirst
  · have hinit : (ProductBox.one.update (weight a)).contains (classProduct q a a) := by
      rw [hw, classProduct_first ha hap]
      simpa using ProductBox.contains_update ProductBox.one_contains (factor_pos a)
    apply checkGrid_sound hw hq (limit / q + 1) a _ rfl hinit hrest (by omega) hlimit
    have hlast := Nat.lt_div_mul_add (a := limit) hq
    rw [Nat.add_mul, Nat.one_mul]
    omega

def checkGridModulus (scaledRadius : ℕ) (weight : ℕ → ℕ) (limit q : ℕ) : Bool :=
  (List.range q).all fun a =>
    if a.Coprime q then checkGridClass scaledRadius weight q a limit else true

theorem checkGridModulus_sound {scaledRadius : ℕ} {weight : ℕ → ℕ} (hw : ∀ n, weight n = factor n)
    {limit q a n : ℕ} (hq : 1 < q) (hc : checkGridModulus scaledRadius weight limit q = true)
    (ha : a < q) (hcop : a.Coprime q) (hn : 1 ≤ n) (hlimit : n ≤ limit) :
    sqrtBoundAt scaledRadius q a n := by
  have hclass := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  rw [ite_eq_left hcop] at hclass
  have hap : 0 < a := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hcop
    omega
  exact checkGridClass_sound hw ha hap hn hlimit hclass

/-! ### Verified Segmented Prime-Power Sieve -/

private def markMultiples (base p : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, _, arr => arr
  | count + 1, t, arr =>
    let marked := if base ≤ p * t then arr.setIfInBounds (p * t - base) p else arr
    markMultiples base p count (t + 1) marked

private theorem size_markMultiples (base p count t : ℕ) (arr : Array ℕ) :
    (markMultiples base p count t arr).size = arr.size := by
  induction count generalizing t arr with
  | zero => rfl
  | succ k ih => rw [markMultiples, ih]; split <;> simp

private theorem lookup_markMultiples {base p n : ℕ} (hp : 0 < p) (hn : base ≤ n)
    (count t : ℕ) (arr : Array ℕ) (hsize : n - base < arr.size) :
    (markMultiples base p count t arr)[n - base]? =
      if p ∣ n ∧ t ≤ n / p ∧ n / p < t + count then some p else arr[n - base]? := by
  induction count generalizing t arr with
  | zero => simp [markMultiples]
  | succ k ih =>
    let marked := if base ≤ p * t then arr.setIfInBounds (p * t - base) p else arr
    have hs : n - base < marked.size := by dsimp [marked]; split <;> simpa using hsize
    change (markMultiples base p k (t + 1) marked)[n - base]? = _
    rw [ih _ _ hs]
    by_cases he : p * t = n
    · have hd : p ∣ n := ⟨t, he.symm⟩
      have ht : n / p = t := he ▸ Nat.mul_div_cancel_left t hp
      simp [marked, he, hn, hsize, hd, ht]
    · have hm : marked[n - base]? = arr[n - base]? := by
        dsimp [marked]
        split
        · exact Array.getElem?_setIfInBounds_ne (by omega)
        · rfl
      rw [hm]
      by_cases hd : p ∣ n
      · have ht : n / p ≠ t := fun h => he (h ▸ Nat.mul_div_cancel_left' hd)
        simp only [hd, true_and]
        congr 1
        apply propext
        omega
      · simp [hd]

private def markPrime (base size p : ℕ) (arr : Array ℕ) : Array ℕ :=
  let first := max p (base / p)
  let stop := (base + size - 1) / p + 1
  markMultiples base p (stop - first) first arr

private theorem lookup_markPrime {base size p n : ℕ} (hp : 0 < p)
    (hn : base ≤ n) (hend : n < base + size) (arr : Array ℕ) (hs : arr.size = size) :
    (markPrime base size p arr)[n - base]? =
      if p ∣ n ∧ p * p ≤ n then some p else arr[n - base]? := by
  unfold markPrime
  rw [lookup_markMultiples hp hn _ _ _ (by omega)]
  have hlow : base / p ≤ n / p := Nat.div_le_div_right hn
  have hhigh : n / p ≤ (base + size - 1) / p := Nat.div_le_div_right (by omega)
  have hmul : p ≤ n / p ↔ p * p ≤ n := Nat.le_div_iff_mul_le hp
  split <;> split <;> simp_all
  omega

private def sieveDivisors (base size : ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate size 0
  | k + 1 =>
    let prev := sieveDivisors base size k
    if (k + 1).Prime then markPrime base size (k + 1) prev else prev

private theorem size_sieveDivisors (base size k : ℕ) :
    (sieveDivisors base size k).size = size := by
  induction k with
  | zero => simp [sieveDivisors]
  | succ k ih => simp only [sieveDivisors]; split <;> simp [markPrime, size_markMultiples, ih]

private theorem sieveDivisors_spec {base size n : ℕ} (hn : base ≤ n) (hend : n < base + size)
    (k : ℕ) :
    let p := ((sieveDivisors base size k)[n - base]?).getD 0
    (p = 0 ∨ p.Prime ∧ p ∣ n) ∧
    (p = 0 → ∀ r, r.Prime → r ≤ k → r * r ≤ n → ¬ r ∣ n) := by
  induction k with
  | zero =>
    have hj : n - base < size := by omega
    simp [sieveDivisors, hj]
    intro r hr he
    exact (hr.ne_zero he).elim
  | succ k ih =>
    simp only [sieveDivisors]
    split
    · rename_i hp
      rw [lookup_markPrime (by omega) hn hend _ (size_sieveDivisors _ _ _)]
      split
      · rename_i hd
        simp [hp, hd.1]
      · rename_i hmiss
        refine ⟨ih.1, fun hz r hr hle hsq hd => ?_⟩
        by_cases he : r = k + 1
        · exact hmiss ⟨he ▸ hd, he ▸ hsq⟩
        · exact ih.2 hz r hr (by omega) hsq hd
    · rename_i hnp
      refine ⟨ih.1, fun hz r hr hle hsq hd => ?_⟩
      have hne : r ≠ k + 1 := fun he => hnp (he ▸ hr)
      exact ih.2 hz r hr (by omega) hsq hd

private def decodeFactor (p n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else if p = 0 then n else if p ^ Nat.log p n = n then p else 1

private theorem decode_prime_dvd {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : 1 < n) :
    decodeFactor p n = factor n := by
  rw [factor_eq, decodeFactor, ite_eq_right (by omega), ite_eq_right hp.ne_zero]
  by_cases hpow : IsPrimePow n
  · obtain ⟨r, k, hr, hk, he⟩ := (isPrimePow_nat_iff n).mp hpow
    have hpr := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow (he ▸ hd))
    subst r
    rw [ite_eq_left hpow, ← he, Nat.log_pow hp.one_lt, ite_eq_left rfl, hp.pow_minFac hk.ne']
  · have he : p ^ Nat.log p n ≠ n := by
      intro he
      apply hpow
      refine (isPrimePow_nat_iff n).mpr ⟨p, Nat.log p n, hp, ?_, he⟩
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at he
      omega
    simp [hpow, he]

private theorem decode_sieve {base size n : ℕ} (hn : base ≤ n) (hend : n < base + size) :
    decodeFactor (((sieveDivisors base size (base + size - 1).sqrt)[n - base]?).getD 0) n =
      factor n := by
  have hs := sieveDivisors_spec hn hend (base + size - 1).sqrt
  by_cases hsmall : n ≤ 1
  · simp [decodeFactor, factor, hsmall]
  rcases hs.1 with hz | ⟨hp, hd⟩
  · have hprime : n.Prime := by
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hle : n.minFac ≤ (base + size - 1).sqrt := Nat.le_sqrt'.mpr (hsq.trans (by omega))
      exact hs.2 hz n.minFac (Nat.minFac_prime (by omega)) hle
        (by simpa [sq] using hsq) (Nat.minFac_dvd n)
    simp [decodeFactor, hz, hsmall, factor, hprime.minFac_eq]
  · exact decode_prime_dvd hp hd (by omega)

/-- Build a shared prime-power factor table for `[base, base + size)` once for all moduli. -/
def sieveWeights (base size : ℕ) : Array ℕ :=
  let divs := sieveDivisors base size (base + size - 1).sqrt
  Array.ofFn fun i : Fin size => decodeFactor ((divs[i.val]?).getD 0) (base + i.val)

/-- Total weight function reading from the sieved block inside `[base, base + size)` and falling back outside. -/
def weightFromBlock (base : ℕ) (arr : Array ℕ) (n : ℕ) : ℕ :=
  if n < base then factor n else
    match arr[n - base]? with
    | some f => f
    | none => factor n

theorem weightFromBlock_eq (base size n : ℕ) :
    weightFromBlock base (sieveWeights base size) n = factor n := by
  by_cases hn : n < base
  · simp [weightFromBlock, hn]
  rw [weightFromBlock, ite_eq_right hn]
  by_cases he : n < base + size
  · have hj : n - base < size := by omega
    simpa [sieveWeights, Array.getElem?_ofFn, hj, Nat.add_sub_of_le (by omega : base ≤ n)] using
      decode_sieve (base := base) (size := size) (n := n) (by omega) he
  · have hj : ¬ n - base < size := by omega
    simp [sieveWeights, hj]

end GoldbachCircleToolkit.ApPsiProductBoxCert
