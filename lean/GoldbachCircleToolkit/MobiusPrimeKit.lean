import Mathlib

/-
Copyright (c) 2026 Moskaunia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moskaunia

Mobius inversion over a prime modulus (pure Mathlib).

`GoldbachCircleToolkit.MobiusPrime` moves the divisor-sum step of an upstream
`goldbach-proofs` identity onto a prime modulus `q`: because `q.divisors = {1, q}`, a
Mobius sum over `q.divisors` collapses to two terms with weights `+1` and `-1`, and it
evaluates to the indicator of `q` not dividing `k`. On `ZMod q` the polynomial
`x ^ 2 + 1` has exactly the two roots `plus or minus r` whenever `q` divides `r ^ 2 + 1`
and `q` is not `2`.

Main results (namespace `GoldbachCircleToolkit.MobiusPrime`):

* `prime_divisors_two` : `q.divisors = {1, q}` for a prime `q`;
* `sum_divisors_prime` : the two-term form `f 1 - f q` of the divisor sum;
* `prime_moebius_indicator` : the same sum equals `if q divides k then 0 else 1`;
* `prime_moebius_two_term_mass` : the filtered two-term mass identity;
* `roots_card_two` : exactly two roots of `x ^ 2 + 1` when `q` is not `2`;
* `roots_card_one_at_two` : exactly one root at `q = 2`, so that hypothesis is needed.

Dependencies: `Mathlib` only. Expected kernel footprint
`[propext, Classical.choice, Quot.sound]`; no printing command is kept in the module body.
-/

/-!
# 素数模下的 Möbius 反演（自足文件，不 导入 仓库模块）

原版恒等式：`Conjectures/QuadraticPrimes/RedAForcedCompositeLargeFactor.lean` 第 8234 行
`class_typeI_moebius_coprime_identity`，锁在 `q₀ = 2 * d₀ ^ 2` 上，外层跑 `d₀.divisors`。

本文件把它的组合核心搬到素数模 `q` 上：
`q` 素数 ⇒ `q.divisors = {1, q}` ⇒ 原来跑 `d₀.divisors` 的 Möbius 和塌成两项，
而 `q ∣ r₀ ^ 2 + 1` 时 `ZMod q` 上二次多项式 `x ^ 2 + 1` 恰有两个根 `±r₀`，
替代原来 `q = 2 * d₀ ^ 2` 提供的显式根结构。
-/

namespace GoldbachCircleToolkit.MobiusPrime

/-- 素数模的除数表只有两项。Mathlib 现有名：`Nat.Prime.divisors`。 -/
theorem prime_divisors_two {q : ℕ} (hq : q.Prime) : q.divisors = {1, q} :=
  Nat.Prime.divisors hq

/-- 素数模上跑除数的 Möbius 和塌成两项：`moebius 1 = 1`，`moebius q = -1`。
Mathlib 名：`ArithmeticFunction.moebius_apply_one`、`ArithmeticFunction.moebius_apply_prime`。 -/
theorem sum_divisors_prime {q : ℕ} (hq : q.Prime) (f : ℕ → ℤ) :
    ∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℤ) * f g = f 1 - f q := by
  have h1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]
  have hq1 : (ArithmeticFunction.moebius q : ℤ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hq]
  have hins : (1 : ℕ) ∉ ({q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact fun h => hq.ne_one h.symm
  rw [prime_divisors_two hq, Finset.sum_insert hins, Finset.sum_singleton, h1, hq1]
  ring

/-- 原恒等式换序那一层的组合核心：按 `q` 的除数跑 Möbius，
得到的正是「与 `q` 互素」的指示函数 `1 - [q ∣ k]`。
对应原证明里 `∑ g ∈ (Nat.gcd d₀ k).divisors, moebius g` 那一步。 -/
theorem prime_moebius_indicator {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℤ) * (if g ∣ k then (1 : ℤ) else 0)
      = if q ∣ k then 0 else 1 := by
  have h1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]
  have hq1 : (ArithmeticFunction.moebius q : ℤ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hq]
  have hins : (1 : ℕ) ∉ ({q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact fun h => hq.ne_one h.symm
  rw [prime_divisors_two hq, Finset.sum_insert hins, Finset.sum_singleton, h1, hq1]
  by_cases hk : q ∣ k
  · simp [hk]
  · simp [hk]

/-- `(M)` 的素数模替身：把原恒等式外层 `∑ g ∈ d₀.divisors` 的两段显式写出来。

原版（第 8239—8240 行）：
`∑ g ∈ d₀.divisors, μ g * (∑ k ∈ Q.filter (fun k => g * d ∣ k), W k * Disc k)`
本素数模版：
`g = 1` 段 → `Q.filter (fun k => d ∣ k)`（正向主项）；
`g = q` 段 → `Q.filter (fun k => q * d ∣ k)`，带 `μ q = -1` 权重（被扣掉的例外项）。
-/
theorem prime_moebius_two_term_mass {q d : ℕ} (hq : q.Prime) (Q : Finset ℕ) (W A : ℕ → ℤ) :
    (∑ g ∈ q.divisors, (ArithmeticFunction.moebius g : ℤ) *
        (∑ k ∈ Q.filter (fun k => g * d ∣ k), W k * A k))
      = (∑ k ∈ Q.filter (fun k => d ∣ k), W k * A k)
        - (∑ k ∈ Q.filter (fun k => q * d ∣ k), W k * A k) := by
  have h1 : (ArithmeticFunction.moebius 1 : ℤ) = 1 := by
    rw [ArithmeticFunction.moebius_apply_one]
  have hq1 : (ArithmeticFunction.moebius q : ℤ) = -1 := by
    rw [ArithmeticFunction.moebius_apply_prime hq]
  have hins : (1 : ℕ) ∉ ({q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact fun h => hq.ne_one h.symm
  rw [prime_divisors_two hq, Finset.sum_insert hins, Finset.sum_singleton, h1, hq1]
  simp only [one_mul, neg_mul]
  ring

/-- 素数模上 `x ^ 2 + 1 = 0` 的根恰有 `±r`。

`[Fact q.Prime]` 是语句层的硬性要求（`Finset.univ : Finset (ZMod q)` 需要
`Fintype (ZMod q)`，而它只由 `NeZero q` 提供，`NeZero q` 又由 `Fact q.Prime` 提供），
裸假设 `hq : q.Prime` 撑不起实例搜索。`q ≠ 2` 是本质条件：`q = 2` 时只有一个根，
见 `roots_card_one_at_two`。 -/
theorem roots_card_two {q r : ℕ} [Fact q.Prime] (hq : q.Prime) (h2 : q ≠ 2)
    (hr : q ∣ r ^ 2 + 1) :
    (Finset.univ.filter (fun x : ZMod q => x ^ 2 + 1 = 0)).card = 2 := by
  have hroot : (r : ZMod q) ^ 2 + 1 = 0 := by
    have h1 : ((r ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
      rw [CharP.cast_eq_zero_iff (ZMod q) q]
      exact hr
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h1
  have hne : (r : ZMod q) ≠ -(r : ZMod q) := by
    intro heq
    have hsum : (r : ZMod q) + (r : ZMod q) = 0 := by
      linear_combination heq
    have h2r : (2 : ZMod q) * (r : ZMod q) = 0 := by
      rw [two_mul]
      exact hsum
    have h2z : (2 : ZMod q) ≠ 0 := by
      intro hzero
      have hdvd : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp hzero
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ q := hq.two_le
      omega
    have hrz : (r : ZMod q) = 0 := by
      rcases mul_eq_zero.mp h2r with h | h
      · exact absurd h h2z
      · exact h
    have hqr : q ∣ r := (CharP.cast_eq_zero_iff (ZMod q) q r).mp hrz
    have hqr2 : q ∣ r ^ 2 := by
      have hsq' : r ^ 2 = r * r := by ring
      rw [hsq']
      exact dvd_mul_of_dvd_left hqr r
    have hq1 : q ∣ 1 := by
      have hstep : q ∣ r ^ 2 + 1 - r ^ 2 := Nat.dvd_sub hr hqr2
      simpa only [Nat.add_sub_cancel_left] using hstep
    have hle1 : q ≤ 1 := Nat.le_of_dvd (by norm_num) hq1
    have hge : 2 ≤ q := hq.two_le
    omega
  have hset : Finset.univ.filter (fun x : ZMod q => x ^ 2 + 1 = 0)
      = ({(r : ZMod q), -(r : ZMod q)} : Finset (ZMod q)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      have hsq : x ^ 2 = (r : ZMod q) ^ 2 := by
        linear_combination hx - hroot
      have hmul : (x - (r : ZMod q)) * (x + (r : ZMod q)) = 0 := by
        calc (x - (r : ZMod q)) * (x + (r : ZMod q))
            = x ^ 2 - (r : ZMod q) ^ 2 := by ring
          _ = 0 := by rw [hsq, sub_self]
      rcases mul_eq_zero.mp hmul with h | h
      · left
        linear_combination h
      · right
        linear_combination h
    · intro hx
      rcases hx with hx | hx
      · rw [hx]
        exact hroot
      · rw [hx, neg_sq]
        exact hroot
  rw [hset, Finset.card_pair hne]

/-- `h2 : q ≠ 2` 的必要性：`q = 2` 时 `x ^ 2 + 1 = 0` 在 `ZMod 2` 上只有根 `1`。 -/
theorem roots_card_one_at_two :
    (Finset.univ.filter (fun x : ZMod 2 => x ^ 2 + 1 = 0)).card = 1 := by
  decide

end GoldbachCircleToolkit.MobiusPrime
