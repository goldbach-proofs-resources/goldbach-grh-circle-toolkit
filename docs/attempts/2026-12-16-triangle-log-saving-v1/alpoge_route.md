> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# Round 19: Alpöge's method (idea 3)

Source read: grh_show_term (goldbach-work/lean/Migrated/lsernau/grh-lean/grh_show_term), files
src/New/Reduction/MainInequality.lean, OneSidedBound.lean, PrimeSums.lean.

## 1. What the method proves

- Main inequality (`star_inequality`): m · rem ≤ f · a · log⁵ b, where rem = Σ_{τ∈Φ_a} (s_fin(a,τ) − s_main)
  and the prime sums are s_fin(y, τ) = Σ_{n≤a} Λ_K(n) (y/n − κ(−nτ))₊, Λ_K(n) = Λ(n)(1 − (n/d)).
- In prime terms (`Data.primeRemainder_le`):

      R_{q₀}(x) ≤ φ(q₀) log⁶ b / m + |R_{q₀}(x₁)| + log b · |R₁(x₁)|,
      R_q(x) = Σ_{n≤x} λ(n) (1/n − 1/x) − log x/φ(q) − c_q,  λ = Λ_K restricted to n ≡ 1 (mod q),

  with m ∈ [√x, 2√x] and scales (log b)^100 ≤ x, x^{10⁶} ≤ x₁, x₁^{10⁶} ≤ b. The prime number theorem
  at x₁ removes the last two terms; the result R_{q₀}(x) ≤ x^{−1/2+ε} gives RH through a one-sided
  (positivity) criterion.
- Error budget per dimension (MainInequality.lean): size f a log⁴ b, index 20 log(1+2b²) · f a log³ b,
  covolume 3 f a log⁴ b.

## 2. Four properties, each of which blocks the task

(a) RH-level output. R(x) = −∫_x^∞ Δ_λ(y) dy/y². In any system with RH and zero density ≪ log t,
|R(x)| ≤ x^{−1/2} Σ_ρ |ρ(ρ−1)|^{−1} = O(x^{−1/2}). The method's bound is weaker than this. It carries no
information beyond RH, and by barrier_theorem.md information at the level of RH cannot give the task.

(b) One-sided. Only upper bounds for R. The weights (y/n − κ)₊ are ramps in 1/n; isolating primes near
N/2 needs second differences of ramps, i.e. coefficients of both signs, which one-sided bounds cannot
be combined into.

(c) Long average. The weight 1/n − 1/x covers all n ≤ x. Measured with alpoge_check.py (q₀ = 1, no
twist), in units of x^{−1/2}:

| world | max √x · |R(x) − R(N)|, x ∈ [N/100, N] | at N/2 | window N/2 ± N^{3/4} |
|---|---|---|---|
| real primes, N = 10^7 | 0.024 | 0.015 | 0.013 |
| fake world tuned to N = 10^7 | 0.148 | −0.048 | −0.030 |

The fake world's resonance (S/N = 8.4 against 0.52) changes this quantity by a few hundredths of x^{−1/2}.

(d) Losses. log b ≥ 10¹² log x, so the bound is at least 10^{72} log⁶x · x^{−1/2} (≈ 1.8 · 10^{79} x^{−1/2}
at x = 10^7). The polylog(b) losses come from the size–index–covolume comparison, and the auxiliary scales
must be astronomically larger than x.

## 3. Verdict

To help with the task the method would have to give two-sided, short-interval, log-precise statements that
go beyond RH. These are four separate upgrades; the last one is the open problem itself. Idea 3 does not
apply in its present form. What might be worth keeping: the method is pointwise in x and uses arithmetic
objects (theta lifts, lattices over CM fields) that Beurling worlds do not have, so a "beyond RH" statement
from size against divisibility would be a new kind of input. No handle for that was found.
