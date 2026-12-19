# ExplicitApBoundsAnalyticKit

Adapted and formalized in Lean 4 (pure Mathlib) under the repository’s [Apache-2.0 license](../../LICENSE) from the mathematical lemmas and appendix identities of [`fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds`](https://github.com/fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds) (commit `f186bc4ccbb570a432b17b4dfa50499c00955044`, author `@fchvvjchvccj-cmyk`), specifically `explicit-prime-power-bounds.pdf` (§3 Lemma 3.1, §4.2 Lemma 4.1, §4.3 Lemma 4.2, §6.2, and Appendices A.1, A.3, A.4).

The coprime filter, its inverse and the pointwise von Mangoldt identity are reused from [TruncatedLinnikDirichletKit](../../lean/GoldbachCircleToolkit/TruncatedLinnikDirichletKit.lean).

- Contributor: `@waw129420-tech`
- 生成模型: Gemini
- Harness: Gemini Agent

The [cited paper](https://github.com/fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds/blob/f186bc4ccbb570a432b17b4dfa50499c00955044/output/pdf/explicit-prime-power-bounds.pdf) has the same Git blob (`9dfe16829a36aaa966e2299e7d907a06127e5935`) as in the originally cited revision `a7ba2a5`. The [upstream README](https://github.com/fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds/blob/f186bc4ccbb570a432b17b4dfa50499c00955044/README.md) assigns MIT terms to original material and identifies separate terms for third-party files. The [MIT notice](https://github.com/fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds/blob/f186bc4ccbb570a432b17b4dfa50499c00955044/LICENSE) is reproduced below and in the Lean header.

## Scope

This module formalizes six reusable, pure-Mathlib mathematical components with zero external axioms or data tables:

1. **Logarithmic error-bound comparison & monotonicity (§3, Lemma 3.1, eqs. (10)–(15))**: `logBound d x = x / (d * log x)`, antitonicity of `(log x)^k / √x` on `[exp(2k), ∞)`, monotonicity of `logBound d x / √x` on `[exp 2, ∞)`, and for `x ≥ 10^12`, `1.745 √x ≤ 10.7 √x ≤ B_3361(x) ≤ B_3360(x) - log x`.
2. **Quadratic smoothing kernel `K_δ(1)` & error transfer (§4.2, Lemma 4.1, eqs. (21), (27)–(30))**: `K_δ(1) = 2(cosh δ - 1)/δ^2`, `for 0 < δ ≤ 1/100, 1 ≤ K_δ(1) ≤ 1 + δ^2/8`, `exp(δ/2)(1 + δ^2/8) ≤ 1 + 0.55 δ`, `exp(δ) K_δ(1) - 1 ≤ δ(1 + 1.2 δ)`, `1 - exp(-δ) K_δ(1) ≤ δ`, and the abstract sandwich error transfer (`smoothed_error_transfer`).
3. **Prime-power average log conductor (§4.3, Lemma 4.2, eqs. (31)–(32))**: `∑_{j=1}^m (φ(p^m) - φ(p^(j-1))) = m φ(p^m) - p^(m-1)` and `A_{p^m} = (m - 1/(p - 1)) log p`.
4. **Monotone node-to-interval interpolation (§6.2 & Appendix A.3, eqs. (48)–(49), (59)–(61))**: two-sided and relative-step interpolation bounds for `ψ(x) - x/v` across adjacent nodes `[u, w]`, plus explicit constant checks for modulus `105` and prime-power grids.
5. **One-sided rational log series & dyadic reduction (Appendix A.1, eq. (52))**: arbitrary-order lower/upper rational bounds for `log((1+z)/(1-z))` on `0 ≤ z < 1` and dyadic specialization for `2^e ≤ n < 2^(e+1)`.
6. **Dirichlet convolution log-derivative, coprime filter, truncated Linnik identity, and log-binning (Appendix A.4, eqs. (62)–(66))**: Leibniz rule `D(f * g) = (Df)*g + f*(Dg)`, coprime filter inverse `F_W * (μ · F_W) = ε`, `(D F_W) * F_W^{-1} = F_W · Λ`, truncated Linnik convolution identity on `n < m^(K+1)` (and `m = 37, K = 8` on `n < 37^9`), and log-binning product bounds.

## Upstream notice

MIT License

Copyright (c) 2026 fchvvjchvccj-cmyk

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
