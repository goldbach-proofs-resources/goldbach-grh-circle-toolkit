# ABC conjecture and the Fermat–Catalan problem

## Result proved here

Assume the ABC conjecture. Then there are only finitely many distinct primitive power triples

\[
A+B=C,\qquad A=x^m,\quad B=y^n,\quad C=z^k,\\
\gcd(x,y,z)=1,\qquad \frac1m+\frac1n+\frac1k<1,
\]

with positive integers `x,y,z` and exponents `m,n,k >= 2`. This is the finiteness conclusion of Fermat–Catalan, with the usual convention that changing an exponent on the base `1` does not create a new power triple. The proof does **not** classify the triples or prove that the ten currently known types are exhaustive.

## Proof

Write `S = 1/m + 1/n + 1/k`. First, the exponent condition gives the uniform bound

\[
S \leq \frac{41}{42}.
\]

To see this, reorder the exponents so `m <= n <= k`. If `m = 2` and `n = 3`, then `S < 1` forces `k >= 7`, so `S <= 1/2 + 1/3 + 1/7 = 41/42`. If `m = 2,n >= 4`, then for `n=4` the strict inequality forces `k >= 5`, giving `S <= 19/20`; for `n >= 5`, `S <= 1/2 + 2/5 = 9/10`. If `m >= 3`, then for `m=n=3` we must have `k >= 4`, giving `S <= 11/12`; for `n >= 4`, `S <= 1/3 + 2/4 = 5/6`. All these bounds are at most `41/42`. The bound is sharp: exponent signature `(2,3,7)` attains it.

Now set `A=x^m`, `B=y^n`, `C=z^k`. The three bases are pairwise coprime: for example, a prime dividing both `x` and `y` also divides `z^k=x^m+y^n`, hence divides `z`, contradicting `gcd(x,y,z)=1`. Thus `gcd(A,B)=1`, and ABC applies to `A+B=C`.

Let `rad(N)` denote the product of the distinct prime factors of `N`. Since `rad(ABC)=rad(xyz) <= xyz`, while `x^m<C` and `y^n<C`,

\[
\operatorname{rad}(ABC) \leq xyz \leq C^{1/m+1/n+1/k} \leq C^{41/42}.
\]

Apply ABC with `\varepsilon=1/42`. There is a constant `K` such that

\[
C \leq K\operatorname{rad}(ABC)^{43/42}
  \leq K C^{(41/42)(43/42)}
  = K C^{1763/1764}.
\]

Therefore `C^(1/1764) <= K`, hence `C <= K^1764`. Since `A,B<C`, all three power values are bounded. Only finitely many integer triples `(A,B,C)` satisfy this bound, proving the stated finiteness result. If all bases are required to exceed `1`, the exponents are bounded as well, since `2^m <= C`, `2^n <= C`, and `2^k <= C`.

### Conditional explicit bound from a recent preprint

The OpenAI preprint dated December 11, 2026 states the effective inequality `c <= max(tow6(10^15 N), rad(abc)^(1+epsilon))`, where `N = 1 + ceil(1/epsilon)` and `tow0(t)=t`, `tow(j+1)(t)=2^(tow(j)(t))`. Treating this preprint theorem as an additional premise, choose `epsilon=1/42`, so `N=43`. Our radical estimate gives `rad(ABC)^(43/42) <= C^(1763/1764) < C`. Hence the maximum inequality forces

`C <= tow6(43 * 10^15)`.

This is an explicit finite bound, but it is far too large for a direct enumeration. This paragraph is conditional on the preprint's effective theorem; it is not an independent verification of that theorem.

## What remains for the sharp classification

The argument gives an unspecified bound because ordinary ABC only asserts the existence of `K`. Even an effective but astronomically large bound would reduce the problem to a finite search without making that search a practical or independently checkable classification. No step above rules out an additional primitive triple below the bound. Proving that the known ten types are the complete list needs further input that excludes all remaining exponent signatures or a verifiable finite classification.

There is a concrete obstruction to the exact list. Every one of the ten known types has an exponent equal to `2`. Therefore, if the exact Fermat–Catalan list were proved, it would rule out every primitive solution with all three exponents at least `3` and reciprocal sum less than `1`. The sole equality case `1/3+1/3+1/3=1` is already excluded by Fermat's Last Theorem for exponent `3`. Thus the sharp list would imply Beal's conjecture. This explains why the ABC-to-finiteness estimate alone does not close the classification: it bounds the solutions but does not eliminate the Beal-type signatures.

For background, see the [Fermat–Catalan conjecture overview](https://mathworld.wolfram.com/Fermat-CatalanConjecture.html) for the standard statement and the ten known types, and the [generalized Fermat equation survey](https://www.sciencedirect.com/science/article/pii/S072308692500043X) for the fixed-signature results.

Effective ABC statement used for the conditional bound: [OpenAI, *The abc conjecture*, December 11, 2026 preprint](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/The-abc-conjecture-December-11-2026/build/main.tex).
