# RoughMoebiusTransferKit

[Module](../../lean/GoldbachCircleToolkit/RoughMoebiusTransferKit.lean) · [Dirichlet character example](../../lean/Examples/RoughMoebiusTransferKitDemo.lean)

## Finite estimates

Open `GoldbachCircleToolkit.RoughMoebiusTransfer`. The set `rough z X`
contains the integers $1<n\le X$ whose prime factors all exceed $z$.
The lower endpoint excludes the unit. The coefficient $f$ is complex and
satisfies $f(mp)=f(m)f(p)$ whenever $p$ is prime and coprime to $m$.

- `peel` writes the weighted Möbius sum as a sum over cofactors $m$.
  The inner prime interval is $z<p\le X$ for $m=1$. For larger $m$ the
  upper endpoint is $\min(\lfloor X/m\rfloor,P^-(m)-1)$, where
  $P^-(m)$ is the least prime divisor. The strict inequality at $P^-(m)$
  discards terms divisible by the square of their least prime.
- `norm_rough_le` assumes $|f(n)|\le1$ and a bound $KY$ on the norm of
  the prime sum over $(z,Y]$ for each integer $z\le Y\le X$, with $K\ge0$.
  The resulting bound is $KX H_{\lfloor X/(z+1)\rfloor}$, where $H_M$
  is the harmonic number and $H_0=0$.
- `card_removed_le` and `norm_removed_le` bound the cost of removing
  terms that share a prime factor with a positive integer $j$. The latter
  works for terms of norm at most one in any seminormed additive commutative
  group. The cost is at most the sum of $\lfloor X/p\rfloor$ over distinct
  prime divisors $p$ of $j$ with $p>z$.
- `norm_coprime_rough_le` combines the bounds. In particular, the deletion
  cost vanishes for a modulus supported on primes at most $z$.
  The example `roughCharacterDemo` uses a Dirichlet character and replaces
  this cost by $\omega(j)X/(z+1)$.

## Attribution

TBBnozomi developed these finite lemmas and the example for this toolkit
using Mathlib. The decomposition uses the classical least prime factor
argument. All bounds on prime sums are supplied by the caller.
The code is released under [Apache-2.0](../../LICENSE).

Developed with GPT-6 via Codex CLI 0.177.3. Compilation and axiom checks
are automated with Lean 4.36.0. Only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` are allowed.
