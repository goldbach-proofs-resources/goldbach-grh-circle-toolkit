# MobiusPrimePairBlockKit

Formalization by hongwei-2026 with assistance from OpenAI gpt-6.1-sol. Released under Apache-2.0. The proofs extend the author's [divisor-block API](../../lean/GoldbachCircleToolkit/MobiusDivisorBlockKit.lean) using standard multiplicativity and real logarithm identities. No third-party proof implementation is copied. These finite identities are not claimed as a new analytic cancellation theorem.

Let p≤q be distinct primes, let t be positive with gcd(pq,t)=1, and let b divide t. The block over divisors of pq contains four terms. Its values in successive cutoff regions are:

- Z<b: zero.
- b≤Z<pb: μ(b) log(pq(t/b)).
- pb≤Z<qb: μ(b) log(p).
- qb≤Z<pqb: -μ(b) log(t/b).
- pqb≤Z: zero.

The module proves the four-term expansion, every region including endpoints, an exact signed sum for the entire logarithmic tail when pqt is squarefree, and a majorant summing the absolute profile weights. All divisors of t are retained. For a squarefree cofactor the profile weight equals the absolute block value, and the full profile mass is proved no larger than the earlier smaller-side majorant. It also proves existence of an ordered prime-pair factorization for every composite natural number greater than one; squarefreeness then supplies the coprimality required by the profile.

The [examples](../../lean/Examples/MobiusPrimePairBlockKitDemo.lean) check all cutoff endpoints, evaluate a complete nonzero tail, prove strict improvement over the earlier smaller-side bound in the middle region, and exhibit a zero block which still crosses the cutoff.

Canonical reconstruction takes the least prime factor twice and proves the factorization and ordering explicitly. The resulting whole-tail formula needs no externally chosen prime pair. The bounds apply pointwise. They do not establish a uniform saving for a prime average, the final signed outer second moment, or the complete long-row comparison. No external analytic hypothesis is introduced.
