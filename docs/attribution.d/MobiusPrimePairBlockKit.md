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

Canonical reconstruction takes the least prime factor twice and proves the factorization and ordering explicitly. The resulting whole-tail formula needs no externally chosen prime pair.

For squarefree n=(pq)(rs), with primes p,q,r,s and p≤q≤r, the band qr≤Z, s≤Z, Z<pqr, Z<ps has two nonzero blocks of opposite signs. The full tail is log(pqr)-log(s), while the absolute profile mass is log(pqr)+log(s). Thus taking absolute values separately loses exactly 2log(s), and the squared profile majorant exceeds the squared tail by 4log(pqr)log(s). The module also bounds the tail by (pqr-s)/s using the standard inequality log(x)≤x-1. The example n=3255=3·5·7·31, Z=35 proves strict improvement with Z²<n. These are elementary consequences of the exact profile, not a new asymptotic theorem.

The crossing identity also lifts to an additional arbitrary cofactor t>1. For squarefree n=(pq)(rs)t with primes p≤q≤r and s prime, assume (qr)t≤Z, st≤Z, Z<pqr, and Z<ps. Exact block scaling uses the integer quotient cutoff Z/b for each divisor b of t. Core coarsening retains every divisor term. Every resulting block equals μ(b)(log(s)-log(pqr)): the logarithm of the complementary factor t/b cancels inside the block. The complete Möbius sum over all divisors of t is zero, so both the truncated logarithmic sum and the entire tail vanish. None of the cofactor divisors or scale conditions is discarded.

The example n=55,021,497=3·23·29·31·887 with Z=2697 proves this exact zero and the integer power inequality Z⁹<n⁴. A complete divisor enumeration proves that every composite core factor still has an incomplete block at this cutoff. Thus the example is outside the earlier complete-block-gap zero criterion. These finite arithmetic facts do not assert that a full admissible tuple of an external analytic problem has been constructed.

The bounds and zero identities apply pointwise. They do not establish a uniform saving for a prime average, the final signed outer second moment, or the complete long-row comparison. No external analytic hypothesis is introduced.

The lifted crossing argument also cancels a local core block inside an arbitrary positive coprime complementary factor. Its logarithmic scale is retained until the full core-cofactor Möbius sum vanishes. Every ambient cofactor block uses its exact integer quotient cutoff Z/b. Filtering these proved local zeros from the earlier boundary gives an exact complete signed-tail reconstruction and a no-larger smaller-side mass. No condition is imposed that the entire ambient cofactor family lie in one crossing band.

For n=110,042,994=2·55,021,497 and Z=2697, the old core boundary is {1,2}. The block at 1 cancels, while the block at 2 is -3log(887). The full tail is 3log(887)>0. The surviving boundary is {2}; its smaller-side mass is 12, whereas the previous boundary mass is 28. This is a strict finite arithmetic improvement even for a nonzero complete tail. It does not supply a uniform outer-average saving or a final signed row-energy bound.

For a squarefree integer n=(pq)(rs)t, the constant-band extension selects exactly those cofactor divisors b for which (qr)b≤Z, sb≤Z, Z<(pqr)b, and Z<(ps)b. Each selected block is μ(b)(log(s)-log(pqr)). Their entire signed contribution is therefore the same logarithmic difference times the integer sum of μ(b) over this band. Every other surviving boundary block remains in the exact residual sum.

The new majorant uses the absolute value of this single integer coefficient, followed by the previous smaller-side bound on every residual block. It is proved no larger than the previous crossingMass times log(n), for the same core. The explicit guaranteed saving is (cardinality of the band minus the absolute integer coefficient) times |log(s)-log(pqr)|. No hypothesis that the entire cofactor divisor family lies in the band is needed.

The worked example n=2,940,630=(3·5)(7·67)·418, Z=1500 has selected divisors {19,22}. Neither divides the other. The corresponding nonzero blocks are log(105)-log(67) and its negative, so their combined contribution is exactly zero. The bound improves strictly over the previous surviving-boundary majorant, with an explicit saving of at least 2(log(105)-log(67)); also Z²<n. All other blocks remain. This finite example is not asserted to realize every parameter condition of an external analytic task, and it does not prove a global average or either final analytic core.
