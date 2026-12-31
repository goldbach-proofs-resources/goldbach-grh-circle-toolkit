# Local-factor transfer and branch loss in rough-box counts

A typical rough-box count T(N) is bounded below on the scale N/(log N)^2.
This note separates two additional inputs needed to obtain a lower bound for a
particular branch at a scale with a varying local factor.

## The normalization gap

For an even positive integer N, write D(N) for the product of (p−1)/(p−2)
over odd primes p dividing N. The inequality D(N)≥1 only permits discarding
the factor from a lower bound. The reverse step requires extra information.

Indeed, D(N) is unbounded even over even integers. Take N to be twice the
product of all odd primes at most y. Every factor (p−1)/(p−2) exceeds
p/(p−1), as follows by cross multiplication. Including the factor 2 at
p=2, the product of p/(p−1) over primes at most y is at least the sum of
1/n for 1≤n≤y by expansion of the finite product of geometric series.
The harmonic sums tend to infinity. Consequently an abstract lower bound
T(N)≥cN/(log N)^2 cannot be upgraded to
T(N)≥c′D(N)N/(log N)^2 for a fixed c′>0 by changing the constant alone.
A hypothetical T(N) at the original scale satisfies the first inequality
and fails the second along these even integers. This observation is about
the implication between scales, not a construction of actual rough-box samples.

## Transfer to one branch

For nonnegative masses P,K,R with T=P+K+R, a comparison P≤ρK and a
remainder estimate R≤θT give K≥(1−θ)T/(1+ρ), provided ρ≥0 and 0≤θ≤1.
An estimate for square factors can contribute to R. It has to control
the whole remainder in this model, or be combined with estimates for
the other parts. The comparison must use the same weights and support
as the mass identity.

This gives separate targets for a rough-box reduction: a mass lower bound
that already includes D(N), and a comparison with a remainder coefficient
bounded away from one after switching. The identities and the finite-product
argument above were checked on paper. For related branch bounds and their
ranges, see [the semiprime tail budget](2026-12-09-red2-semiprime-tail-budget.md)
and [the rough-fifth Liouville audit](2026-12-09-red2-liouville-missed-target.md).
