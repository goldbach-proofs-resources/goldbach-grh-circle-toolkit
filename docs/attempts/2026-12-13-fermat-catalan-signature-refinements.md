# Fermat–Catalan signature reductions and a conditional height refinement

This note adds two deductions to the earlier ABC finiteness attempt. The first reduces the exponent signatures that contain a square exponent. The second uses already classified fixed signatures to improve a conditional effective-ABC bound. Neither result proves the sharp Fermat–Catalan classification.

## 1. Divisor-minimal signatures containing a square

Call an exponent multiset (2,a,b) hyperbolic if a,b >= 2 and 1/2 + 1/a + 1/b < 1.

A divisor reduction replaces a term u^e by (u^(e/d))^d, where d | e and d >= 2, leaving that term on the same side of the equation. We order a,b only to describe the exponent multiset. Since a hyperbolic pair has only finitely many divisor pairs, every such signature reduces to one that is minimal among its hyperbolic divisor reductions.

Every divisor-minimal hyperbolic multiset containing exponent 2 is one of:

- (2,p,q), where p,q are primes and 1/p + 1/q < 1/2;
- (2,4,p), where p >= 5 is prime;
- one of (2,3,8), (2,3,9), (2,3,10), (2,3,12), (2,3,15), (2,3,25), (2,4,6), (2,4,8), (2,4,9), (2,5,6), (2,5,9), or (2,6,6).

Here is a direct proof. Write a <= b; hyperbolicity is equivalent to 1/a + 1/b < 1/2. The least exponent cannot be 2.

If a=3, hyperbolicity requires b>=7. A proper divisor d|b remains hyperbolic exactly when d>=7. Thus a minimal b is a prime at least 7, or a composite greater than 6 all of whose proper divisors are at most 6. Those composites are exactly 8,9,10,12,15,25.

If a=4, hyperbolicity requires b>=5, and a divisor d|b remains hyperbolic exactly when d>=5. The minimal possibilities are primes at least 5 and the composites 6,8,9.

If a=5, sorted order gives b>=5. A divisor d|b remains hyperbolic exactly when d>=4. The minimal possibilities are primes at least 5 and the composites 6,9; the composite 4 belongs to the already listed sorted pair (4,5).

If a=6, every b>=6 is hyperbolic. For b>6, reducing a to 3 remains hyperbolic because 1/3+1/b<1/2. Hence the only minimal pair in this case is (6,6).

Finally suppose a>=7. If a is composite, a prime divisor 3 gives the hyperbolic reduction (3,b); a prime divisor at least 5 also gives a hyperbolic reduction; and if a is a power of 2, reducing it to 4 is hyperbolic. So minimality forces a to be prime. If b is composite, an odd prime divisor gives a hyperbolic reduction after sorting, while a power of 2 can be reduced to 4, again leaving a hyperbolic pair. Thus b is prime. This is the prime-pair family and completes the proof.

The reduction preserves the equation's term positions, signs, and primitive prime support: replacing u^e by (u^(e/d))^d does not change the prime divisors of u. Sorting the exponents does not authorize moving a term across the equality. The list is a reduction of exponent signatures only; it does not rule out any solution of a listed signature or classify the listed equations.

## 2. A stronger reciprocal-sum cutoff from solved signatures

Let S=1/m+1/n+1/k, with m<=n<=k and S<1. A short exhaustion shows that S > 61/66 is possible only for signatures (2,3,k) with 7<=k<=10, or (2,4,5). Indeed, if m>=3, then S<=11/12<61/66; if m=2,n=3, the inequality is equivalent to k<11, while hyperbolicity requires k>=7; if m=2,n=4, it forces k=5; and if m=2,n>=5, then S<=9/10<61/66.

Ratcliffe and Grechuk's survey records the fixed-signature classifications up to permutations. Its Table 1.1 cites complete results for (2,3,7), (2,3,8), (2,3,9), (2,3,10), and (2,4,5); the (2,3,11) entry is marked as relying on GRH, but it is not needed for this cutoff. Consequently, any primitive Fermat–Catalan solution not already covered by those unconditional fixed-signature classifications has S<=61/66. This is a statement about remaining signatures, not a proof that those signatures contain no solutions.

There is a more recent preprint by Manvir Jaswal, dated October 1, 2026, which states unconditional complete classifications for x^2+y^3=z^n at n=11,17,19. Assuming its n=11 theorem is correct, the sorted-signature exhaustion improves: S>71/78 can occur only for (2,3,k) with 7<=k<=12, (2,4,5), (2,4,6), or (3,3,4). The survey classifies the other signatures in this list unconditionally, and Jaswal's preprint supplies (2,3,11); because 3 and 11 are odd, changing signs converts all three placements of these exponents to the canonical equation. Thus, under that preprint premise, every not-yet-classified solution has S<=71/78. The 2026 preprint has not been independently checked for this note; the unconditional published-results cutoff above remains 61/66.

## 3. Conditional effective height bounds

For A=x^m, B=y^n, C=z^k with gcd(x,y,z)=1, the equation implies pairwise coprimality of x,y,z. Thus rad(ABC)=rad(xyz)<=xyz. Since A<C and B<C, we have x<C^(1/m), y<C^(1/n), and z=C^(1/k), giving rad(ABC)<C^S.

The strict inequality follows from x^m=A<C, y^n=B<C, and z=C^(1/k). Assume, in addition, the effective inequality stated in the cited December 11, 2026 ABC preprint:

    C <= max(tow_6(10^15 N), rad(ABC)^(1+epsilon)),

where N=1+ceil(1/epsilon), tow_0(t)=t, and tow_(j+1)(t)=2^(tow_j(t)). If S<=s, choose the endpoint epsilon=1/s-1. Then (1+epsilon)S<=1; strictness in rad(ABC)<C^S implies rad(ABC)^(1+epsilon)<C. The maximum inequality therefore forces C<=tow_6(10^15 N).

For the published-results cutoff s=61/66, take epsilon=5/61; this gives N=14 and the conditional bound

    C <= tow_6(14 * 10^15).

If the n=11 result in Jaswal's 2026 preprint is also accepted, take s=71/78, epsilon=7/71, and N=12, obtaining

    C <= tow_6(12 * 10^15).

These are conditional bounds only: the first depends on the effective ABC preprint; the second also depends on the fixed-signature n=11 preprint. This endpoint argument does not give a height bound from ordinary ineffective ABC C<=K rad(ABC)^(1+epsilon), because it yields only C<KC when the radical exponent reaches 1.

## Scope

The signature reduction leaves infinitely many prime-pair families, and none of the reductions classifies their equations. The explicit bounds are far too large for direct enumeration. No new Fermat–Catalan solution or proof of the sharp ten-solution list is obtained here.

## References

- A. Ratcliffe and B. Grechuk, Generalised Fermat equation: a survey of solved cases, Table 1.1 and its footnotes; arXiv:2412.11933v2 (2025): https://arxiv.org/abs/2412.11933
- M. Jaswal, New exponents for the generalized Fermat equation, preprint page updated October 1, 2026. Its n=11 result is used only as an explicit additional premise above: https://manvirjaswal.github.io/
- B. Poonen, E. F. Schaefer, and M. Stoll, Twists of X(7) and primitive solutions to x^2+y^3=z^7, Duke Mathematical Journal 137 (2007), 103–158; arXiv:math/0508174: https://arxiv.org/abs/math/0508174
- OpenAI, The abc conjecture, fixed repository revision 2c4c41bc28c6b9ea621a8ca587988cfff55c269c. This note does not independently verify the effective theorem: https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/The-abc-conjecture-December-11-2026/build/main.tex
