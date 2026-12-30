# Signed Möbius fiber loss and its counting support

Fix an integer N≥2 and a finite set I of primes p in (N/3,N/2) with N−p>1.
Let F consist of prime labels s satisfying s^5≤N<s^6, and let F_s consist
of p in I with least prime factor of N−p equal to s. Consider

    L = ∑(s∈F) max(0, −∑(p∈F_s) μ(N−p)).

Each summand is at most the number of negative terms in the inner sum,
hence at most the number of squarefree members of F_s. The fibers are
disjoint, so their sum is bounded by the number of squarefree points in
the union. A bound on nonsquarefree points concerns the zero terms and
gives no cancellation estimate for the remaining signs.

When q=N−p is squarefree and q=s b with least prime factor s, multiplicativity
gives μ(q)=−μ(b) since s and b are coprime. This rewrites the sum while
leaving the needed signed estimate open.

The count M of p in I with N<minFac(N−p)^5 uses a disjoint support.
For instance N=248 and p=83 give N−p=165=3·5·11, with μ(165)=−1 and
3^5≤248<3^6. This p contributes a nonzero term to F_3 and is absent from M.
Thus the elementary bound by the strip's own count gives neither a
comparison L≤M nor a coefficient 1/6 against M. Those comparisons would
need new input. The numerical example checks support membership only
and does not assert a violation of either inequality.

This is a paper check of the support and sign accounting.
