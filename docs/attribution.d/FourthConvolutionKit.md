# FourthConvolutionKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Fix a map f from a finite index set A into an additive commutative
group, and real weights p on A. Define

    r(t) = sum over a in A of p(a) g(t + f(a)),
    m(d) = sum over f(a) - f(b) = d of p(a) p(b),
    E(p,f) = sum over d of m(d)^2.

For any finite T and any finite U containing T + f(A), the theorem
`convolution_fourth` gives

    sum over T of r(t)^4 ≤ E(p,f) (sum over U of g(x)^2)^2.

Both p and g may have either sign. The coefficient 1 is attained for
a single index of weight 1 with g supported at a single translated
point. Only the values of g on U enter the bound.

For three maps f, h, k on arbitrary finite sets, let n(t) count
h(b) + k(c) - f(a) = t. With unit weights, `triple_fourth` gives

    sum over T of n(t)^4 ≤ E(f) E(h) E(k).

Repeated values of any map retain their full multiplicities.
`restricted_hits` also controls the second moment of the counts
of h(b) - f(a) on a finite set in terms of its size, E(f) and
the number of pairs with the same h-value.

## Proof

Extend a test function w on T by zero. Pair r with w cubed, interchange
the sums and apply Cauchy–Schwarz in the translated variable. The
resulting squared norm of the dual sum is the pairing of m(d) with
the autocorrelation of w cubed. Splitting each term of this
autocorrelation into a product of degree two and one of degree four
and applying Cauchy–Schwarz gives

    sum over d of (sum over t of w(t)^3 w(t+d)^3)^2
      ≤ (sum over t of w(t)^4)^3.

Another Cauchy–Schwarz inequality and the choice w = r give the
claim. For the counting version take g to be the representation
function of h + k and bound its squared norm by the inner product
of the two difference counts. This is a finite proof of the
convolution estimate using only sums and inequalities.

The [examples](../../lean/Examples/FourthConvolutionKitDemo.lean)
bound the number of large triple fibres and apply signed weights
to a finite difference operator.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
