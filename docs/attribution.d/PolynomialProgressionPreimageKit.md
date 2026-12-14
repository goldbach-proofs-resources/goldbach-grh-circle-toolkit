# PolynomialProgressionPreimageKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Let P be an integer polynomial of positive degree d with leading
coefficient of absolute value a. Fix a positive integer q. There is a
single divisor M of q that works with every output origin and length.

If A is a finite subset of the natural numbers and P(A) lies in an
arithmetic progression of step q with at most H^d terms, then A is
contained in at most d^ω(q) progressions, each of step M and at most
C(P) H + 1 terms. Their origins can be chosen in A. The constant is
the explicit natural number `dilation P`.

For a finite set of arbitrary integers the coefficient-independent
bound gives at most d^(ω(q)+1) input progressions of 2H terms each,
with the same step M. It also covers outputs t + qi with |i| < H^d.

## Proof

* On nonnegative inputs y ≤ x, the differences of consecutive powers
  grow by a factor of at least x. The leading term therefore controls
  P(x) − P(y) once x passes an explicit threshold. This gives a bound
  for (x − y)^d in terms of |P(x) − P(y)| + 1 for every input.
* Use [PolynomialRootCoverKit](../../lean/GoldbachCircleToolkit/PolynomialRootCoverKit.lean)
  on P minus the output origin. The resulting modulus L satisfies
  q ∣ a L^d. Such positive moduli are closed under greatest common
  divisors. Their least element M divides every one of them, so the
  same bound on the number of classes holds modulo M.
* Take the least element in each class. Divide the diameter bound by
  M^d to bound every index measured from that element.
* To remove dependence on coefficients, use the small values of
  P − t on each occupied residue class. Choose its least input z.
  Outside the first 2H terms, divide P(X) − P(z) by X − z. The
  leading coefficient is unchanged and the bound for the quotient
  is the corresponding bound in degree d − 1. Repeat at most d times.

The [examples](../../lean/Examples/PolynomialProgressionPreimageKitDemo.lean)
pass from indexed output values to the pairwise criterion and give
both the d-progression cover for natural inputs and the uniform
cardinality bound 2 d² H for integer inputs at a prime power step.

## Provenance and checks

The congruence cover is imported from the previously contributed toolkit
module linked above. No external proof code was adapted. Generated with
OpenAI GPT-6 in Codex 0.177.4. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
