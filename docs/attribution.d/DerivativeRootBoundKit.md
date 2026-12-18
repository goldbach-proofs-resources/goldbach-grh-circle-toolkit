# DerivativeRootBoundKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let P be an integral polynomial, d a positive upper bound on its degree,
n a positive modulus, and S a finite set of integers at which P vanishes
modulo n. Suppose gcd(n, P′(x)) divides z at each x in S. Write ω(n) for
the number of distinct prime divisors of n.

- `labels` bounds the number of residues zx mod n by d^ω(n).
- `root_residues` bounds the number of residues x mod n by
  d^ω(n) gcd(n,z). For pairwise distinct representatives use `root_count`.
- `bezout_residues` takes a certificate U P + V P′ = z with integer
  polynomial coefficients. The local condition in `root_residues`
  also applies when z controls only the roots of interest.
- `power_residues` takes z = dc for the equation x^d ≡ c mod n.
  When c ≠ 0 and d ≤ 2^k, `reduced` gives the simpler upper bound
  τ(n)^k d |c|, with τ denoting the number of positive divisors.

## Prime powers

The key step is `local_separation`. For m = p^k, choose a collection
of roots x such that m does not divide P′(x)(x−y) for each ordered
pair of different members. Consider the integral polynomials

    Q_y(X) = (P(X) − P(y)) / (X − y).

On the diagonal Q_x(x) = P′(x). Off the diagonal m divides
Q_y(x)(x−y). Since the divisors of m are linearly ordered by
divisibility, p gcd(m,P′(x)) divides every off-diagonal Q_y(x)
but does not divide Q_x(x).

In an integral linear dependence of these polynomials, evaluation at
x forces the coefficient of Q_x to be divisible by p. Dividing all
coefficients by p gives descent. The independent polynomials have
degree less than d, so there are at most d of them. The singleton
case follows directly from d ≥ 1.

Choose one representative of each zx mod m. These representatives
meet the separation condition. Combine prime-power counts by the
injectivity of reduction into coprime moduli. Finally, for g = gcd(n,z),
the residue zx determines gx mod n, and the quotient of g (x mod n)
by n has only g possibilities.

The [examples](../../lean/Examples/DerivativeRootBoundKitDemo.lean)
treat simple roots, a cubic, a quadratic with discriminant and equality
for x² ≡ 1 modulo 8 and modulo 15.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
