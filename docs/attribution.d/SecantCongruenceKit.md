# SecantCongruenceKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let Q be an integer polynomial of degree d ≥ 2, A = d |lc Q| and
n a positive integer. Choose L as the least positive integer with
n dividing A L^(d−1). The choice of L is independent of all shifts,
targets and test polynomials. For any integer polynomial F and any
integers h,t, the two congruences

    z − w ≡ h,    Q(z) − Q(w) ≡ t  (mod n)

restrict F(z) − F(w) to a list of at most (d−1)^ω(n) residues modulo L.
Here ω(n) counts distinct prime divisors. The list is given by
`residues`, with coverage and size certified by `residues_mem` and
`residues_card`. The same bound holds for every smaller divisor of L.
When n is squarefree and coprime to A, L = n is available.

## Why a single modulus works

The existence proof uses the closure under gcd from
[PolynomialProgressionPreimageKit](PolynomialProgressionPreimageKit.md).
If h = 0 the output residue is zero. Otherwise Q(X+h) − Q(X) − t
has degree d−1 and leading coefficient d lc(Q) h. The theorem
`root_cover` from [PolynomialRootCoverKit](PolynomialRootCoverKit.md)
gives a modulus B such that the roots occupy at most (d−1)^ω(n)
classes modulo B, and n divides A |h| B^(d−1). Consequently L divides
h B. Now the difference of two F-increments of length h is divisible
by h times the difference of their starting points. This proves
constancy modulo L on each of the B-classes, including for singular h.

## Two pairs

Suppose the constraints on z,w also contain the differences from a
pair x,y. Given a list D of possible triples

    (x − y mod n, Q(x) − Q(y) mod n, F(x) − F(y) mod L),

`table_mem` and `table_card` give at most |D| (d−1)^ω(n) residues
for F(x) − F(y) + F(z) − F(w) modulo L. If only the classes of x and
y in S,T modulo n are known, `two_sources` and `two_sources_mem`
work with the factor |S| |T|. No injectivity assumption is needed.

The [examples](../../lean/Examples/SecantCongruenceKitDemo.lean)
show unique transfer for quadratic Q on a squarefree modulus and a
list of at most two residues modulo 5 for monic cubic Q modulo 25.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
