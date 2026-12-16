# MonomialCongruenceKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

Let n ≤ m be natural numbers. Take integers e, f, u and a natural
number H. Suppose e divides l f for no nonzero integer l with
|l| ≤ 2 H². Consider all nonzero integer pairs (x, a) satisfying

```text
a u ≡ xⁿ f (mod e),        |x|ᵐ |a| ≤ H.
```

If any such pair exists, `classify` finds one, denoted (g, c), for
which the complete solution set consists of

```text
(g t, c tⁿ)    for nonzero integers t with |t|^(m+n) |g|ᵐ |c| ≤ H.
```

Every statistic of these solutions takes at most 2R values if all
natural numbers t satisfying t^(m+n) ≤ H are at most R. The example
attains this bound with both coefficients equal to two, positive
m+n, H = R^(m+n), and any modulus of absolute value above 4 H².

## Proof

Cross multiplication of the two congruences gives a determinant
of absolute value at most 2 H² whose product with f is divisible
by e. The order hypothesis makes this determinant zero. Dividing
both first coordinates by their gcd gives coprime factors. Their
n-th powers are coprime as well, so Bézout's identity gives a new
solution whose first coordinate is the gcd. A solution minimizing
the absolute first coordinate therefore divides every first
coordinate. The determinant identity forces the second coordinate.
No cancellation of either coefficient modulo e is needed.

## Smaller order thresholds

For n < m, let L be a positive integer and only require the implication
e ∣ l f → l = 0 when |l| ≤ L. Let H ≥ 1. For any statistic of the two
coordinates, the size S of its image satisfies

```text
S L ≤ (floor(log₂ H) + 1) (2 R L + 20 · 2ⁿ H).
```

In a dyadic interval M ≤ |x| ≤ 2M the determinant has absolute value
at most 2^(n+1) H / M. If this is at most L, a common divisor argument
gives at most 2R abscissas with at most one ordinate for each. In the
other intervals, at a fixed x the values of xⁿ a are spaced by more
than L. Counting these values and summing over at most 5M choices
of x gives the second term. The example `linearOrder` uses L = H.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
