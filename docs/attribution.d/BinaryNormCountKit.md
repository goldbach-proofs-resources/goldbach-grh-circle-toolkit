# BinaryNormCountKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statements

Write τ(m) for the number of positive divisors of m. Let c and n be
nonzero integers. For finite sets of **signed** integral solutions of
x² − c y² = n the module proves two uniform bounds.

- For c < 0, `definite` gives 6 τ(|n|), with no height parameter.
- For c > 0, `indefinite` gives 4 (1 + floor(log₂(H+1))) τ(|n|)
  when both absolute coordinates are at most H.

Neither constant depends on the size of c. The statements allow
imprimitive solutions and square coefficients.

## Why one divisor count suffices

`divisor_classes` partitions the points by positive divisors of |n|
so that n divides 2(xx′ − cyy′) within each class. If a prime dividing
n divides every second coordinate, it also divides every first
coordinate. Divide the whole family by the prime and recurse on the
smaller level. Otherwise every prime power dividing n has some
solution with invertible second coordinate. Combining the resulting
local roots gives an integer r with r² congruent to c modulo |n|.

The label is gcd(n, x − ry). Equal labels give divisibility of both
cross products (x − ry)(x′ + ry′) and (x′ − ry′)(x + ry) by n.
Adding them gives the required bilinear divisibility.

For negative c, an orthogonal pair limits the class to four points.
If no such pair exists, fix a point p. Apart from p and its opposite,
the bilinear form against p has absolute value |n|/2. Its sign and
the sign of the determinant determine the point. The example with
x² + 3y² = 4 attains the resulting six-point bound on a compatible family.

For positive c, first take absolute coordinates. On positive levels
group by floor(log₂(y+1)), and on negative levels use x instead.
In one band, both coordinates are comparable within a factor of two.
The normalized polar form 2(xx′ − cyy′)/n is integral. The equation
forces it to equal 2 for points in one quadrant, band and divisor
class, so those points coincide.

## Coefficient-independent reduction

For ax² − by² = n with a, b and n all nonzero, no coefficient size
assumption is needed. With H ≥ 1 and |x|, |y| ≤ H, `coefficient_free`
bounds the number of points by 4 max(6, 1 + floor(log₂(H³+1))) τ(j)
for some positive j ≤ 2H⁶. Taking two distinct absolute coordinate
pairs recovers a ratio of coefficients from two differences of
squares. The resulting normalized norm equation has coordinates of
size at most H³ and a nonzero right hand side of size at most 2H⁶.

## Affine equations

For Q(x,y) = ax² + bxy + cy² + dx + ey + f, let Δ = b² − 4ac,
L = cd² + ae² − bde − Δ(n − f), and A = a + bw + cw².
If Δ ≠ 0, `Equation.direction` finds w in {0,1,−1} with A ≠ 0.
The integral map in `Equation.transform` is injective and takes
Q(x,y) = n to X² − ΔY² = 4AL. The two affine counting theorems assume
L ≠ 0 and use the explicit transformed box in the indefinite case.

The [examples](../../lean/Examples/BinaryNormCountKitDemo.lean)
include a Pell equation, a translated positive definite form and an
affine bilinear equation.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
