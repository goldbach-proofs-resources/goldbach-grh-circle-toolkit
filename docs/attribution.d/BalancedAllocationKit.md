# BalancedAllocationKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Setting and conclusions

Let S be finite, r a normalized monotone submodular real rank on
subsets of S, and w a positive weight at each element. An allocation
is feasible if it is nonnegative on S and its sum on each subset U
is at most r(U).

The theorem `balance` constructs a feasible vector x with total
r(S) that saturates every strict lower level set of x / w.
For every real a simultaneously it maximizes

    sum over i in S of min(x(i), a w(i)).

Its strict lower level set at a is the least minimizer, under
inclusion, of r(U) + a w(S \\ U), where w denotes additive weight.
The theorem `Balanced.unique` characterizes x on S by simultaneous
optimality. The proof contracts a minimum density subset and
combines the tight sets of the two pieces.

## Retention games

In the fractional game the test chooses coordinates in [0,1] with
weighted sum at least b. Its payoff to the allocator is the scalar
product with the allocation. For each b between 0 and w(S),
`Balanced.saddle` gives a minimizing test that keeps low ratios
first and a common fraction of ties. Applied to x, all other
admissible tests pay at least as much. Applied to any feasible
allocation, this test pays at most its value against x.

With unit weights and integer m between 0 and the size of S,
`Balanced.fixed_card` uses the uniform distribution on a nonempty
family of m-element subsets. Every such subset minimizes the sum
of x over all subsets of size at least m. The average for any
other feasible vector is bounded by the average for x. The proof
counts how often each tied element occurs.

The [examples](../../lean/Examples/BalancedAllocationKitDemo.lean)
use union sizes to represent capacities in a shared resource pool.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
