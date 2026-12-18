# WeightedTrimmingKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Statement

For a finite family of sets C(i) with nonnegative weights w(i),
put

    load(s) = sum over i with s in C(i) of w(i) / |C(i)|.

Empty sets contribute nothing. For any nonnegative threshold H,
let A contain all points of load greater than H. The set of these
points has cardinality at most the total weight divided by H
when H is positive (`heavy_card`).

Fix any deletion V of size at most Q and choose a subfamily I.
For i in I write d(i) for the size of C(i) after deleting V and
n(i) for the number of points restored if only V intersected
with A is deleted. If D > 0, L ≥ 0 and for each i in I

    D ≤ d(i),    |C(i)| ≤ L d(i),

then `recover` gives, for every natural number k,

    D^k sum over i in I of w(i) (n(i)/d(i))^(k+1) ≤ L Q^(k+1) H.

The list is chosen before V, Q, I and k. Sets outside I do not
need a lower bound on their surviving size. The more general
`moment` also allows arbitrary tested subsets and denominators.

## Proof and examples

Double count the contributions to the load on any test set.
For the first power of n/d, charge each restored point at most
L times its share of the original weight. Bound each remaining
factor by Q/D and use the threshold on points outside A. This
argument retains the sum of their actual loads in `moment`.

The [examples](../../lean/Examples/WeightedTrimmingKitDemo.lean)
use a prescribed list size and derive a quadratic estimate when
all sets in the selected subfamily start with at least 2Q points.

## Removing the largest loads

If A contains the q largest scores of a nonnegative function on G,
the sum of powers n+1 on the remainder obeys

    (n+1)^(n+1) q^n sum of remaining powers ≤ n^n (sum of all scores)^(n+1).

The proof bounds q times each surviving score by the removed sum,
then optimizes the split between removed and remaining mass. The
constant is attained for equal scores with n times as many removed
points as retained ones. A weighted form allows ties to be split.
The final example applies the fourth-power case to the point loads.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.178.0-alpha.5. The contributor authorized submission.
Compilation and axiom checks are automated on Lean 4.36.0. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
