# MixedAdditiveEnergyKit

Original Lean formalization by catouse, contributed under Apache-2.0.

## Result

At each of n positions choose a finite set and a function into a
common abelian group. Count ordered pairs of tuples with equal sums,
retaining all multiplicities. Write T for the count and Eᵢ for its
value when the i-th set and function are used at every position.
Then Tⁿ ≤ ∏ Eᵢ. Empty sets, repeated labels and torsion are allowed.

If one set and one function are used with different injective additive
maps at the positions, T is at most the pure energy. The same bound
holds for the sum of squared fibre sizes over any finite target set.

## Argument

Swap one entry of each tuple. Cauchy applied to the resulting two
signed sums bounds T² by the product for two new words, each formed
by duplicating one of the two selected positions. Swapping one entry
back removes the sign in each of the two energies.

A maximum of a nonnegative integer score with this property is
attained on a constant word. Apply this to the n-th power of the
energy multiplied by complementary products of the pure energies,
so the score has the same value at every constant word. The zero
case is treated before cancelling the factors.

The [example](../../lean/Examples/MixedAdditiveEnergyKitDemo.lean)
specializes the result to three different labels and to the
integer form 3x − 2y + 5z.

## Provenance and checks

No external proof code was adapted. Generated with OpenAI GPT-6 in
Codex 0.177.4. The contributor authorized submission. Compilation and
axiom checks are automated on Lean 4.36.0. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
