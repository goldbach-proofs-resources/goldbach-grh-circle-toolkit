# AffineDivisorMassKit

[Module](../../lean/GoldbachCircleToolkit/AffineDivisorMassKit.lean) ·
[Worked applications](../../lean/Examples/AffineDivisorMassKitDemo.lean) ·
[Catalog entry](../catalog.d/AffineDivisorMassKit.json)

## Purpose and interface

This module pays the complete finite cost of divisor-supported sums along
an affine progression. For natural endpoints L and U, it counts
L < q ≤ U with A q congruent to B modulo a positive d. Write H = U - L
and g = gcd(d,A). The reusable integer budget is zero when g does not
divide B, and otherwise is min(H, floor(H / (d/g)) + 1).
Every rounding contribution remains in the budget. Empty intervals have
zero cost, and nonunit slopes use the reduced spacing d/g.

The weighted interfaces accept any normed additive commutative group,
including real or complex coefficients. Coefficients may depend jointly
on q and d: only their nonzero support and the bound norm(F(q,d)) ≤ w(d)
are required. A worked application keeps an arbitrary joint selector and
a cutoff d ≤ cut(q) inside the summand. No coefficient factorization is
required. When d is coprime to B, the unit-target corollary recovers
spacing d without assuming the slope is a unit in advance.

## When this improves a bound

Use this for truncated divisor convolutions, Type-I decompositions, sieve
incidences, and endpoint strips. Apply it to the actual interval rather
than a prefix ending at U, and retain the gcd obstruction before taking
a harmonic majorant. For example, A=1, B=7, d=37 on (100,120] has budget
1; replacing that interval by the prefix (0,120] gives budget 4.

The nonunit example A=6, B=8, d=10 on (100,120] has four solutions.
Using spacing d instead of d/g would give the false upper bound 3; the
proved budget uses spacing 5 and gives the valid upper bound 5.
This is an absolute counting and norm tool. It supplies no signed
cancellation estimate and assumes positive moduli in its affine bounds.

## Provenance and license

Original formalization prepared for GitHub user hongwei-2026 with
OpenAI gpt-6.1-sol and Warp/Oz assistance. Licensed under Apache-2.0,
consistent with the repository. No third-party proof file is adapted.

The mathematical inputs are elementary finite residue-class counting and
Mathlib's existing modular-arithmetic theorems, particularly
Nat.ModEq.cancel_left_div_gcd, Nat.ModEq.of_dvd, and
Nat.ModEq.sub_right. See the pinned
[Mathlib modular-arithmetic source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/ModEq.lean).
The implementation imports only Mathlib and does not depend on upstream
Goldbach task modules or conditional analytic assumptions.
