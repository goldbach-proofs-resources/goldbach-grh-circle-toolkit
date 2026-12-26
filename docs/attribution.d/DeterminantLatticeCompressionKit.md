# DeterminantLatticeCompressionKit

This contribution formalizes the classical shear and division of the congruence
lattice consisting of integer points with N dividing y - c*x. The inverse map
is (u,v) to (u,c*u+N*v). A Bezout identity at a pivot constructs a common slope
for a family whose determinants with the pivot are divisible by N.

The finite sum interfaces retain an arbitrary function of both points, including
asymmetric selectors and coupled complex coefficients. The primitivity
equivalence explicitly requires the first coordinate to be coprime to N.
The inverse and finite reindexing interfaces require N to be nonzero and allow
either sign.

The transformed support remains part of every identity. A rectangular window
may become a skew strip. No equidistribution, spectral decay, prime correlation
estimate, or closure of an open Goldbach task is asserted.

The mathematics is elementary and is not claimed as a new discovery. This Lean
formalization was authored for the toolkit by GitHub contributor hongwei-2026
with OpenAI gpt-6.1-sol assistance, using Mathlib's integer arithmetic, coprime
and finite sum APIs. No external Lean proof source was copied or adapted.
The contribution is distributed under the repository's Apache-2.0 license.

Worked uses, including a joint asymmetric selector and a counterexample when
the modulus coprimality condition is omitted, are in
[DeterminantLatticeCompressionKitDemo.lean](../../lean/Examples/DeterminantLatticeCompressionKitDemo.lean).
