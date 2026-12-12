# PolynomialCoordinateListKit

Original formalization contributed by catouse under Apache-2.0.

The mathematical argument follows the leading coefficient induction in the
Schwartz–Zippel lemma. Mathlib's
[SchwartzZippel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean)
by Bolton Bailey, Yaël Dillies and Andrew Yang proves probability bounds on
product sets. This module uses Mathlib's coefficient, support and root lemmas
to construct a cover before choosing a finite sample.

* `exists_support_lists` chooses a single exponent vector in the support.
  Each list depends only on the suffix of the input after its coordinate.
  A specialization with zero leading coefficient is handled by a later list.
* `card_le_sum_projections` counts an arbitrary finite subset of the zero set
  by charging each point to a fibre of a coordinate projection.

The [examples](../../lean/Examples/PolynomialCoordinateListKitDemo.lean)
give a nonvanishing criterion on irregular samples and exceptional ordinates
for plane curves.

## Verification and tools

The only direct dependency is Mathlib. The module and examples were compiled
with Lean 4.36.0. Their axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`.

Generated with OpenAI GPT-6 in Codex 0.177.1. Compilation and axiom checks
were automated. Human authorization covered submission of the reusable
lemmas. No manual proof review is claimed.
