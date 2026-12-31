# CubicEnergyNegativesKit

[Source](../../lean/GoldbachCircleToolkit/CubicEnergyNegativesKit.lean) · [Worked examples](../../lean/Examples/CubicEnergyNegativesKitDemo.lean)

## What the module proves

The namespace is `GoldbachCircleToolkit.CubicEnergyNegatives`. For an integral polynomial `P` and a finite window `s : Finset ℕ`, `slice2 P s c` is the two-term additive slice of ordered pairs of ordered pairs with `P`-sum difference `c`; `slice2Off` keeps the fully cross-disjoint members (each entry on the left differs from both entries on the right). The hypothesis `hEnergy P` asks for every `δ > 0` a constant `C` with `(slice2Off P s c).card ≤ C * (s.card)^δ` uniformly over `s` and `c`.

Main results:

- `card_slice2Off_odd_shift`: for every odd `P`, centre `m ≥ 2` and offset `z`, the shifted polynomial `P(X-m) + z` has at least `(m-1)(m-2)` cross-disjoint pairs at level zero on `Icc 1 (2m-1)`. The count is quadratic in `|s| = 2m-1`.
- `exists_linear_violation`: no uniform linear bound holds along the symmetric family.
- `linear_family_c126`: the integer identity `(6s-5)^3 + (3s+2)^3 = (6s-3)^3 + (3s-6)^3 + 126`, which yields `slice2Off_X3_family`: the slice of `X^3` at `c = 126` on `Icc 1 (6K)` has at least `K - 2` elements.
- `not_hEnergy_X3`: `hEnergy (X^3)` is false (already exponent `δ = 1/2` is violated).
- `not_hEnergy_X3pC`, `not_hEnergy_X3_shift`: every constant shift and every translate `(X-m)^3 + z` fails `hEnergy`.
- `not_hEnergy_symm_cubic_uniform`, `symm_cubic_not_hEnergy_template`: no constant `C` bounds the slice linearly along the family `Q_m(X) = (X-m)^3 + a(X-m) + a`.

## Scope

The hypothesis is defined in [upstream PR #8113](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8113/files),
in `Conjectures/Goldbach/CubicEnergyNegatives.lean`.
For every fixed integral polynomial of degree at most three, pigeonhole alone
forces a level with at least a constant times `n` tuples on `Icc 1 n`.
There are at least `n(n-1)(n-2)(n-3)` eligible tuples and only `O_P(n³)`
differences. Thus the fixed-polynomial Lean counterexamples are explicit
instances of the failure for exponents below one. The quadratic bound varies
the polynomial with the window.

This is a negative-result module: it proves that the two-term slice hypothesis with a sub-polynomial exponent cannot hold for these cubics. It does not prove any positive additive-energy upper bound, nor does it say anything about the Goldbach conjecture or about exponent `1` for a fixed symmetric cubic with `a ≠ 0`. The concrete witness `((3,37),(7,33))` is stated for the shifted cube `(X-20)^3`; the equality `3^3 + 37^3 = 7^3 + 33^3` for raw cubes is false and is not claimed.

## Relation to existing toolkit modules

No code was copied or adapted from other toolkit modules. The module is pure Mathlib (imports only Mathlib modules) with a single module-specific namespace. Other toolkit cubic kits cover different objects: `CubicPairSumFiberKit` studies two-variable pair-sum fibers, `CubicMinorArcObstructionKit` pointwise exponential sums, `CubicDefectModulusKit` the mod-6 defect of equal sums of three cubes. None of them states or proves the two-term slice refutation here.

## Attribution and license

Original work by `tfdbwv565-hash`, originally drafted for an upstream Goldbach research task and submitted there as PR #8113 on 2026-12-04. That PR was closed unmerged on 2026-12-24 during the upstream repository's clean-up of standalone tool PRs. The file was then adapted to this toolkit's pure-Mathlib Tier-1 layout (namespace, header and file name changed; the toolkit revision also replaces interval cardinality wrappers with Mathlib lemmas). The upstream document is not part of this repository and remains under the upstream repository's own terms.

Generation model: DeepSeek-V4.1-Flash. Harness: Trae Code (agent). Human review at PR time: the model ran the local checks recorded in the PR description and inspected the axiom audit output; maintainer review is still pending.

Review revision: OpenAI Codex.

Released under the repository [Apache-2.0 license](../../LICENSE).
