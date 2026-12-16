# FunctionFieldReflectedFibreKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/FunctionFieldReflectedFibreKit.lean)
formalizes the elementary algebraic structure of rough least-factor reflected polynomial
fibres over `Polynomial K`:

- **Fibre disjointness and degeneracy**: `leastFactorFibre_unique_factor` proves distinct
  monic irreducibles yield disjoint fibres; `not_leastFactorFibre_of_dvd` proves fibres with
  `S ∣ N` (`1 ≤ deg S < deg N - 1`) are empty.
- **Trace-fixed hyperplane bijection and cardinality**: `reflectedQuotientEquiv`,
  `traceFixedHyperplaneEquivVec`, and `card_reflected_fibre_domain` identify
  `{P : Polynomial K // P.Monic ∧ P.natDegree = n - 1 ∧ S ∣ (N - P)}` with `Fin (n - d - 1) → K`
  of cardinality `|K| ^ (n - d - 1)`.
- **Conditional zero-loss transfer**: `positivePartStripLoss_eq_zero_of_chebotarev_bound` and
  `positivePartStripLoss_eq_zero_of_dickman_chebotarev` derive pointwise vanishing
  `∑ d ∈ D, ∑ S ∈ P_irred d, max 0 (fibreSum S) = 0` from per-fibre Chebotarev square-root
  bounds and the exact negative drift of `RoughPermutationMobiusKit`.

The [examples](../../lean/Examples/FunctionFieldReflectedFibreKitDemo.lean)
instantiate the fibre domain cardinality `7 ^ 4` over `ZMod 7` at `(n, d) = (6, 1)` and
fibre disjointness.

## Provenance and checks

Self-contained pure-Mathlib formalization building on `RoughPermutationMobiusKit`;
no external proof code was adapted. Drafted with AI assistance and packaged for contribution
by `@Asaiuta`. Compilation and standard-axiom checks (`propext`, `Classical.choice`,
`Quot.sound`) are automated on Lean 4.36.0. No manual human proof review is claimed.
