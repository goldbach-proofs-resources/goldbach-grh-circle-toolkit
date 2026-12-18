# DivisorAtomOrthogonalityKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/DivisorAtomOrthogonalityKit.lean)
combines four finite combinatorial orthogonality and detector-envelope tools:

- **3-bit Boolean cube alternating functional**: `alt_ignoresOne`, `alt_shell`,
  and `alt_selector` show that any function (or finite linear combination)
  independent of at least one Boolean coordinate is annihilated by `alt`, while
  a signed parity selector achieves at least `4 * t`.
- **5-point signed divisor atom**: `small_divisor`, `atom_hit`, `atom_shell`,
  and `atom_selector` show that for primes `a < b < c` with `Q < a * b` and
  replacement primes `p, r, t, z > Q`, the five-point functional annihilates
  every divisibility indicator `hit d` with `0 < d ≤ Q`.
- **Möbius threshold-jump complement and prefix reversal**: `jump_complement`,
  `signed_prefix`, and `prefix_le_cutoff` record the exact complementarity of
  strict/non-strict divisor threshold sums of `μ(e)` and exchange the order of
  summation for weighted prefix sums.
- **Order-blind 2-color detector minimax optimality**: `least_hit_upper`,
  `mixed_cost_optimal`, `band_collision`, and `sum_le_of_least_hit_upper` prove
  a pointwise upper envelope with mixed-color penalty `1 / 2`, establish that
  `1 / 2` is minimax optimal, and provide a quadratic pair-charge bound for
  multi-factor bands.

The [examples](../../lean/Examples/DivisorAtomOrthogonalityKitDemo.lean)
demonstrate `atom_hit` at `(a, b, c, Q) = (5, 7, 11, 30)`, `mixed_cost_optimal`,
and `alt_ignoresOne`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
