# CrtKloostermanPhaseKit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/CrtKloostermanPhaseKit.lean)
provides exact CRT phase factorizations over `GoldbachCircleToolkit.NormalisedExpKit`:

- **General CRT phase splitting**: `crt_phase_split_int`, `crt_phase_split_rat`, and
  `e_crt_phase_split` split `e (h * b₀ / (p * q))` into `e (h * r_p * u_p / p) * e (h * r_q * u_q / q)`
  for coprime positive `p, q`.
- **Kloosterman-fraction phase factorization**: `crt_kloosterman_phase_split_rat` and
  `e_crt_kloosterman_phase_split` specialize to simultaneous invertible linear congruences
  `s * b₀ ≡ N [MOD p]` and `s' * b₀ ≡ N [MOD q]`.
- **Short-interval hit uniqueness**: `crt_unique_hit_in_short_interval` shows that at most
  one `b ∈ [1, B]` with `B < p * q` satisfies both congruences.

The [examples](../../lean/Examples/CrtKloostermanPhaseKitDemo.lean)
instantiate `e_crt_kloosterman_phase_split` and `crt_unique_hit_in_short_interval`
at `(p, q) = (5, 7)` and `(s, s') = (2, 3)`.

## Provenance and checks

Self-contained pure-Mathlib formalization building on `GoldbachCircleToolkit.NormalisedExpKit`;
no external proof code was adapted. Drafted with AI assistance and packaged for contribution
by `@Asaiuta`. Compilation and standard-axiom checks (`propext`, `Classical.choice`,
`Quot.sound`) are automated on Lean 4.36.0. No manual human proof review is claimed.
