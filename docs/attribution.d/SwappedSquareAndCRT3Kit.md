# SwappedSquareAndCRT3Kit

Original Lean formalization by `@Asaiuta`, contributed under Apache-2.0.

## Scope

The [module](../../lean/GoldbachCircleToolkit/SwappedSquareAndCRT3Kit.lean)
provides finite exponential-sum identities and 3-term CRT reciprocity:

- **Weighted AM-GM separation**: `am_gm_factorized_bound` bounds
  `‖∑ i, W i * (Φ₁ i * Φ₂ i)‖` by the average of the weighted `ℓ²` norms of
  `Φ₁` and `Φ₂`.
- **Swapped-square factorization and diagonal/off-diagonal split**:
  `swapped_square_factorization`, `swapped_square_factorization_re`, and
  `swapped_square_diag_offdiag_split` swap the outer product-weighted sum over
  `(j₁, j₂)` with the inner exponential sum over `a`, separating the exact
  diagonal main term `(∑ a, ‖c a‖²) * (∑ j, w j)²` from the off-diagonal sum.
- **3-term CRT reciprocity**: `three_term_reciprocity_mod_one` and
  `three_term_reciprocity_rat` prove exact divisibility by `a * m₁ * m₂` in `ℤ`
  and the equivalent `mod 1` rational identity
  `u₁ / m₁ + u₂ / m₂ + u₃ / a - 1 / (a * m₁ * m₂) ∈ ℤ` for pairwise coprime
  positive integers `a, m₁, m₂`.

The [examples](../../lean/Examples/SwappedSquareAndCRT3KitDemo.lean)
instantiate `three_term_reciprocity_rat` at `(a, m₁, m₂) = (2, 3, 5)` and
`am_gm_factorized_bound` on `Fin 2`.

## Provenance and checks

Self-contained pure-Mathlib formalization; no external proof code was adapted.
Drafted with AI assistance and packaged for contribution by `@Asaiuta`.
Compilation and standard-axiom checks (`propext`, `Classical.choice`, `Quot.sound`)
are automated on Lean 4.36.0. No manual human proof review is claimed.
