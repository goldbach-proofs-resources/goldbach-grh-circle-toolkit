# LFunctionOneUniformLowerKit

## Summary

`lean/GoldbachCircleToolkit/LFunctionOneUniformLowerKit.lean` proves that for every `N` there is a
single positive real `c` such that `c ≤ ‖χ.LFunction 1‖` for every modulus `q ≤ N` and every
non-principal Dirichlet character `χ` mod `q`:

    (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q ≤ N → χ ≠ 1 → c ≤ ‖χ.LFunction 1‖

The two public declarations are the fixed-modulus form `exists_pos_le_norm_LFunction_one` and the
cross-modulus form `exists_uniform_lower_bound`.

Method: at a fixed modulus, `DirichletCharacter ℂ q` is a finite type, and
`DirichletCharacter.LFunction_apply_one_ne_zero` makes each non-principal `‖χ.LFunction 1‖`
positive, so `Finset.exists_min_image` produces a positive minimum over the non-principal
characters. Uniformity across moduli is then a finite minimum of these per-modulus constants over
the indices `q - 1` with `q ≤ N`; the case `N = 0` is vacuous. Because `DirichletCharacter.LFunction`
requires a `NeZero q` instance, the per-modulus constant is defined as a total function on `ℕ` with
a junk value at `q = 0` and extracted with `Classical.choose`.

## Independent authorship

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.

## Mathlib lemmas used

- `DirichletCharacter.LFunction` (definition; the completed / Hurwitz-zeta expression, which agrees
  with `LSeries` only for `1 < re s`) —
  `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:60`
- `DirichletCharacter.LFunction_apply_one_ne_zero` (`LFunction χ 1 ≠ 0` for `χ ≠ 1`) —
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:412`
- `DirichletCharacter.fintype` (`Fintype (DirichletCharacter R n)`, unconditional in `n`) —
  `Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:29`
- `Finset.exists_min_image` (the `@[to_dual]` dual of `Finset.exists_max_image`) —
  `Mathlib/Data/Finset/Max.lean:385-386`
- `Finset.min'_mem` (dual of `max'_mem`) — `Mathlib/Data/Finset/Max.lean:139-140`
- `Finset.min'_le` (dual of the membership form `le_max'`, i.e. `x ∈ s → s.min' H ≤ x`) —
  `Mathlib/Data/Finset/Max.lean:143-144`
- Support lemmas: `norm_pos_iff` (`0 < ‖a‖ ↔ a ≠ 0`), `NeZero.ne`, `Finset.mem_filter`,
  `Finset.mem_image`, `Nat.le_zero`, `Nat.one_le_iff_ne_zero`, `Nat.sub_add_cancel`.

Declaration-by-declaration axiom audit performed locally on that build: `#print axioms` reports
`[propext, Classical.choice, Quot.sound]` for both public declarations, with no `sorryAx`.

## Relation to nearest kits

- `DirichletLRightHalfPlaneKit.lean:417 real_character_LFunction_pos_of_one_le` gives pointwise
  positivity of `LFunction χ σ` for a single real character at each `σ ≥ 1`. The present kit
  quantifies over all non-principal characters of all moduli `q ≤ N` at once, produces one constant,
  and needs no real-character hypothesis.
- `DirichletLRightHalfPlaneKit.lean:320 nonprincipal_line_lower` bounds one character on a vertical
  segment `|t| ≤ T`, with a constant that depends on the character and on `T`. The present kit is
  uniform both in the character and in the modulus, but only at the single point `s = 1`.
- `DirichletLRealNonvanishingKit.lean` treats non-vanishing for the concrete conductors 4, 7, 8 and
  16 (`LFunction_ne_zero_mod8_even` at line 520, `no_real_zero_for_real_primitive_mod_4_7_8_16` at
  line 579). The present kit is not a non-vanishing statement for specific conductors but a
  cross-modulus quantitative bound, and it covers complex characters as well.

The distinguishing feature is therefore uniformity across moduli, not pointwise non-vanishing.

## Reusable declarations

- `GoldbachCircleToolkit.LFunctionOneUniformLower.exists_pos_le_norm_LFunction_one` — the
  fixed-modulus interface, for arguments that work with a single `q`.
- `GoldbachCircleToolkit.LFunctionOneUniformLower.exists_uniform_lower_bound` — the cross-modulus
  statement; the intended entry point for arguments that range over `q ≤ N` (for instance
  major-arc estimates in a circle-method argument) and need one constant independent of both `q`
  and `χ`.
