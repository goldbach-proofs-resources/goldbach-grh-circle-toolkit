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

### Per-character input already on `main`: `nonprincipal_line_lower`

`lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean:320-322` states, for a **fixed**
non-principal character `χ` mod `q` and `1 ≤ σ`, `0 ≤ T`:

    ∃ c > 0, ∀ t : ℝ, |t| ≤ T → c ≤ ‖DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * I)‖

Its constant is the minimum of `‖χ.LFunction ·‖` over the compact segment `Set.Icc (-T) T`
(`:329-334`), and `χ` is fixed by the statement, so the constant is allowed to depend on `χ` (and
on `q`). Specialising `σ = 1`, `T = 0` turns the conclusion into `c ≤ ‖χ.LFunction 1‖` — because
`((1 : ℝ) : ℂ) + (0 : ℂ) * Complex.I = 1`, and `|t| ≤ 0` forces `t = 0`. In that precise sense the
**per-character content of the present kit at `s = 1` is already available on `main`**, and the
analytic input is the same on both sides: non-vanishing at `s = 1`
(`Mathlib/NumberTheory/LSeries/Nonvanishing.lean:412`). This module claims no new analytic input.

### What the present kit adds: the quantifier order

- `exists_pos_le_norm_LFunction_one` (`LFunctionOneUniformLowerKit.lean:38-39`) moves `∀ χ` inside
  the existential: one `c` for **all** non-principal `χ` mod `q`. Instantiating `:320` produces a
  possibly different `c_χ` for each character, so this declaration is not an instance of that
  theorem; it needs a finite minimum over `DirichletCharacter ℂ q` (`Finset.exists_min_image`,
  `:42-48`), plus separate handling of the empty case `q = 1`, where no non-principal character
  exists and `c = 1` is returned (`:49-50`).
- `exists_uniform_lower_bound` (`:87-89`) then takes a second finite minimum, over the moduli
  `q ≤ N` (`:95-110`), giving one `c` for the whole finite family
  `{(q, χ) : q ≤ N, χ ≠ 1}`; `N = 0` is vacuous (`:91-93`). This is the point of the kit: a
  circle-method argument that ranges over finitely many moduli needs a constant that does not move
  with them. In `lean/GoldbachCircleToolkit/` the only declarations asserting an existential
  positive constant followed by a universal quantifier over a point or contour are `:322`, `:342`
  and `:372` of the same file (`:372` prefixes an existential width `δ`), and all three fix one
  character, so there is no existing declaration to specialise for the cross-modulus form.

Honest limit: this is a packaging theorem. The mathematical content is non-vanishing at `s = 1`
plus two finite minima; the contribution is the uniform quantifier form (including the degenerate
`q = 1` and `N = 0` cases), not a new estimate.

### Other neighbours

- `DirichletLRightHalfPlaneKit.lean:417 real_character_LFunction_pos_of_one_le` gives pointwise
  positivity of `LFunction χ σ` for a single real character at each `σ ≥ 1`. The present kit
  quantifies over all non-principal characters of all moduli `q ≤ N` at once, produces one constant,
  and needs no real-character hypothesis.
- `DirichletLRealNonvanishingKit.lean` treats non-vanishing for the concrete conductors 4, 7, 8 and
  16 (`LFunction_ne_zero_mod8_even` at line 520, `no_real_zero_for_real_primitive_mod_4_7_8_16` at
  line 579). The present kit is not a non-vanishing statement for specific conductors but a
  cross-modulus quantitative bound, and it covers complex characters as well.

## Reusable declarations

- `GoldbachCircleToolkit.LFunctionOneUniformLower.exists_pos_le_norm_LFunction_one` — the
  fixed-modulus interface, for arguments that work with a single `q`.
- `GoldbachCircleToolkit.LFunctionOneUniformLower.exists_uniform_lower_bound` — the cross-modulus
  statement; the intended entry point for arguments that range over `q ≤ N` (for instance
  major-arc estimates in a circle-method argument) and need one constant independent of both `q`
  and `χ`.
