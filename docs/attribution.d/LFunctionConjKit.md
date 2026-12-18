# LFunctionConjKit

## Summary

For a Dirichlet character `χ` with real values (`∀ a, (χ a).im = 0`) and `χ ≠ 1`, the `L`-function
satisfies

```
χ.LFunction (conj s) = conj (χ.LFunction s)
```

for **every** `s : ℂ`. The proof runs the identity principle: termwise on `1 < re s`, where
`χ.LFunction` agrees with the absolute-convergent Dirichlet series `LSeries (χ ·) s`, conjugation is
pushed through the sum and through `n ^ s` using `conj (χ n) = χ n`; then the two holomorphic
functions are compared on the connected set `ℂ` by analytic uniqueness.

The corollary `im_LFunction_ofReal_eq_zero` reads: for every real `x`,
`(χ.LFunction (x : ℂ)).im = 0`. The point of this statement is that it covers the strip
`0 < x < 1`, where the naive `LSeries` is the junk value `0` (`LSeries` is zero whenever it is not
summable, and it is summable exactly when `1 < s.re`), so the result genuinely says something about
the analytically continued `LFunction` and not about the series.

The reality hypothesis in the main theorem is not removable, and the branch `χ = 1` is not covered:
`LFunction 1 = riemannZeta` has a pole at `s = 1`, so the holomorphy hypothesis fails exactly there.

## Independent authorship

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.

Written from scratch against Mathlib; no declaration, statement or proof was copied from another
toolkit. The overall proof architecture deliberately mirrors the canonical Mathlib proof of
`riemannZeta_conj`, which is the established way to prove conjugation symmetry of a Dirichlet series
by analytic continuation. A declaration-by-declaration axiom audit performed locally on that build
found every public declaration below to depend on exactly
`[propext, Classical.choice, Quot.sound]`.

## Mathlib lemmas used

Each entry gives the file and the line where the declaration starts, as read in the Mathlib
checkout used for the build.

* `DirichletCharacter.LFunction_eq_LSeries` --
  `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:74`,
  `lemma LFunction_eq_LSeries (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < re s) :
  LFunction χ s = LSeries (χ ·) s`. Identifies the analytically continued function with the
  Dirichlet series on the half-plane of absolute convergence.
* `DirichletCharacter.differentiable_LFunction` --
  `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:96`,
  `lemma differentiable_LFunction {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
  Differentiable ℂ (LFunction χ)`. This is where nontriviality enters: it is the only reason the
  identity principle can be applied on all of `ℂ`.
* `DifferentiableOn.analyticOnNhd` -- `Mathlib/Analysis/Complex/CauchyIntegral.lean:729`,
  `theorem _root_.DifferentiableOn.analyticOnNhd {s : Set ℂ} {f : ℂ → E}
  (hd : DifferentiableOn ℂ f s) (hs : IsOpen s) : AnalyticOnNhd ℂ f s`. Converts
  differentiability on the open set `Set.univ` into analyticity, as required by the uniqueness
  lemma.
* `differentiableAt_conj_conj_iff` -- `Mathlib/Analysis/Calculus/Deriv/Star.lean:122`
  (the `@[simp]` attribute is on `:122`, the lemma itself on `:123`),
  `lemma differentiableAt_conj_conj_iff {f : 𝕜 → 𝕜} :
  DifferentiableAt 𝕜 (conj ∘ f ∘ conj) x ↔ DifferentiableAt 𝕜 f (conj x)`. Supplies
  holomorphy of `fun z => conj (χ.LFunction (conj z))` from holomorphy of `χ.LFunction`.
* `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` --
  `Mathlib/Analysis/Analytic/Uniqueness.lean:224`,
  `theorem eqOn_of_preconnected_of_eventuallyEq {f g : E → F} {U : Set E}
  (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) (hU : IsPreconnected U) {z₀ : E}
  (h₀ : z₀ ∈ U) (hfg : f =ᶠ[𝓝 z₀] g) : EqOn f g U`. The identity principle itself.
* `Complex.conj_tsum` -- `Mathlib/Analysis/Complex/Basic.lean:584`,
  `theorem conj_tsum (f : α → ℂ) : conj (∑'[L] a, f a) = ∑'[L] a, conj (f a)`. Pushes
  conjugation through the Dirichlet series.
* `LSeries.term_of_ne_zero` -- `Mathlib/NumberTheory/LSeries/Basic.lean:91` (the `@[simp]`
  attribute is on `:91`, the lemma on `:92`),
  `lemma term_of_ne_zero {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℂ) (s : ℂ) : term f s n = f n / n ^ s`.
  Unfolds a single summand so that `map_div₀` and `conj_cpow` apply.
* `Complex.conj_cpow` -- `Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean:261`,
  `theorem conj_cpow (x : ℂ) (n : ℂ) (hx : x.arg ≠ π) : conj x ^ n = conj (x ^ conj n)`.
  Used in the `←` direction, with `x := (n : ℂ)` and `n := z`, to turn `conj (n ^ conj z)` into
  `conj n ^ z = n ^ z` for a natural `n`.
* `Complex.natCast_arg` -- `Mathlib/Analysis/SpecialFunctions/Complex/Arg.lean:248`,
  `lemma natCast_arg {n : ℕ} : arg n = 0`. Discharges the side condition of `conj_cpow` for a
  natural base.
* `Complex.conj_natCast` -- `Mathlib/Basic/Complex/Basic.lean:481`,
  `theorem conj_natCast (n : ℕ) : conj (n : ℂ) = n`. Collapses the conjugated base.
* `Complex.conj_re` -- `Mathlib/Basic/Complex/Basic.lean:466`,
  `theorem conj_re (z : ℂ) : (conj z).re = z.re`. Transfers the convergence hypothesis
  `1 < re s` to `1 < re (conj s)`.
* `Complex.conj_eq_iff_im` -- `Mathlib/Basic/Complex/Basic.lean:495`,
  `theorem conj_eq_iff_im {z : ℂ} : conj z = z ↔ z.im = 0`. Turns the reality hypothesis
  `∀ a, (χ a).im = 0` into the termwise identity `conj (χ n) = χ n`; it is also used in the
  corollary.
* `Complex.conj_ofReal` -- `Mathlib/Basic/Complex/Basic.lean:474`,
  `theorem conj_ofReal (r : ℝ) : conj (r : ℂ) = r`. Removes the conjugation at a real argument in
  the corollary and in the demo.

## Relation to nearest kits

**Community repository, `DirichletLRightHalfPlaneKit.lean:417`
`real_character_LFunction_pos_of_one_le`.** That lemma proves, for real non-principal `χ` and real
`σ` with `1 ≤ σ`, the conjunction `(χ.LFunction σ).im = 0 ∧ 0 < (χ.LFunction σ).re`. Its `im = 0`
half is obtained from absolute convergence: it proves the statement for `1 < x` by pulling `im`
through the summable series (`Complex.im_tsum`, with `Real.summable_nat_rpow_inv`), and then
extends to `x = 1` by a `Tendsto`/continuity argument, because `1` is the boundary of the
half-plane of convergence but not a pole of `LFunction`. The `im = 0` machinery occupies lines
422-459 of that file, 38 lines, inside a 104-line lemma whose remainder proves positivity by an
intermediate-value argument on `[1, 3]`.

This kit differs in both directions:

* **Domain.** `im_LFunction_ofReal_eq_zero` holds for *every* real `x`, including `0 < x < 1`,
  where `LSeries` is not summable and returns the junk value `0`. The proof never touches the
  series outside `1 < re s`: it continues the identity analytically, so the strip comes for free.
* **Conclusion.** This kit gives no positivity and no lower bound: `im = 0` is all it asserts.
  Conversely the community lemma gives `im = 0` only on `σ ≥ 1`, but adds `0 < re` there.

So the two are complementary rather than one subsuming the other. Concretely, the community lemma's
38 lines at `DirichletLRightHalfPlaneKit.lean:422-459` could be replaced by a one-line application
of `im_LFunction_ofReal_eq_zero` (specialised with `1 ≤ x`), but the kits already merged in this
repository were not modified; this observation is recorded only here, in this attribution file.

**Mathlib, `riemannZeta_conj` (`Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean:459`).** Same proof
pattern, different object. `riemannZeta_conj` states `riemannZeta (conj s) = conj (riemannZeta s)`
by the same identity-principle argument, but it has to work on the punctured plane `{1}ᶜ`, because
`riemannZeta` has a pole at `1`; it supplies connectedness of `{1}ᶜ` via
`isConnected_compl_singleton_of_one_lt_rank` and does a removable-singularity step. Here
`χ.LFunction` is entire for `χ ≠ 1`, so the domain is `Set.univ` and connectedness is
`isPreconnected_univ`: no puncture, no removable singularity. On the other hand `riemannZeta_conj`
needs no reality hypothesis, because the coefficients of `ζ` are all `1` and hence real; for a
general character the termwise step would read `conj (χ n) = χ n`, which is false for non-real
`χ`, so the hypothesis `∀ a, (χ a).im = 0` has to be carried explicitly. The principal-character
branch `χ = 1` is not covered here for exactly the reason it is not covered by
`differentiable_LFunction`: the pole at `s = 1`.

## Reusable declarations

Inside the section, `variable {q : ℕ} [NeZero q]` is declared once; the three declarations read
exactly:

```lean
theorem LFunction_conj (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hχ_real : ∀ a, (χ a).im = 0) (s : ℂ) :
    χ.LFunction (conj s) = conj (χ.LFunction s)

theorem im_LFunction_ofReal_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hχ_real : ∀ a, (χ a).im = 0) (x : ℝ) : (χ.LFunction (x : ℂ)).im = 0

@[simp]
theorem LFunction_conj_apply (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hχ_real : ∀ a, (χ a).im = 0) (s : ℂ) :
    conj (χ.LFunction s) = χ.LFunction (conj s)
```

All three live in `GoldbachCircleToolkit.LFunctionConj` and use dot notation for `LFunction`.
`LFunction_conj_apply` is the `simp`-friendly orientation of the main theorem, so
`simp` can rewrite a conjugated `L`-value into an `L`-value at the conjugated argument. A consumer
that has already established the reality of a character (for instance by a parity or quadratic
character argument) can obtain realness of its `L`-function at any real point, in particular in the
critical strip, from `im_LFunction_ofReal_eq_zero` alone.
