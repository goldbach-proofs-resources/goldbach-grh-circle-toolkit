# Attribution Shard: `CosQuarticBoundKit`

## Component paths

- `lean/GoldbachCircleToolkit/CosQuarticBoundKit.lean` — the kit, module
  `GoldbachCircleToolkit.CosQuarticBoundKit`, namespace `GoldbachCircleToolkit.CosQuarticBound`,
  111 lines / 5,820 B, six declarations.
- `lean/Examples/CosQuarticBoundKitDemo.lean` — worked example, module
  `Examples.CosQuarticBoundKitDemo`, namespace `GoldbachCircleToolkitExamples`, 60 lines / 2,601 B,
  seven named theorems.
- `docs/catalog.d/CosQuarticBoundKit.json` — catalog shard (`import` equals the module name,
  `imports` equals the single direct import `Mathlib`).
- This file.

## Nature and licence

Independently authored by @Dr-HeartBeat; Apache-2.0; Mathlib only.

The module is new code written against `Mathlib`; no proof body, docstring or comment was carried
over from another project, so nothing is labelled as adapted and no upstream byte hash is claimed.
The Apache-2.0 notice and the author line are kept in the module header, and the only dependency is
the single `import Mathlib`.

## Content

For real `x` the kit proves, in `GoldbachCircleToolkit.CosQuarticBound`:

- `cos_le_one_sub_sq_div_two_add_pow_four_div` : `0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`.
  This is the main theorem and holds on the whole nonnegative half-line, not only on a bounded
  interval.
- `abs_cos_sub_one_sub_sq_div_two_le` : `0 ≤ x → |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24`.
  The upper side is the main theorem; the lower side is Mathlib's
  `Real.one_sub_sq_div_two_le_cos`. This is the two-sided quartic remainder, and it is the form a
  consumer wants when it replaces `Real.cos` by its quadratic Taylor polynomial and must control the
  error.
- `cos_le_one_sub_eleven_div_twenty_four_mul_sq` : `0 ≤ x → x ≤ 1 → Real.cos x ≤ 1 - 11 * x ^ 2 / 24`.
  Absorbing `x ^ 4 ≤ x ^ 2` produces a pure quadratic majorant; equivalently
  `1 - Real.cos x ≥ 11 * x ^ 2 / 24` on `[0, 1]`, the direction in which a minor-arc or kernel
  estimate consumes a lower bound for `1 - cos`. The constant `11 / 24` is exactly what the quartic
  bound yields on that interval (`1 / 2 - 1 / 24`), and it is attained as a limit only at `x = 1`.
- `one_le_quartic_poly_of_four_le`, `cos_le_quartic_of_le_four`, `cos_le_quartic_of_four_le` :
  the two case lemmas behind the main theorem, kept public because they are the reusable halves
  (`4 ≤ x` and `x ≤ 4`).

The statement is true, including at the boundary cases: at `x = 0` both sides equal `1`; the
polynomial `1 - x ^ 2 / 2 + x ^ 4 / 24` has minimum `-1 / 2` at `x ^ 2 = 6`, while
`Real.cos (Real.sqrt 6) ≈ -0.7702 > -0.5`, so the strict inequality holds throughout; for large `x`
the right-hand side grows like `x ^ 4 / 24` and the left-hand side stays in `[-1, 1]`.

## Sources and duplicate check

- Duplicate check in this repository: word-boundary searches for `cos_le_one_sub_sq_div_two_add_pow_four_div`,
  `abs_cos_sub_one_sub_sq_div_two_le`, `cos_le_quartic_of_le_four` and
  `cos_le_one_sub_eleven_div_twenty_four_mul_sq` return zero hits outside the two new files, and no
  module in `lean/` states any quartic cosine bound (searches for `x ^ 4 / 24` next to `Real.cos`
  return nothing). `Real.cos_bound` is referenced by no module of this repository.
- Mathlib comparison: the nearest statements are `Real.one_sub_sq_div_two_le_cos`
  (`Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean:125`), the opposite quadratic
  inequality, and `Real.cos_bound` (`Mathlib/Analysis/Complex/Trigonometric.lean:875`), the two-sided
  quartic remainder with constant `5 / 96` restricted to `|x| ≤ 1`. Since `5 / 96 > 1 / 24`, the
  present bound is strictly stronger on `|x| ≤ 1` and it also covers `x > 1`, so it is not derivable
  from `Real.cos_bound`. Concretely, `Real.cos_bound` at `x = 1` gives only `Real.cos 1 ≤ 53 / 96`,
  which cannot certify `Real.cos 1 ≤ 13 / 24`.
- Literature: the inequality is the classical Taylor estimate `cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24`
  for `x ≥ 0` (alternating series with a decreasing term), used in elementary analytic number theory
  whenever a cosine is replaced by a quadratic polynomial. No specific paper is cited because no
  step of the proof depends on one.

## Relation to nearest results

- `Real.one_sub_sq_div_two_le_cos` — `Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean:125`,
  `lemma one_sub_sq_div_two_le_cos : 1 - x ^ 2 / 2 ≤ Real.cos x`. It is the lower half of the
  two-sided form and is used as such by `abs_cos_sub_one_sub_sq_div_two_le`; it says nothing about
  `x ^ 4`.
- `Real.cos_bound` — `Mathlib/Analysis/Complex/Trigonometric.lean:875`,
  `theorem cos_bound {x : ℝ} (hx : |x| ≤ 1) : |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 * (5 / 96)`,
  with the complex analogue `Complex.cos_bound` at `:547`. The constant and the restriction on `x`
  are both weaker than the present kit; this is the declaration the new two-sided form supersedes
  on the nonnegative half-line.
- `Real.sin_ge_sub_cube` — `Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean:165`,
  `theorem sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x`, strict form
  `sin_gt_sub_cube` at `:151`. This is the only analytic input: it is applied at `x / 2` and squared.
- `Real.cos_two_mul_eq_one_sub` — `Mathlib/Analysis/Complex/Trigonometric.lean:700`,
  `theorem cos_two_mul_eq_one_sub : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2`. It converts the
  squared sine bound into a bound for `Real.cos x`.
- `Real.cos_le_one` — `Mathlib/Analysis/Complex/Trigonometric.lean:685`, `theorem cos_le_one : cos x ≤ 1`,
  used to close the range `4 ≤ x` where the polynomial already exceeds `1`.
- In-repository neighbours: the closest existing shapes are the lower bounds for `1 - Real.cos` at
  `lean/GoldbachCircleToolkit/DyadicShiftOperatorSpectralInverseKit.lean:53` and `:79`
  (`8 * t ^ 2 ≤ 1 - Real.cos (2 * Real.pi * t)`), the double-angle identity
  `lean/GoldbachCircleToolkit/FejerSpectralEnvelopeKit.lean:113`
  (`1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2`), and the plain fallback
  `lean/GoldbachCircleToolkit/MontgomeryCoreKit.lean:682` (`Real.cos_le_one u`). None of them
  states a quartic bound, and no current declaration imports this kit; the module is a reusable
  primitive for that family of estimates rather than a refactor of an existing one.

## Generation, verification and review statement

Generated model: `deepseek/deepseek-v4.1-flash`. Harness: DeepSeek Harness. Reviewer scope: every
statement, namespace, import and static-safety constraint was checked by hand, then re-checked by
the toolchain described below.

- Toolchain: Lean 4.36.0 at `J:\goldbach\toolchain\lean-4.36.0\lean-4.36.0-windows\bin`; Mathlib
  oleans from the lake project at `J:\goldbach\work\goldbach-proofs\lean`; build artifacts written
  outside the repository, to `J:\goldbach\work\cos-build`.
- Kit build: `lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 -R <worktree>/lean -o <build>/GoldbachCircleToolkit/CosQuarticBoundKit.olean <source>`
  — exit code 0, no bytes on stdout or stderr.
- Demo build: same command shape with `-o <build>/Examples/CosQuarticBoundKitDemo.olean` — exit
  code 0, no bytes on stdout or stderr.
- Axiom audit, run outside the repository against the built oleans with `#print axioms` for all six
  kit declarations and all seven demo theorems: every one depends on exactly
  `[propext, Classical.choice, Quot.sound]`.
- Source hygiene, checked on the shipped bytes: UTF-8 without BOM, LF line endings, no tab
  characters, no double quote anywhere in the Lean files, no `sorry`, `axiom`, `opaque`, `unsafe`,
  `native_decide`, `bv_decide`, `notation` or `attribute`.
- Repository gates: `python .github/scripts/main_guard.py`,
  `python scripts/check_tool_catalog.py` and `python scripts/check_links.py` all exit 0 with this
  shard in the tree.
