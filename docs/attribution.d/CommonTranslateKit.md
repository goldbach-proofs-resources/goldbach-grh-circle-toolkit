# CommonTranslateKit

Original Lean formalization by catouse, contributed under Apache-2.0.

Let D be a finite subset of an abelian group. For each translation t,
choose W with both W and W + t contained in D. The set `adaptive D W j`
is a subset C of W missing at most j elements. It depends only on D, W
and j. There are two bounds.

* `joint_weight` sums j sqrt(|C − C| |W|³) over any finite set of
  translations, with separate W and j for each t. The sum is at most
  sqrt(32) |D|⁴.
* `simultaneous` removes at most k translations. On every remaining
  translation all admissible W and all j simultaneously satisfy
  |C − C| |W|³ j² (k + 1)² ≤ 32 |D|⁸.

For each pair in W, charge the reciprocal of the multiplicity of
its difference in D. Translating both endpoints produces a new
representation of that difference, so the total charge never
exceeds |D|². The construction keeps a point if at least three
quarters of its differences have multiplicity above a threshold
determined by the charge. Two retained points have at least |W|/2
common neighbours. Subtraction then bounds the number of distinct
differences of retained points.

The [example](../../lean/Examples/CommonTranslateKitDemo.lean) keeps
at least half of any W of size at least two with a common exceptional
set chosen before W.

## Repeated points

`Repeated.uniform_retention` supplies a second selection when every W
has at least j points and j is positive. If |D| ≤ n, each selected
subset C satisfies |C − C| ≤ 4096 (n/j)^8 |C|. For each point the
number of translations on which it is lost is at most j/2. All of
these bounds hold for a single family of selected subsets.

For a fixed point x, count the translations that also contain y.
There are at most as many as representations of x − y in D − D.
Summing this for unpopular differences bounds the number of losses
at x. A separate global count allows the selection to ignore translates
with too many unpopular pairs.

## Provenance and checks

No external proof code was adapted. The module uses only Mathlib.
Generated with OpenAI GPT-6 in Codex 0.177.4. The contributor authorized
submission. Compilation and axiom checks are automated on Lean 4.36.0.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
No manual proof review is claimed.
