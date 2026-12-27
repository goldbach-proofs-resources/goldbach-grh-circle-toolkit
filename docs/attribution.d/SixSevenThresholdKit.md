# SixSevenThresholdKit

[Module](../../lean/GoldbachCircleToolkit/SixSevenThresholdKit.lean) · [Peak-to-pattern example](../../lean/Examples/SixSevenThresholdKitDemo.lean) · [Catalog](../catalog.d/SixSevenThresholdKit.json)

## A local obstruction to a large peak

Take a permutation `s` of a finite set, a label `g(i)` in {0, 1, 2} at
each site, and a nonnegative real function `u` satisfying

```text
(3 − g(i)) u(i) + u(i)² ≤ u(s⁻¹(i)) + u(s(i)).
```

Call a site *full* if its label is 2. Assume that both neighbours of
each full site have label 0. If no starting point has seven full readings
at iterates 0, 2, 4, 6, 8, 10, 12 of `s`, then `six_bound` gives
`u(i) ≤ 999/4000 < 1/4` everywhere. Runs are read cyclically: a repeated
visit counts again on a short cycle. The bound does not require `u ≤ 1`.

The [example](../../lean/Examples/SixSevenThresholdKitDemo.lean) **does not assume isolation**.
A reading of at least 1/4 forces a full site with a positive neighbour
or a seven-reading run. The run need not start at the measured site.

## What the example on fifteen sites proves

`seven_attained` gives a particular cyclic field with labels
`202020202020200`. Its full sites are isolated, it has a stride-two run of
seven but none of eight, and some equilibrium in the unit box has value
strictly above 1/4 at site 6 (numbering from zero). Thus **excluding only
runs of eight is insufficient**. This is not a claim that every field
containing a run of seven admits such a peak, or that 999/4000 is optimal.

The certificate in `seven_integer_certificate` clears the denominator of a
rational subsolution. Its value at site 6 is exactly 1/4. The positive
residual, at least 31/1,000,000, makes the equilibrium inequality there
strict relative to that starting value.

## Reusable comparison principles

- `subsolution_le_supersolution` compares a nonnegative subsolution with a
  strictly positive supersolution using their maximum ratio. It requires a
  finite permutation and natural labels, but not isolation or a bound on
  the labels.
- `equilibrium_above` takes an arbitrary pair of neighbour maps and real
  labels in [0, 2]. A subsolution in [0, 1] is dominated by an equilibrium
  in the same box. The proof uses a monotone damped update and its greatest
  fixed point; it needs neither a finite index set nor inverse neighbours.

## Attribution

Copyright (c) 2026 YueNing0327. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from the discrete comparison and equilibrium sections of
YueNing0327's own [earlier public research note and formalization](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11775).
This module contains only the abstract recurrence, estimates and finite
witness. No other contributor's code or upstream task dependencies are
used. It makes no claim of mathematical priority and introduces no new
axioms. Permitted standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

This adaptation and example used GPT-6 via OpenAI Codex Desktop
(`codex-cli 0.180.0`). The earlier draft's exact model version is unconfirmed.
No independent line-by-line human review is claimed.
