# QuadraticOffsetCollisionKit

[Module](../../lean/GoldbachCircleToolkit/QuadraticOffsetCollisionKit.lean) · [Rounded readings demo](../../lean/Examples/QuadraticOffsetCollisionKitDemo.lean) · [Catalog](../catalog.d/QuadraticOffsetCollisionKit.json)

## Which pairs does it count?

Let `S` be any finite set of natural pairs `(m,d)` with `M < m ≤ 2M` and
`0 ≤ d ≤ H`, where `M > 0`. The count is of **ordered pairs in S × S** whose
values differ by at most the window width, including the diagonal. It is
not a count of distinct values. The sample need not be a full rectangle.

* For values `C(m) + d²`, use `collision_cap` with a natural width. Above
  `M`, the real centres must satisfy `|C(m) − C(n)| ≥ M |m − n|`.
  It takes the smaller of a divisor bound and a binning bound.
  The divisor bound uses `fixed_gap_card`: for a fixed nonzero signed
  square difference, the sum of the two offsets determines both offsets
  and divides the absolute difference. Equal offsets are counted separately.
* For values `X(m,d) = 2m² + u(m) + a + σd² + v(m,d)`, use
  `moving_norm_bound` with natural width and perturbation radius.
  Fix one sign `σ = ±1` and a real constant `a`. Assume `|u(m)| ≤ M`
  for every natural `m` and `|v(m,d)| ≤ D` on the sample.
  The enlarged width is `V + 2D` because both endpoints can move.
  Neither of these two bounds requires a restriction on `H` relative to `M`.

## Short offsets and a real width

With `H⁴ ≤ M³`, `real_window_bound` gives the following for real radii
`D, V ≥ 0` under the same perturbation hypotheses:

```text
#{(p,q) in S × S : |X(p) − X(q)| ≤ V}
    ≤ |S| + 20 (T + 1) floor(sqrt(M³)) (ceil(V + 2D) + 1).
```

Here `T = tauMax H` is the maximum divisor count up to and including `H²`;
the divisor set of zero is empty by Mathlib convention. The natural ceiling
is applied **once**, not separately to the two errors. For example, the demo
counts equal readings accurate to within 1/2 of `2m² − d²`: taking `V = 0`
and `D = 1/2` gives an enlarged width of 1.

For unperturbed `2m² ± d²` and natural width `V`, `unequal_norm_scale`
excludes **all** equal-value pairs, not just identical points. Its bound
`40 (T + 1) floor(sqrt(M³)) V` vanishes at zero width. All estimates are
finite upper bounds; they do not assert the existence of prime pairs.

## Attribution

Copyright (c) 2026 YueNing0327. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from YueNing0327's own earlier formalization of finite quadratic-offset
counts. The worked example is new to this contribution. No third-party source
files or upstream task dependencies are used. This is a reusable formalization,
not a priority claim. It introduces no new axioms; the permitted standard
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The private interval count `card_radius` is an independent short proof via
Mathlib's `Int.card_Icc`; [`E4IntegralCollision.card_Icc_neg`](../../lean/GoldbachCircleToolkit/E4IntegralCollisionKit.lean#L412)
already gives the same result, and its source was not used.

This adaptation and the example used GPT-6 via OpenAI Codex. The earlier
draft's exact model version is unconfirmed.
