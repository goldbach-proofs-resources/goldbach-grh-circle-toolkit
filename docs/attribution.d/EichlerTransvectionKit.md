# EichlerTransvectionKit

Copyright (c) 2026 JHFYZ. All rights reserved.
Released under the [Apache License 2.0](../../LICENSE).

## Scope

This [module](../../lean/GoldbachCircleToolkit/EichlerTransvectionKit.lean) works with any quadratic form on a module over a commutative ring. It uses the polar form B obtained by subtracting Q(x) and Q(y) from Q(x+y). No nondegeneracy assumption or inverse of two is needed.

For an isotropic vector u and a parameter v perpendicular to u, the map sends x to

```text
x + B(u,x) v − (B(v,x) + Q(v) B(u,x)) u.
```

The theorem `preserves` proves that the value of Q stays fixed. By `compose`, composition with a common axis adds the two parameters, so negating a parameter gives the inverse. The construction `isometry` packages both directions as a Mathlib isometric equivalence. The theorem `add_axis` allows the parameter to vary by any multiple of u.

The [worked example](../../lean/Examples/EichlerTransvectionKitDemo.lean) sends x to y when they have equal quadratic values and both pair to one with u. Taking v = y − x gives a single transformation fixing u.

## Sources and review

JHFYZ contributed an original formalization of the classical Eichler transvection formula. Mathlib supplies quadratic forms, polar identities and linear equivalences. No third-party source was copied. The module adds no axioms.

The contributor authorized publication of these general results. Generated with `gpt-6.3-astra` in Codex `0.180.0-alpha.5.1`. The pull request records automated checks. No line-by-line human review is claimed.
