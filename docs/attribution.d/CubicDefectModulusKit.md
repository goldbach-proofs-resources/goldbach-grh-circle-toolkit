# Cubic defect modulus

Equal sums of three cubes force the linear defect into `6 ℤ`, and `6` is the largest modulus
with this property; the bound is attained by `(1, 2, 10)` against `(4, 6, 9)`.

## What it says

Write the defect of two triples of integers as `(a + b + c) - (x + y + z)`.  The module has
three layers, plus the sharpness witness and two practical forms.

The pointwise congruence:

```
six_dvd_cube_sub_self  :  (6 : ℤ) ∣ x ^ 3 - x        for every x : ℤ
```

The maximality of the modulus, which is where the kit gets its name:

```
dvd_cube_sub_self_iff  :  (∀ x : ℤ, q ∣ x ^ 3 - x) ↔ q ∣ 6
```

So the moduli that divide every `x ^ 3 - x` are exactly the divisors of `6`, namely
`±1, ±2, ±3, ±6`; no larger modulus is universal.  The reverse implication is the
congruence above together with transitivity of divisibility.

The defect theorem, first for a general modulus `q ∣ 6` and then at `q = 6`:

```
dvd_defect_of_dvd_six  :  q ∣ 6 →
                          a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 →
                          q ∣ (a + b + c) - (x + y + z)
six_dvd_defect         :  a ^ 3 + b ^ 3 + c ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 →
                          (6 : ℤ) ∣ (a + b + c) - (x + y + z)
```

Sharpness (`1 ^ 3 + 2 ^ 3 + 10 ^ 3 = 4 ^ 3 + 6 ^ 3 + 9 ^ 3 = 1009`, defect `-6`):

```
defect_six_attained    :  1 ^ 3 + 2 ^ 3 + 10 ^ 3 = 4 ^ 3 + 6 ^ 3 + 9 ^ 3 ∧
                          (1 + 2 + 10 : ℤ) - (4 + 6 + 9) = -6
```

The practical forms used by a counting argument:

```
eq_cubes_defect_mem_six  :  ∃ k : ℤ, (a + b + c) - (x + y + z) = 6 * k
no_six_multiple_in_band  :  1 ≤ H → 2 * H ≤ 6 → H ≤ 6 * k → 6 * k < 2 * H → False
```

The last one says that a half-open band `[H, 2H)` with `1 ≤ H` and `2H ≤ 6` contains no
multiple of `6`: a nonzero multiple has absolute value at least `6`, while the band lies in
`(0, 6]` and excludes its right endpoint.  For a support size `M` with `1 ≤ M ≤ 81` the
number `H = M ^ (1 / 4)` satisfies both hypotheses, so `[M ^ (1 / 4), 2 * M ^ (1 / 4))` is
an empty band for defects.  Consequently a collision count that restricts its defect to
such a band is empty, and any nonempty defect-restricted count must allow larger defects.

## Proof shape

`six_dvd_cube_sub_self` casts to `ZMod 6`.  There the assertion `y ^ 3 = y` is a statement
about six residue classes, so it is a finite check: `decide` proves `∀ y : ZMod 6, y ^ 3 = y`
outright, and `ZMod.intCast_zmod_eq_zero_iff_dvd` transports
`((x ^ 3 - x : ℤ) : ZMod 6) = 0` back to `6 ∣ x ^ 3 - x`.  No case distinction on `x` is
written out by hand, and no arithmetic input beyond `6 = 2 * 3` is used.

For the defect theorem, put

```
D = (a ^ 3 + b ^ 3 + c ^ 3) - (x ^ 3 + y ^ 3 + z ^ 3)
E = ((a ^ 3 - a) + (b ^ 3 - b) + (c ^ 3 - c)) - ((x ^ 3 - x) + (y ^ 3 - y) + (z ^ 3 - z)).
```

The identity `(a + b + c) - (x + y + z) = D - E` holds by `ring`.  The hypothesis makes `D`
zero, and `E` is a difference of two sums of three pointwise multiples of `q`, each supplied
by `six_dvd_cube_sub_self` and `q ∣ 6`.  Hence `q` divides the defect.  The proof of the
general modulus never uses `q = 6` itself, only `q ∣ 6`, and `six_dvd_defect` is the
one-line corollary.

`defect_six_attained` is a closed computation, discharged by `decide`.  The two practical
forms are a direct `∃`-restatement of the divisibility (the `Dvd` instance for `ℤ` is
literally `∃ k, … = a * k`) and a linear-arithmetic contradiction discharged by `omega`.

## Why 6 is maximal

The whole maximality statement is the forward implication of `dvd_cube_sub_self_iff`, and it
is a single evaluation.  If `q` divides `x ^ 3 - x` for **every** integer `x`, then it
divides it at `x = 2`, where

```
2 ^ 3 - 2 = 6.
```

Hence `q ∣ 6`.  There is nothing to estimate and no case analysis: the polynomial
`x ^ 3 - x` vanishes at `0`, `1` and `-1`, and its first nonzero value, at `x = 2`, is a
multiple of every universal modulus.  Since that value is `6`, the universal moduli are
exactly the divisors of `6`, and for a nonzero modulus "largest" means `|q| ≤ 6`.

Sharpness closes the loop.  The triples `(1, 2, 10)` and `(4, 6, 9)` have equal cube sums,
`1009`, but index sums `13` and `19`, so the defect is `-6`.  Thus the defect set is
nonempty already at `k = -1`, and no modulus larger than `6` can divide every defect.  The
pair is also an instance of the general theorem, which is why the demo file uses it to run
`six_dvd_defect` end to end.

## Why it is reusable

The pattern *pointwise power congruence ⇒ the defect lattice of an equal-power-sum pair is
a fixed divisor lattice ⇒ small defect bands are empty* transfers to any exponent for which
`q ∣ x ^ n - x` holds for all `x`, and the divisor `q` is then pins down by evaluating at a
single point.  The kit exposes the three pieces separately, so a caller can use the
congruence alone, the maximality alone, the defect theorem at any admissible modulus, or
the empty-band form without the rest.

Relation to the existing toolkit modules.  This module states the **general** proposition.
`PowerSumCollisionBarrierKit` uses `6 ∣ defect` only inside its particular one-parameter
family: its `cub_lin_int` records the defect `6 * t` of `(4t, 6t, 9t)` against
`(t, 2t, 10t)`, and `cubic_large_defect_set` only compares those defects with
`M ^ (1 / 4)`; no statement there covers arbitrary triples or the universal modulus.
`QuarticSquareMod12Kit` is the quartic companion: it proves `z ^ 4 ≡ z ^ 2 [ZMOD 12]` with
the same `ZMod` reduction and the three-term square-sum corollary, but it does not state
that `12` is maximal; that extra layer is what this kit adds, and the quartic analogue of
`dvd_cube_sub_self_iff` is not in the repository.  `PolynomialSquareCongruenceKit` works in
a different regime, controlling sums modulo `q ^ 2` under an invertible-derivative
hypothesis, whereas the modulus `6` here is forced by equal sums alone with no coprimality
assumption.  The cubic-layer kits (`CubicLayerDivisorKit`, `CubicDiffLayerFiberKit`,
`CubicPairSumFiberKit`) count fibres of an integral cubic on a fixed layer; none of them
states the modulus `6` property of the linear defect, so the defect lattice can be supplied
by this kit without duplicating anything.

## Axiom audit

Every declaration is checked with `#print axioms`; all footprints are subsets of the
standard three `[propext, Classical.choice, Quot.sound]`, so there is no external axiom:

```
six_dvd_cube_sub_self    : [propext, Classical.choice, Quot.sound]
dvd_cube_sub_self_iff    : [propext, Classical.choice, Quot.sound]
dvd_defect_of_dvd_six    : [propext, Classical.choice, Quot.sound]
six_dvd_defect           : [propext, Classical.choice, Quot.sound]
defect_six_attained      : [propext]
eq_cubes_defect_mem_six  : [propext, Classical.choice, Quot.sound]
no_six_multiple_in_band  : [propext, Quot.sound]
```

The six demo declarations in `lean/Examples/CubicDefectModulusKitDemo.lean` have the same
footprint (subsets of the standard three).  The module imports `Mathlib` only, contains no
`sorry` and defines no axiom.

Apache-2.0.  Prepared using DeepSeek.  Contributed via the `goldbach.tech` research desk.
