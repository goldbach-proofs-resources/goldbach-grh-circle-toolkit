# Power-sum collision barrier

A **quantitative negative result** for additive energies of cubes and fourth powers.

## The two families

Two explicit families of triples, each with a fixed integer parameter `t >= 1`:

```
cubA t     = (4t, 6t, 9t)        cubB t     = (t, 2t, 10t)
quarticA t = (2t, 4t, 7t)        quarticB t = (3t, 6t, 6t)
```

The identities are the taxicab identity and its quartic analogue:

```
(4t)^3 + (6t)^3 + (9t)^3 = 64 + 216 + 729 = 1009 t^3
(t)^3  + (2t)^3 + (10t)^3 =  1 +   8 + 1000 = 1009 t^3

(2t)^4 + (4t)^4 + (7t)^4 = 16 + 256 + 2401 = 2673 t^4
(3t)^4 + (6t)^4 + (6t)^4 = 81 + 1296 + 1296 = 2673 t^4
```

The defects are nonzero and **linear** in `t`:

```
cubic:    linear sums  19t  and  13t          defect     6t
quartic:  square sums  69t^2 and  81t^2       defect  -12t^2
```

## What it rules out

All six coordinates of both families lie in `[1, M]` as soon as `10t <= M` (cubic)
or `7t <= M` (quartic), and the two triples are cross-disjoint: `cubA t i != cubB t j`
for all `i`, `j`. Hence

```
cubic_defect_set   : exists S, S.card = M / 10, and every h in S is a realised defect
quartic_defect_set : exists S, S.card = M / 7,  and every h in S is a realised defect
```

So the set of realised defects has size `Theta(M)`, not `O(1)`.

This is a **negative result, not an upper bound**. Its content is that a
fixed-defect slice bound -- however strong -- **cannot** be summed over few defects:
the number of defects genuinely carrying collisions is `Theta(M)`. Concretely, if a
slice bound of the shape `C M^eps |A|^3` is summed over all realised defects, the
naive total is `Theta(M^{1+eps} |A|^3)`, which exceeds the `M^{1/4+eps} |A|^3` and
`M^{1/8+eps} |A|^3` targets by `M^{3/4}` and `M^{7/8}` respectively. Whatever closes
those targets must therefore extract a **per-fibre decay**, not merely count defects.

Additionally `cubic_large_defect_set` and `quartic_large_defect_set` realise
`Theta(M)` defects that are in addition **large** in absolute value, for
`M < 1296` (cubic) and `M < 429981696` (quartic) respectively. They do not claim
anything for larger `M`.

## Caveats a caller should keep in mind

* `quarticB t = (3t, 6t, 6t)` has an **internal** repetition, so for the quartic family
  the statement is only cross-disjointness, not six pairwise distinct coordinates.
  The cubic family has no internal repetition, so there cross-disjointness does give
  six pairwise distinct coordinates.
* The `_hM` hypotheses in `cubic_defect_set` / `quartic_defect_set` are retained (and
  unused) because they are part of the original statement; dropping them would change
  the statement.
* The quartic defect range is `|defect| <= 3 M^2`, not `3 M`; the realised sets are
  `Theta(M)` in either case.

## Relation to the existing barrier kit

`PolynomialMomentBarrierKit` uses **scaled arithmetic progressions** (`scaledAP`) to
show that quadratic-form energies with too small an exponent are violated. This kit
uses a different mechanism: **explicit triples built from a taxicab identity**, giving
an exact collision for `Theta(M)` distinct defects. The two constructions do not
overlap and neither implies the other.

## Relation to `QuarticSquareMod12Kit`

`QuarticSquareMod12Kit`, an earlier contribution to this repository, contains
`rpow_eighth_lt_iff_ne_zero` with hypothesis `M < 12 ^ 8` and `12 | h`. That lemma
carries the **same `M < 12 ^ 8` threshold** as the quartic large-defect statement here
and should be reused for the quartic large-defect step rather than reproved.

For the record: `QuarticSquareMod12Kit` does **not** contain the `2 4 7 / 3 6 6`
collision family. Its content is the congruence `z ^ 4 = z ^ 2 (mod 12)` and the
resulting threshold lemma. The collision family lives here.

The small helper `lt_rpow_eighth` in this kit overlaps that threshold lemma; a later
revision should call `rpow_eighth_lt_iff_ne_zero` instead, and the two should not
diverge.

## Provenance

The statements and proofs here were developed in the contributors' private workspace
before extraction into this kit; only the module header, namespace and section titles
are new. The extraction was checked line by line: the retained region (209 non-comment
lines) is byte-identical to the original.

Apache-2.0. Prepared using DeepSeek. Contributed via the `goldbach.tech` research desk.
