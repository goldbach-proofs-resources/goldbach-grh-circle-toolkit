# Anchor split: conditional reduction to the deep-minor bound

Task: `L-goldbach-anchor-three-split` (open; not submitted).

## Frozen statement

For every odd prime `p >= 7` there are primes `q, r > 3` with `q + r = p + 3`.

## What this file proves

`AnchorConditional.anchor_three_split_large_of_hdeep`:

```
hDeep -> exists P, forall p >= P (odd prime), exists primes q r > 3, q + r = p + 3
```

where `hDeep` is the deep-minor real-part lower bound

```
forall eps > 0, exists N, forall n >= N, Even n ->
  -(eps * n) <= Re (deepMinor n)
```

i.e. the missing analytic input of the platform's central-mass chain.

## Chain (all kernel-checked)

| theorem | content | source |
| --- | --- | --- |
| `split_arc_integral` | `majorInt + minorInt = integral integrand` | adapted from `Conjectures.Goldbach.ArcBudgetTransfer` |
| `coeff_eq` | `integral = sum_{p<=n} wgt p * wgt(n-p)` | verified `Conjectures.Goldbach.CircleCoefficient` |
| `major_floor` | unconditional `n/144 <= Re majorInt` | verified `Conjectures.Goldbach.MajorFixed144` |
| `minor_floor` | `hDeep -> -eps n <= Re minorInt` | verified `FrontierGrhMinorFloor` + `Main`'s `LFunction_eq_zero_re` |
| `sum_le_of_no_nontrivial` | no nontrivial rep => sum <= `2 log 3 log n` | this file |
| `rep_large_of_hdeep` | `hDeep -> eventually` a rep with both primes `> 3` | this file |
| `anchor_three_split_large_of_hdeep` | `hDeep -> anchor split for large p` | this file |

Constants: major floor `n/144`; minor penalty `eps = 1/2000`, net `29n/4500`;
trivial-pair upper bound `2 log 3 log n = o(n)`; and `107/18000 < 29/4500`.

## Why this is not a solution

1. `hDeep` is assumed, not proved (it is the open central-mass input).
2. Only sufficiently large `p` are covered: the verified module thresholds are
   existential, so the finite range is not in the chain.
3. Unverified preprints claiming binary/ternary Goldbach are not used.

## Reproduce

```
cd lean
lake build Conjectures.Goldbach.MajorFixed144 Conjectures.Goldbach.FrontierGrhMinorFloor
lake env lean ../work/goldbach-lab/lean/AnchorConditional.lean
```
