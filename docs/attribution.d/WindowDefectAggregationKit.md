# Window defect aggregation

A purely combinatorial transfer lemma.  Nothing here mentions polynomials,
`Fin 3`, or `Finset Nat`: the two functionals are abstract integer-valued
functions `F G : α -> ℤ` on an arbitrary type, and the pair set is an arbitrary
`Finset (α × α)`.

## What it says

Fix a finite pair set `s` and two integer functionals `F`, `G`.  A *collision* is
a pair on which `F` agrees.  Assume each **exact defect slice**

```
{ z in s : F z.1 = F z.2  and  G z.1 - G z.2 = h }
```

has at most `B` elements, uniformly in `h`.  Then

* `window_defect_bound`: the pairs whose `G`-defect is at most `H` in absolute
  value number at most `(2 H + 1) * B`.
* `window_count_bound_of_mul_rigidity`: if in addition every collision satisfies
  `|N * (G z.1 - G z.2)| <= K * L ^ 2` with `1 <= N`, then

  ```
  N * #collisions <= (N + 2 K L ^ 2) * B
  ```

  The constant `K = 8` instance is `window_count_bound_of_linear_rigidity`,
  giving `N * #collisions <= (N + 16 L ^ 2) * B`.
* `window_count_bound_of_single_slice`: if every collision sits at one exact
  defect `h0`, then `#collisions <= B` outright.
* `window_count_bound_of_two_slice`: the same collapse when a second functional
  `G2` also agrees.

## Proof shape

`windowPairs` is exactly the `biUnion` of the exact defect slices over
`Icc (-H) H` (`windowPairs_eq_biUnion` records the equality, so the aggregation
is sharp, not lossy).  The number of slices is `2 H + 1`, which is
`Int.card_Icc`.  The nonnegativity `0 <= B` needed to pull `B` out of the sum is
derived from the hypothesis itself (`hB 0`), so no separate sign hypothesis is
required.

For the rigidity version the defect is bounded by `floor (K L^2 / N)`.  The
**floor** is essential: a ceiling would contribute one extra slice and the
conclusion would read `N + 2 K L^2 + N` instead of `N + 2 K L^2`.

## Why it is reusable

This is the shape taken by any short-window rigidity argument for an additive
equation: a fixed-defect count that is uniform in the defect, plus a rigidity
statement that squeezes the defect of every actual solution into a short range,
yields a total count bound.  Both halves are supplied by the caller as explicit
hypotheses, so the module does not commit to any particular polynomial, support
set, or analytic estimate.

`[DecidableEq α]` is required for the four theorems in `section Aggregation`
(`window_defect_bound`, `windowPairs_eq_biUnion`, `window_count_bound_of_mul_rigidity`,
`window_count_bound_of_linear_rigidity`), because those form a `Finset.biUnion` over
the defects.  Every other statement -- including both collapse theorems -- is stated
for a bare `α`.

The constant `8` is not arbitrary.  It is the short-window rigidity constant from
`|N * (sum x - sum y)| <= 8 * L ^ 2`, proved for two triples in `[N, N + L]` whose
cubic values agree (`ShortWindowCollisionRigidityKit.cubic_short_window_linear_defect`).
The generic `K` version is provided so that a caller with a different rigidity constant
can still feed it in; `K = 8` is the specialization that the cubic window produces, and
`16 = 2 * 8` in the conclusion is exactly `2 * K`.

The statements and proofs here were developed in the contributors' private workspace
before extraction into this kit; only the module header and namespace are new.

Apache-2.0.  Prepared using DeepSeek.  Contributed via the `goldbach.tech`
research desk.
