# Layered collision transfer

A finite-combinatorial transfer lemma for collision counts, proved by Cauch--Schwarz.

## What it says

Let `X` be a finite type, `wg : X -> L` a first weight and `sg : X -> T` a second
weight.  Suppose every layer `i` of `wg` carries at most `Ssup` distinct values of
`sg`:

```
#{ t : T | exists x, wg x = i and sg x = t }  <=  Ssup     for every i
```

Then the square of the total number of points is at most `#layers * Ssup` times the
**slice energy**, that is, the sum of the squared multiplicities of the fibres
`{ x | wg x = i and sg x = t }` over all pairs `(i, t)`.

`layer_reduction` restates this in counting form with an explicit energy upper bound
`Jb`, and `layer_reduction_clean` is the sharpest form: both the layer family and
the value family are taken as images of `univ`, so no index-cardinality factor appears
in the conclusion and no nonemptiness hypothesis is needed.  Its conclusion carries the
factor `Ssup - 1` rather than `Ssup`: the counted set already demands `G p.1 != G p.2`,
so the diagonal of every layer is excluded, and a layer carrying `k` distinct second
weights contributes `T_w^2 - J_w <= (k - 1) * J_w` instead of `k * J_w`.

## Proof shape

The points whose fibre is nonempty form a finite index set `A`.  Summing the fibre
multiplicities over `A` gives the total count, and Cauchy--Schwarz in the form
`(sum f)^2 <= #support * sum f^2` on `A` gives the claim once `#A` is bounded.  Layer
by layer, projecting a point of `A` to its second coordinate is injective into a set
of at most `Ssup` values, so `#A <= #layers * Ssup`.

The factor `#layers` is an honest feature of the argument, not a defect: the
Cauchy--Schwarz step yields the squared bound `N^2 <= #layers * Ssup * J`, and in any
reduction where the layer family is fixed that factor is absorbed into the constant.

`layer_reduction` turns that squared bound into the counting bound
`N <= sqrt(#layers * Ssup * Jb)` by `Real.le_sqrt_of_sq_le`.  This is strictly stronger
than the linear consequence `N <= #layers * Ssup * Jb`, and the linear consequence is in
fact vacuous: every fibre multiplicity `r` is a natural number, so `r <= r^2`, and
summing gives `N = sum r <= sum r^2 = J <= Jb` with no Cauchy--Schwarz step at all.
Taking the square root is what makes the argument do work.

## Why it is reusable

The pattern -- *a uniform bound on the number of second-weight values per layer, plus
an energy bound on the slice fibres, gives a bound on the collision count* -- occurs
whenever a collision count is stratified by an additive invariant.  The caller
supplies the layer bound and the energy bound as explicit hypotheses, so the module
does not commit to any particular arithmetic object.  It complements the single-function
layer-cake identities in `FiniteLayerCakeKit`: that kit relates a sum to the level
sets of one function, whereas this one relates a **collision count** to the squared
fibres of a **pair** of functions.

Apache-2.0.  Prepared using DeepSeek.  Contributed via the `goldbach.tech` research desk.