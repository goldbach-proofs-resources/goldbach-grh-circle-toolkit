# The Selberg Lambda squared sieve, instantiated

`Mathlib.NumberTheory.SelbergSieve` provides the abstract framework; `SelbergApp` is the
instance with the Lambda squared weight family, which is the form in which the sieve is
actually used in analytic number theory.

## What is proved

1. **The Lambda squared family.** `lambdaSquared w d = sum over l, d divides l of
   mu(l) * w l / nu(l) ^ 2`, and the zero-order condition `sum over d of mu(d) * wStar d = 1`
   for the normalised weights `wStar`.

2. **The main term is `1/G`.** For a squarefree `M` and weights `wStar` built from the
   diagonalised quadratic form,

   ```
   mainSum (lambdaSquared wStar) = 1 / G,      G = sum over l dividing M of mu(l)^2 / phi(l)
   ```

   which is the standard Selberg diagonalisation: the quadratic form is minimised by the
   weight family above and the minimum value is the reciprocal of the diagonal sum.

3. **The Euler product form.** `1 / G = product over p dividing M of (1 - 1/p)`, proved
   from the totient product formula; this is the explicit main term quoted in applications.

4. **A bound on the weights.** `|wStar d| <= 1` for a squarefree `M`, which is what turns
   the error term of the sieve into a count of the weight support.

5. **A concrete estimate.** `pi(N) <= (8/35)(N+1) + 20`, obtained by applying the
   fundamental lemma of `SelbergSieveKit` with `M = 2 * 3 * 5 * 7` and splitting the
   range at `N = 7`.

This module imports GoldbachCircleToolkit.SelbergSieveKit (already merged) and does not
restate its fundamental lemma: only the Lambda-squared layer is added here.

## Why it is reusable

Items 2 and 3 are the identities every Lambda squared sieve application needs and that
Mathlib does not provide in this form: the quadratic form diagonalisation is available in
`Mathlib.NumberTheory.SelbergSieve` only as the abstract `IsUpperMoebius` framework, not
with the explicit minimiser `wStar` and not with the evaluation `mainSum = 1/G`. Item 5 is
the local-factor input of a two dimensional (prime pair) sieve with the parity obstruction
`p = 2` handled by the hypothesis `b` coprime to `M`.

## What is not here

No asymptotic estimate: the error term is still the trivial one inherited from the weight
support, and the module does not prove a two dimensional Lambda squared bound, only the
local factor and the exact pair count. The module also does not implement the Bombieri
style smooth weights.

## Verification

Pure Mathlib. No `sorry`, no `axiom`, no `unsafe`, no `native_decide`. The axiom audit of
every declaration reports exactly `[propext, Classical.choice, Quot.sound]`.

Independently authored; not adapted from any upstream file.
