# The two dimensional Selberg sieve

`Mathlib.NumberTheory.SelbergSieve` and the merged `SelbergSieveKit` give the one
dimensional fundamental lemma.  This module is the two dimensional companion,
which is the form used for Goldbach-type counting problems: the sieve variable
runs over pairs `(u, n - u)` and the local factor at a prime `p` is `1 - 2/p`
instead of `1 - 1/p`.

## What is proved

1. **The pair local factor.** `pairSiftedSum n M` is the sifted sum over the
   pairs of multiples of the divisors of `M`, and

   ```
   pairSiftedSum n M = n * prod over p dividing M of (1 - 2/p) + pairError n M
   ```

   for squarefree `M` coprime to `n`; the main term is explicit.

2. **The error term.** `|pairError n M| <= tau(M)^2`, i.e. the square of the
   divisor count, which is the standard two dimensional error.

3. **Two sided bounds.** `pair_sift_bound` and `pair_sift_lower` turn the
   identity into explicit upper and lower bounds for `pairSiftedSum`.

4. **The CRT count.** `card_pair_count_le_real` and `card_pair_count_ge_real`
   bound the number of `u` in `{0, ..., n}` with `u = 0 mod d` and `u = n mod e`
   by `n/(de)` up to one unit, and `card_pair_count_eq_zero_of_not_coprime` shows
   the count vanishes on non-coprime pairs.

## Scope

The elementary local model is fully formalised; the analytic input (an estimate
for the actual prime pair count against this model) is *not* part of this module,
and no Goldbach-type unconditional statement is claimed here.
