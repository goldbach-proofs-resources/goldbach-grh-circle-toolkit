# An explicit Goldbach representation bound

This module assembles the two dimensional sieve of `PairSieve` into a counting
bound for Goldbach representations of **odd** integers.

## What is proved

1. **The reduction.** For odd `n`, every representation `n = u + (n - u)` with
   both summands prime has `u > z` or `n - u > z` once `z` is small, so the
   divisor-bookkeeping sieve over `oddPrimesProd z = prod over odd p <= z of p`
   loses at most `2(z+1)` pairs.

2. **The explicit bound.**

   ```
   #{u <= n : u prime, n - u prime} <= n * prod over odd p <= z of (1 - 2/p)
                                          + tau(oddPrimesProd z)^2 + 2(z+1)
   ```

   valid for coprime `n` (i.e. `n` not divisible by any odd `p <= z`).

3. **The local densities.** `card_filter_not_dvd_of_dvd` and
   `card_filter_not_dvd_of_not_dvd` compute the number of residues modulo `p`
   that avoid `0` and `n` (or only avoid `0`), and `pairCountZ_prod_primeFactors`
   multiplies them by a strong induction using the CRT, giving

   ```
   pairCountZ M b = prod over p dividing M of (if p divides b then p - 1 else p - 2)
   ```

## Scope

The constant is far from the conjectured one: it is not optimised, uses only the
primes `3, 5, 7` in the worked examples, and the right hand side is only useful
once `z` is tuned against `n`.  This is a toolkit building block, not a proof of
the Goldbach conjecture.
