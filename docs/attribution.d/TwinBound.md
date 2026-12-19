# Twin primes: an explicit counting bound

The pair `(n, n + 2)` is admissible with respect to the three smallest odd primes exactly
when neither `n` nor `n + 2` is divisible by `3`, `5` or `7`. That condition is invariant
under `n -> n + 105`, so it is a property of `n % 105`, and a direct evaluation shows that
15 of the 105 classes qualify. Splitting `[10, N]` by residue class modulo 105 therefore
costs at most `N / 105 + 1` elements per admissible class, which gives

```
#{n <= N : n and n + 2 are both prime} <= N / 7 + 15.
```

## What is proved

1. **Modular reduction.** For `p` dividing `105`, `p` divides `n % 105 + c` exactly when
   `p` divides `n + c`, so `twinOk` only depends on `n % 105`.

2. **The admissible count.** Exactly 15 residues modulo 105 survive, obtained by kernel
   evaluation of a 105 element filter.

3. **The fibre bound.** In one residue class, `n -> n / 105` is injective on `[10, N]`,
   so the class has at most `N / 105 + 1` elements.

4. **The transfer.** Every twin prime pair with `n >= 10` is admissible, so the count of
   genuine pairs is at most the count of admissible values.

## What is not claimed

The first bound uses only `3`, `5` and `7`; the second adds `11` and `13`, which raises the
modulus to `15015` and lowers the constant from `1 / 7 = 0.1428...` to
`1485 / 15015 = 9/91 = 0.0989...`. Every further prime pair `p, p + 2` multiplies the
class count by `p - 2` and the modulus by `p`, so the constant can be pushed down
mechanically as far as the compiling `decide` evaluation allows; the limit
`prod (1 - 2/p) = 2 * prod (1 - 1/(p-1)^2)` (the twin prime constant) is never reached
with finitely many primes. Neither bound is a Selberg main term for the twin prime
problem, and no lower bound is claimed here.

## Verification

Pure Mathlib. No `sorry`, no `axiom`, no `unsafe`, no `native_decide`. The axiom audit of
every declaration reports `[propext, Classical.choice, Quot.sound]`, except `twinOk_mod`,
which needs only `[propext]`.

Independently authored; not adapted from any upstream file.
