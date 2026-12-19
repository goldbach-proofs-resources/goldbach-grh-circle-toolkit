# Two-variable additive fibres of an integral cubic

For an integral cubic `P = a X^3 + b X^2 + c X + d` with `a != 0` and every `eps > 0`
there is `K`, depending only on `P` and `eps`, such that for all `M >= 2` and all `W : Z`

```
#{ (x, y) in [1, M]^2 : P x + P y = W }  <=  K * M ^ eps.
```

## How it is proved

Put `u = 3 a x + b`, `v = 3 a y + b`, `lam = 9 a c - 3 b^2`, `mu = 2 b^3 - 9 a b c + 27 a^2 d`.
Expanding gives `27 a^2 P x = u^3 + lam u + mu`, so `P x + P y = W` is equivalent to

```
(u + v) (u^2 - u v + v^2 + lam) = 27 a^2 W - 2 mu =: D.
```

If `D != 0` then `s = u + v` must be a signed divisor of `D`, and for fixed `s` the product
`u v` is determined, so `u, v` are the roots of one quadratic: at most two ordered pairs per
divisor.  Hence the fibre has at most `4 * tau(|D|)` elements.  Whenever the fibre is
nonempty the integer `D` is bounded by `K_P * M^3`, and the divisor sub-power bound turns
`tau(|D|)` into `O_{P, eps}(M^eps)`.

If `D = 0` then necessarily `u + v = 0` or `u^2 - u v + v^2 + lam = 0`.  The first branch
forces `3 a (x + y) + 2 b = 0`, hence `x + y <= 2 |b|`: a constant number of solutions.  The
second branch gives `u^2 + v^2 <= 2 |lam|` because `u^2 - u v + v^2 >= (u^2 + v^2) / 2`,
again a constant number of pairs.  Both degenerate branches are absorbed into the constant.

## Relation to `CubicLayerDivisorKit`

That kit bounds the *three-variable* layer fibre, which fixes both `x_1 + x_2` and the value
of `P`.  The fibre here fixes only the value of `P x + P y`, so there is no `x_1 + x_2`
invariant to exploit and the divisor argument has to run through the depressed-cubic
factorisation instead of a root bound in the second coordinate.  The divisor sub-power bound
`CubicLayerDivisor.divisor_card_rpow` is reused; the fibre count is new.

## Exact divisor form

`card_le_four_mul_divisors` states the intermediate result with no `eps`:
`#U <= 4 * (|D|).divisors.card` whenever every element of `U` satisfies
`(u + v) * cubicQuad lam u v = D`.  This is the sharp form of the counting step and can be
used with any divisor bound, not only the sub-power one.

Apache-2.0. Prepared using DeepSeek. Contributed via the `goldbach.tech` research desk.