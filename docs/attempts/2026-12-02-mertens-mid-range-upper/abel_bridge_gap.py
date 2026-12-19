#!/usr/bin/env python3
"""Quantitative negative result: the verified Abel bridge cannot deliver
`L-goldbach-mertens-mid-range-upper`.

Task statement (frozen, platform `movan.tech/goldbach`):

    let M0 := eulerMascheroniConstant + sum'_p (log (1 - 1/p) + 1/p)
    forall x, exp 10 < x -> x <= 10^12 ->
        sum_{p < ceil x, p prime} 1/p <= log (log x) + M0 + 2 / (sqrt x * log x)

The verified community module `Conjectures.Goldbach.MertensAbelBridge` reduces
any such statement to a theta error envelope E on an interval [x0, x]:

    |sum_{x0 < p <= x} 1/p - (loglog x - loglog x0)|
      <= E x / (x log x) + E x0 / (x0 log x0)
         + integral_{x0}^{x} E t * (log t + 1) / (t^2 * (log t)^2) dt

This is a numerical comparison of interval and tail error budgets for
selected inputs. The endpoint at x must also be included in the tail bound.
Uses only the Python standard library. No rigorous quadrature is claimed.
"""

from __future__ import annotations

import math


def budget(x: float) -> float:
    """Target envelope 2 / (sqrt x * log x) of the task statement."""
    return 2.0 / (math.sqrt(x) * math.log(x))


def _integral_sqrt_weight(x0: float, x: float) -> float:
    """Integrate after t = x0 * exp(2u), with a decaying dimensionless kernel."""
    stop = min(45.0, 0.5 * math.log(x / x0))
    n = 4096
    h = stop / n
    log_x0 = math.log(x0)

    def term(i: int) -> float:
        u = i * h
        v = log_x0 + 2 * u
        return math.exp(-u) * (v + 1) / (v * v)

    # Composite Simpson rule. The omitted tail after u=45 is exponentially small.
    total = term(0) + term(n) + math.fsum(
        (4 if i % 2 else 2) * term(i) for i in range(1, n)
    )
    return (2 / math.sqrt(x0)) * (h / 3) * total


def bridge_error(c: float, x0: float, x: float) -> float:
    """Abel-bridge error bound when |theta t - t| <= c * sqrt(t) on [x0, x]."""
    endpoint_x = c * math.sqrt(x) / (x * math.log(x))
    endpoint_x0 = c * math.sqrt(x0) / (x0 * math.log(x0))
    integral = c * _integral_sqrt_weight(x0, x)
    return endpoint_x + endpoint_x0 + integral


def tail_error(c: float, x: float) -> float:
    """Absolute envelope for the endpoint and the tail integral combined."""
    return c * (budget(x) / 2 + _integral_sqrt_weight(x, math.inf))


def max_fitting_c(x0: float, x: float) -> float:
    """The bound is linear in c."""
    return budget(x) / bridge_error(1.0, x0, x)


def main() -> int:
    print("TABLE 1 - Abel bridge with E(t) = 0.94 sqrt(t) vs target 2/(sqrt x log x)")
    print(f"{'x0':>10} {'x':>10} {'bridge err':>13} {'budget':>13} {'ratio':>8}")
    for x0, x in [
        (1e6, 1e9),
        (1e9, 1e10),
        (1e10, 1e11),
        (1e10, 1e12),
        (1e11, 1e12),
        (1e9, 1e12),
    ]:
        err, bud = bridge_error(0.94, x0, x), budget(x)
        print(f"{x0:>10.0e} {x:>10.0e} {err:>13.4e} {bud:>13.4e} {err / bud:>8.2f}")

    print()
    print("TABLE 2 - largest c that still fits, bridging 1e10 -> 1e12")
    c_max = max_fitting_c(1e10, 1e12)
    print(f"  c_max = {c_max:.5f}   (compare c=0.94, i.e. {0.94 / c_max:.1f}x too weak)")

    print()
    print("TABLE 3 - tail integral plus endpoint at x")
    for x in (1e10, 1e11, 1e12):
        tail, bud = tail_error(0.94, x), budget(x)
        print(f"  x={x:>6.0e}  correction={tail:.3e}  budget={bud:.3e}  ratio={tail / bud:.2e}")

    print()
    print("These sample bounds do not settle the underlying inequality.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
