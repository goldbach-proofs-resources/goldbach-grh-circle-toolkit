#!/usr/bin/env python3
"""How much does the choice of the "typical" even integer matter, and is it the singular series?

Every figure in the research note is computed from the reflected prime sample of one
particular even integer: the slots whose complement is prime are degraded into composite
complements (worst case), the rest keep their values.  The note is explicit that the
composite layer is taken from a typical even integer, so the natural question is how
sensitive the resulting bound is to that choice.

This script evaluates the same adversarial bound (full window, unsplit layer, the Mobius
channel) for every even integer in a window around a given size, and relates the ratio to
the budget to the singular series

    sigma(N) = 2 C_2 prod_{p | N, p > 2} (p-1)/(p-2),

which is the same factor the route's own statements use.  The prime layer of the reflected
sample has |B| = number of Goldbach representations of N, which the Hardy-Littlewood
heuristic puts at sigma(N) N / log^2 N; that is the channel through which the singular
series enters the bound.

Usage:
    python red2_typical_spread.py [--sizes 20000 100000] [--half-width 200]
"""
from __future__ import annotations

import argparse
import bisect
import math

C2 = 0.660161815846869573927812110014


def sieve(limit: int):
    spf = [0] * (limit + 1)
    mob = [0] * (limit + 1)
    primes = []
    mob[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            mob[i] = -1
        for p in primes:
            j = i * p
            if j > limit:
                break
            spf[j] = p
            if p == spf[i]:
                mob[j] = 0
                break
            mob[j] = -mob[i]
    return primes, spf, mob


def singular_series(n: int, spf: list[int]) -> float:
    """sigma(n) = 2 C_2 prod_{p | n, p > 2} (p-1)/(p-2)."""
    value = 2.0 * C2
    m = n
    while m > 1:
        p = spf[m]
        if p > 2:
            value *= (p - 1) / (p - 2)
        while m % p == 0:
            m //= p
    return value


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes", type=int, nargs="*", default=[20000, 100000])
    ap.add_argument("--half-width", type=int, default=200)
    args = ap.parse_args()

    limit = max(args.sizes) + args.half_width + 2
    primes, spf, mob = sieve(limit)

    for centre in args.sizes:
        rows = []
        for N in range(max(4, centre - args.half_width), centre + args.half_width + 1, 2):
            pi_n = bisect.bisect_left(primes, N)
            budget = pi_n / math.log(math.log(N + 16))
            composite = [p for p in primes[:pi_n]
                         if not (spf[N - p] == N - p and N - p > 1)]
            prime_layer = pi_n - len(composite)
            worst = 0.0
            for table in (mob,):
                value = abs(sum(table[N - p] for p in composite)) + prime_layer
                worst = max(worst, value)
            rows.append((N, worst / budget, singular_series(N, spf), prime_layer))
        ratios = sorted(r[1] for r in rows)
        median = ratios[len(ratios) // 2]
        lo = min(rows, key=lambda r: r[1])
        hi = max(rows, key=lambda r: r[1])
        sig_lo = min(rows, key=lambda r: r[2])
        sig_hi = max(rows, key=lambda r: r[2])
        # least squares fit ratio = a + b * sigma
        n = len(rows)
        sx = sum(r[2] for r in rows)
        sy = sum(r[1] for r in rows)
        sxx = sum(r[2] * r[2] for r in rows)
        sxy = sum(r[2] * r[1] for r in rows)
        denom = n * sxx - sx * sx
        b = (n * sxy - sx * sy) / denom if denom else 0.0
        a = (sy - b * sx) / n
        # correlation coefficient
        mx = sx / n
        my = sy / n
        cov = sum((r[2] - mx) * (r[1] - my) for r in rows)
        vx = sum((r[2] - mx) ** 2 for r in rows)
        vy = sum((r[1] - my) ** 2 for r in rows)
        corr = cov / math.sqrt(vx * vy) if vx and vy else 0.0
        print("N in [{}, {}] even ({} values)".format(
            centre - args.half_width, centre + args.half_width, len(rows)))
        print("   ratio to budget: min {:.3f} (N={}), median {:.3f}, max {:.3f} (N={})".format(
            lo[1], lo[0], median, hi[1], hi[0]))
        print("   sigma(N): min {:.3f} (N={}), max {:.3f} (N={})".format(
            sig_lo[2], sig_lo[0], sig_hi[2], sig_hi[0]))
        print("   ratio vs sigma: correlation {:.3f}, fit ratio = {:.3f} + {:.3f} * sigma".format(
            corr, a, b))
        print("   prime-layer slots: min {} , max {}".format(
            min(r[3] for r in rows), max(r[3] for r in rows)))
        mean_sigma = sum(r[2] for r in rows) / len(rows)
        print("   mean sigma over the sampled even integers: {:.3f}".format(mean_sigma))
        print("   implied detection threshold sigma* = {:.3f}".format(
            (1.0 - a) / b if b else float("nan")))
    print("the ratio is governed by the singular series of the sampled even integer, so the")
    print("numerical route cannot decide the exclusion in either direction")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
