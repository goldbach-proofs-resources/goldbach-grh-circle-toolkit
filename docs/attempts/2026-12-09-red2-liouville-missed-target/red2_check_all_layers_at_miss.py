#!/usr/bin/env python3
"""Exhaustive (square layer, modulus, residue) scan of the blue tests at a genuine miss.

A genuine missing even integer has no prime representation, so for every prime p < N the
complement N - p is composite.  Split the reflected prime sample of a typical N into

    A = {p < N prime : N - p composite}      (present at a miss)
    B = {p < N prime : N - p prime}          (the prime layer, absent at a miss)

At a genuine miss the slots of B are still part of the sample but their complements are
composite.  Their channel values are then unknown; the adversary may pick the worst
factorisation, and it may also pick the damping t, because the route's pass condition
holds for every t in [0, 1].  A composite complement contributes at most +1 per slot, a
semiprime complement contributes +1 at exponent 2, i.e. +t^2 at damping t, while the
prime value it replaces would have contributed -1.  Hence, for a fixed t, the largest
attainable blue sum is

    |P_A(t)| + |B| * t^2,        P_A(t) = sum over A of value(m) * t^omega(m),

and the script maximises that over t in [0, 1].

The blue tests of the route read, for a square layer d, a modulus q, a residue r and a
damping t,

    |sum over n in S of mu((N-n)/d^2) t^omega((N-n)/d^2)|  <=  pi(N)/log log(N+16)

with (-t)^omega in place of the Mobius channel.  This script enumerates every permitted
square layer d and modulus q (both bounded by log(N+2)), every residue class r < q, both
channels and the full window.

The complementary script red2_check_blue_budget_at_miss.py scans every window of the unsplit
sample instead of every layer/modulus/residue.

Usage:
    python red2_check_all_layers_at_miss.py [--max-n 10000000] [--targets 1000 5000 20000]
"""
from __future__ import annotations

import argparse
import bisect
import math


def sieve(limit: int):
    """Return primes, spf, liouville, mobius and cardFactors tables up to `limit`."""
    spf = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    mob = [0] * (limit + 1)
    omg = [0] * (limit + 1)
    primes = []
    lam[1] = 1
    mob[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            primes.append(i)
            lam[i] = -1
            mob[i] = -1
            omg[i] = 1
        for p in primes:
            j = i * p
            if j > limit:
                break
            spf[j] = p
            if p == spf[i]:
                lam[j] = -lam[i]
                mob[j] = 0
                omg[j] = omg[i] + 1
                break
            lam[j] = -lam[i]
            mob[j] = -mob[i]
            omg[j] = omg[i] + 1
    return primes, spf, lam, mob, omg


def poly_value(coeffs, t):
    """Evaluate sum_k coeffs[k] * t^k."""
    total = 0.0
    power = 1.0
    for k in sorted(coeffs):
        if k == 0:
            total += coeffs[k]
            continue
        power *= t
        total += coeffs[k] * power
    return total


def poly_max(coeffs, bcount):
    """max over t in [0,1] of |P_A(t)| + bcount * t^2."""
    best = 0.0
    best_t = 0.0
    steps = 2000
    for i in range(steps + 1):
        t = i / steps
        value = abs(poly_value(coeffs, t)) + bcount * t * t
        if value > best:
            best = value
            best_t = t
    # local refinement around the best grid point
    lo = max(0.0, best_t - 1.0 / steps)
    hi = min(1.0, best_t + 1.0 / steps)
    for _ in range(60):
        m1 = lo + (hi - lo) / 3.0
        m2 = hi - (hi - lo) / 3.0
        f1 = abs(poly_value(coeffs, m1)) + bcount * m1 * m1
        f2 = abs(poly_value(coeffs, m2)) + bcount * m2 * m2
        if f1 < f2:
            lo = m1
        else:
            hi = m2
    t = (lo + hi) / 2.0
    value = abs(poly_value(coeffs, t)) + bcount * t * t
    if value > best:
        best = value
        best_t = t
    return best, best_t


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=10000000)
    ap.add_argument("--targets", type=int, nargs="*", default=None)
    ap.add_argument("--per-layer", action="store_true",
                    help="also report the worst bound for each square layer separately")
    args = ap.parse_args()

    primes, spf, lam, mob, omg = sieve(args.max_n)
    targets = args.targets or [
        n for n in (100, 1000, 5000, 20000, 100000, 200000, 1000000, 10000000)
        if n <= args.max_n
    ]

    print("{:>9} {:>9} {:>10} {:>10} {:>9} {:>10} {:>9} {:>9} {:>7}".format(
        "N", "pi(N)", "budget", "naive t=1", "naive/E", "worst t", "worst/E", "prime lay",
        "t*"))
    for N in targets:
        pi_n = bisect.bisect_left(primes, N)
        budget = pi_n / math.log(math.log(N + 16))
        composite, prime_layer = [], []
        for p in primes[:pi_n]:
            m = N - p
            if spf[m] == m and m > 1:
                prime_layer.append(p)
            else:
                composite.append(p)
        limit_layers = int(math.log(N + 2))
        naive = 0.0
        worst = 0.0
        worst_t = 0.0
        info = None
        for d in range(1, limit_layers + 1):
            d2 = d * d
            sel = [((N - p) // d2, p) for p in composite if (N - p) % d2 == 0]
            sel_b = [((N - p) // d2, p) for p in prime_layer if (N - p) % d2 == 0]
            if not sel and not sel_b:
                continue
            for q in range(1, limit_layers + 1):
                buckets = {}
                for m, p in sel:
                    buckets.setdefault(p % q, []).append(m)
                buckets_b = {}
                for m, p in sel_b:
                    buckets_b.setdefault(p % q, []).append(m)
                for r in set(buckets) | set(buckets_b):
                    vals = buckets.get(r, [])
                    vals_b = buckets_b.get(r, [])
                    for table, tag in ((lam, "lam"), (mob, "mu")):
                        coeffs = {}
                        for m in vals:
                            k = omg[m]
                            coeffs[k] = coeffs.get(k, 0) + table[m]
                        s_t1 = poly_value(coeffs, 1.0)
                        if abs(s_t1) > naive:
                            naive = abs(s_t1)
                        bound, tstar = poly_max(coeffs, len(vals_b))
                        if bound > worst:
                            worst = bound
                            worst_t = tstar
                            info = (d, q, r, tag, len(vals), len(vals_b))
        row = "{:>9} {:>9} {:>10.1f} {:>10} {:>9.3f} {:>10} {:>9.3f} {:>9} {:>7.3f}".format(
            N, pi_n, budget, naive, naive / budget, worst, worst / budget,
            len(prime_layer), worst_t)
        print(row)
        if args.per_layer:
            for d in range(1, limit_layers + 1):
                d2 = d * d
                sel = [((N - p) // d2, p) for p in composite if (N - p) % d2 == 0]
                sel_b = [((N - p) // d2, p) for p in prime_layer if (N - p) % d2 == 0]
                layer_worst = 0.0
                layer_t = 1.0
                for q in range(1, limit_layers + 1):
                    buckets = {}
                    for m, p in sel:
                        buckets.setdefault(p % q, []).append(m)
                    buckets_b = {}
                    for m, p in sel_b:
                        buckets_b.setdefault(p % q, []).append(m)
                    for r in set(buckets) | set(buckets_b):
                        vals = buckets.get(r, [])
                        vals_b = buckets_b.get(r, [])
                        for table in (lam, mob):
                            coeffs = {}
                            for m in vals:
                                k = omg[m]
                                coeffs[k] = coeffs.get(k, 0) + table[m]
                            bound, tstar = poly_max(coeffs, len(vals_b))
                            if bound > layer_worst:
                                layer_worst = bound
                                layer_t = tstar
                print("          d = {:>2}: worst {:>10.1f}  worst/budget {:>7.3f}  "
                      "terms {:>8}  prime-layer slots {:>6}  t* {:.3f}".format(
                          d, layer_worst, layer_worst / budget, len(sel), len(sel_b), layer_t))
        if info:
            print("          worst configuration (d, q, r, channel, |A|, |B|) = {}".format(info))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
