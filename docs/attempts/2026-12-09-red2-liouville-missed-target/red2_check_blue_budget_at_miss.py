#!/usr/bin/env python3
"""Does a genuine Goldbach miss break the blue budget of the rough-fifth-parity route?

A genuine missing even integer has no prime representation, so for every prime p < N the
complement N - p is composite.  Write the reflected prime sample of a typical N as

    A = {p < N prime : N - p composite}      (the composite layer, present at a miss)
    B = {p < N prime : N - p prime}          (the prime layer, absent at a miss)

At a genuine miss the slots of B are still part of the sample, but their complements are
composite instead of prime.  Their Liouville/Mobius values are then unknown, and the
adversary may pick the worst factorisation as well as the worst damping t, because the
route's pass condition holds for every t in [0, 1].  A composite complement contributes
at most +1 per slot; a semiprime complement contributes +1 at exponent 2, i.e. +t^2 at
damping t, while the prime value it replaces would have contributed -1.  Hence, for a
window W and a fixed t, the largest attainable blue sum is

    |P_A(t)| + |B cap W| * t^2,   P_A(t) = sum over A cap W of value(m) * t^omega(m).

Windows are intervals of the sample in the natural order of p, so A and B are interleaved
by p.  The script scans every window at damping t = 1 and refines the worst window over
the damping t.

The blue tests of the route read, for a permitted window (l, u), a modulus q, a square
layer d, a residue r and a damping t,

    |sum over n in S of mu((N-n)/d^2) t^omega((N-n)/d^2)|  <=  pi(N)/log log(N+16)

and the same with (-t)^omega in place of the Mobius channel.  A ratio below 1 means the
blue tests are expected to survive a genuine miss, i.e. the exclusion "a miss must
violate a blue estimate" does not hold as a falsifiable statement.

Usage:
    python red2_check_blue_budget_at_miss.py [--max-n 10000000] [--targets 1000 5000 20000]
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


def kadane_range(values):
    """Largest absolute value of a contiguous block, with its position."""
    best = cur = 0
    best_range = (0, 0)
    cur_start = 0
    for i, v in enumerate(values):
        if cur + v < 0:
            cur = v
            cur_start = i
        else:
            cur += v
        if abs(cur) > abs(best):
            best = cur
            best_range = (cur_start, i + 1)
    return best, best_range


def poly_value(coeffs, t):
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
    """max over t in [0,1] of |P(t)| + bcount * t^2, with the maximising t."""
    best = 0.0
    best_t = 0.0
    steps = 2000
    for i in range(steps + 1):
        t = i / steps
        value = abs(poly_value(coeffs, t)) + bcount * t * t
        if value > best:
            best = value
            best_t = t
    lo = max(0.0, best_t - 1.0 / steps)
    hi = min(1.0, best_t + 1.0 / steps)
    for _ in range(80):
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
    args = ap.parse_args()

    primes, spf, lam, mob, omg = sieve(args.max_n)
    targets = args.targets or [
        n for n in (100, 1000, 5000, 20000, 100000, 200000, 1000000, 10000000)
        if n <= args.max_n
    ]

    print("{:>9} {:>9} {:>10} {:>10} {:>9} {:>10} {:>9} {:>9} {:>6} {:>18}".format(
        "N", "pi(N)", "budget", "naive|.|", "naive/E", "worst|.|", "worst/E", "prime lay",
        "t*", "window"))
    for N in targets:
        pi_n = bisect.bisect_left(primes, N)
        budget = pi_n / math.log(math.log(N + 16))
        # the sample in the natural order of p; B marks the slots whose complement is prime
        entries = []
        for p in primes[:pi_n]:
            m = N - p
            entries.append((p, spf[m] == m and m > 1))
        n_b = sum(1 for _, is_b in entries if is_b)
        naive = 0.0
        worst = 0.0
        worst_t = 1.0
        worst_window = (0, 0)
        worst_channel = "mu"
        for table, tag in ((lam, "lam"), (mob, "mu")):
            vals = [table[N - p] if not is_b else 1 for p, is_b in entries]
            pos, rng_pos = kadane_range(vals)
            neg, rng_neg = kadane_range([-v for v in vals])
            if abs(pos) >= abs(neg):
                candidate, window = abs(pos), rng_pos
            else:
                candidate, window = abs(neg), rng_neg
            if candidate > worst:
                worst = candidate
                worst_window = window
                worst_channel = tag
                # damping refinement on the worst window
                coeffs = {}
                nb = 0
                for i in range(window[0], window[1]):
                    p, is_b = entries[i]
                    if is_b:
                        nb += 1
                        continue
                    k = omg[N - p]
                    coeffs[k] = coeffs.get(k, 0) + table[N - p]
                refined, tstar = poly_max(coeffs, nb)
                if refined > worst:
                    worst = refined
                    worst_t = tstar
            naive = max(naive, abs(sum(table[N - p] for p, is_b in entries if not is_b)))
        row = ("{:>9} {:>9} {:>10.1f} {:>10} {:>9.3f} {:>10} {:>9.3f} {:>9} {:>6.3f} {:>18}"
               .format(N, pi_n, budget, naive, naive / budget, worst, worst / budget,
                       n_b, worst_t, str(worst_window) + " " + worst_channel))
        print(row)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
