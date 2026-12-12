#!/usr/bin/env python3
"""Independent brute-force cross-check of the blue-test bound at a simulated genuine miss.

This script deliberately avoids the trick used by the other two scripts (Kadane's algorithm
for the best window): it enumerates every window of the sample by hand and recomputes the
bound from scratch.  It is meant to be run on small N, where an exhaustive check is cheap,
and its output is compared with the numbers printed by

    red2_check_all_layers_at_miss.py
    red2_check_blue_budget_at_miss.py

Model of a genuine miss (see the research note): the slots of the reflected prime sample
whose complement is prime stay in the sample but their complements become composite.  For a
window W and a damping t the largest attainable blue sum is

    |P_A(t)| + |B cap W| * t^2,   P_A(t) = sum over A cap W of value(N-p) * t^omega(N-p),

the second term coming from the worst admissible factorisation (a semiprime complement
contributes +1 at exponent 2) and the sign being chosen by the tester.

Usage:
    python red2_brute_force_check.py [--n 1000] [--t-grid 21]
"""
from __future__ import annotations

import argparse
import bisect
import math


def sieve(limit: int):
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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=1000)
    ap.add_argument("--t-grid", type=int, default=21)
    args = ap.parse_args()

    N = args.n
    primes, spf, lam, mob, omg = sieve(N + 1)
    pi_n = bisect.bisect_left(primes, N)
    budget = pi_n / math.log(math.log(N + 16))

    entries = []
    for p in primes[:pi_n]:
        m = N - p
        entries.append((p, spf[m] == m and m > 1))
    n_b = sum(1 for _, is_b in entries if is_b)

    ts = [i / (args.t_grid - 1) for i in range(args.t_grid)]
    best = {"lam": (0.0, None, 0.0), "mu": (0.0, None, 0.0)}
    for tag, table in (("lam", lam), ("mu", mob)):
        for lo in range(len(entries)):
            coeffs = {}
            nb = 0
            for hi in range(lo, len(entries)):
                p, is_b = entries[hi]
                if is_b:
                    nb += 1
                else:
                    k = omg[N - p]
                    coeffs[k] = coeffs.get(k, 0) + table[N - p]
                for t in ts:
                    total = 0.0
                    power = 1.0
                    for kk in sorted(coeffs):
                        if kk == 0:
                            total += coeffs[kk]
                            continue
                        power *= t
                        total += coeffs[kk] * power
                    value = abs(total) + nb * t * t
                    if value > best[tag][0]:
                        best[tag] = (value, (lo, hi + 1), t)

    print("N = {}, pi(N) = {}, budget = {:.1f}, prime layer = {}".format(
        N, pi_n, budget, n_b))
    for tag in ("lam", "mu"):
        value, window, t = best[tag]
        print("  {} channel: worst |sum| = {}  window = {}  t* = {:.3f}  ratio = {:.3f}".format(
            tag, round(value, 1), window, t, value / budget))
    print("compare with red2_check_all_layers_at_miss.py / red2_check_blue_budget_at_miss.py")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
