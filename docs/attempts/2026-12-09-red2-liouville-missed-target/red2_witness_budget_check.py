#!/usr/bin/env python3
"""Sanity check for the `red miss` route of the desk.

The desk splits the central candidates of a large even N into the true prime pairs and
the central rough semiprimes and compares two constants:

  * the witness lower bound  1233/625 * Theta  = 1.9728 * Theta
    (`L-goldbach-red-miss-central-rough-semiprimes`),
  * the semiprime tail budget 1925/1000 * Theta = 1.925 * Theta
    (`L-goldbach-red2-semiprime-tail-budget-two-thirds`).

At a genuine miss the prime pairs are absent, so the two bounds are incompatible.  This
script reports the three quantities that decide whether the comparison is numerically
plausible at all: the central rough candidate count |C|, the number of central rough
semiprimes, and the Chen-type scale Theta = twin * prod (p-1)/(p-2) * N / log^2 N.

Usage:  python red2_witness_budget_check.py [NMAX]
"""
import bisect
import math
import sys


def build_spf(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


def twin_constant(n, spf):
    """The twin prime constant truncated at n."""
    out = 1.0
    for p in range(3, n + 1, 2):
        if spf[p] == p:
            out *= 1.0 - 1.0 / ((p - 1) ** 2)
    return out


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
    spf = build_spf(nmax)
    omega = bytearray(nmax + 1)
    for m in range(2, nmax + 1):
        omega[m] = omega[m // spf[m]] + 1
    primes = [i for i in range(2, nmax + 1) if spf[i] == i]

    points = []
    v = 1000
    while v <= nmax:
        points.append(v)
        v = int(v * 1.7) + 2
    points = [n for n in points if n % 2 == 0]

    print("{:>9} {:>8} {:>8} {:>9} {:>9} {:>8} {:>8} {:>9} {:>10}".format(
        "N", "|C|", "semi", "Theta", "1.9728Th", "semi/Th", "semi/|C|",
        "1.9728Th/|C|", "budget needed"))
    twin = twin_constant(nmax, spf)
    for n in points:
        cand = 0
        semi = 0
        for p in primes:
            if p >= n:
                break
            if not (n < 3 * p and 3 * p < 2 * n):
                continue
            m = n - p
            if m < 2:
                continue
            if spf[m] ** 5 > n:
                cand += 1
                if omega[m] == 2:
                    semi += 1
        local = 1.0
        for p in primes:
            if p >= n:
                break
            if p > 2:
                local *= (p - 1) / (p - 2)
        theta = twin * local * n / (math.log(n) ** 2)
        print("{:>9} {:>8} {:>8} {:>9.1f} {:>9.1f} {:>8.3f} {:>8.3f} {:>9.2f} {:>10}".format(
            n, cand, semi, theta, 1.9728 * theta, semi / theta,
            semi / max(cand, 1), 1.9728 * theta / max(cand, 1),
            "semi < 1.9728Th" if semi < 1.9728 * theta else "SEMI TOO LARGE"))


if __name__ == "__main__":
    main()
