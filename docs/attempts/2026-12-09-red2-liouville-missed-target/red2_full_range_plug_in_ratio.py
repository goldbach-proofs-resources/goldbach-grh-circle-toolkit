#!/usr/bin/env python3
"""Full-range plug-in ratio for Red 2.

The formalised plug-in point of the Red 2 exclusion is

    (oddFactorPrimes N).card < (1 - 1 / log log (N + 16)) / 2 * (rangePrimes N).card

that is, the number of primes below N whose complement carries an odd number of prime
factors must stay below half of the gap between the prime count and the blue budget.
This script measures the actual ratio between the left and the right hand side, and
reports the auxiliary quantities of the study: the three-factor, five-factor and
seven-factor masses, the size of the fifth-root rough support and the purely arithmetic
count of three-factor integers in the support.

Usage:  python red2_full_range_plug_in_ratio.py [NMAX]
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


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3000000
    spf = build_spf(nmax)
    omega = bytearray(nmax + 1)
    for m in range(2, nmax + 1):
        omega[m] = omega[m // spf[m]] + 1
    primes = [i for i in range(2, nmax + 1) if spf[i] == i]

    points = []
    v = 1000
    while v <= nmax:
        points.append(v)
        v = int(v * 1.6) + 2
    points = [n for n in points if n % 2 == 0]

    header = ("N", "pi", "scale", "odd", "threshold", "odd/thr", "T3", "T5", "T7",
               "rough", "A3")
    print("{:>9} {:>7} {:>8} {:>7} {:>9} {:>8} {:>6} {:>5} {:>5} {:>7} {:>7}".format(*header))
    for n in points:
        pi_n = bisect.bisect_left(primes, n)
        scale = pi_n / math.log(math.log(n + 16))
        threshold = (pi_n - scale) / 2
        odd = t3 = t5 = t7 = rough = 0
        for p in primes:
            if p >= n:
                break
            m = n - p
            if m < 2:
                continue
            k = omega[m]
            if k % 2 == 1:
                odd += 1
                if k == 3:
                    t3 += 1
                elif k == 5:
                    t5 += 1
                elif k == 7:
                    t7 += 1
            if spf[m] ** 5 > n:
                rough += 1
        arithmetic = 0
        for m in range(3, n):
            if omega[m] == 3 and spf[m] ** 5 > n:
                arithmetic += 1
        print("{:>9} {:>7} {:>8.0f} {:>7} {:>9.0f} {:>8.3f} {:>6} {:>5} {:>5} {:>7} {:>7}".format(
            n, pi_n, scale, odd, threshold, odd / threshold, t3, t5, t7, rough, arithmetic))


if __name__ == "__main__":
    main()
