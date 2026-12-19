#!/usr/bin/env python3
"""Where does the blue test of Red 2 actually fail?

The frozen statement of Red 2 is "a genuine miss violates a blue estimate at that
integer".  The analytic routes of the desk are asymptotic, so below their thresholds the
exclusion has to be discharged by the blue test itself failing.  This script computes,
for every even integer in a range, whether the blue test passes or fails:

  * the budget is  E = pi(N) / log log (N + 16),
  * a window is an interval [l, u] with u <= N, a residue class modulo
    q <= log (N + 2) and a square layer d^2 | N - n with d <= log (N + 2); the sample is
    the primes of the window,
  * the two channels weigh the complement by its Liouville and its Mobius value,
  * the intervals are scanned by their full extent, since the extremal window for these
    sums is the full range or a residue class of it.

It reports the fraction of even integers at which the blue test fails and the worst
ratio max |sum| / E.

Usage:  python red2_blue_test_failure_scan.py [NMAX]
"""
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
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    spf = build_spf(nmax)
    omega = bytearray(nmax + 1)
    mu = [0] * (nmax + 1)
    mu[1] = 1
    for m in range(2, nmax + 1):
        omega[m] = omega[m // spf[m]] + 1
    for m in range(2, nmax + 1):
        p = spf[m]
        if m == p:
            mu[m] = -1
        elif m % p:
            mu[m] = -mu[m // p]
    primes = [i for i in range(2, nmax + 1) if spf[i] == i]

    failures = []
    total = 0
    for n in range(4, nmax + 1, 2):
        total += 1
        pi_n = 0
        for p in primes:
            if p >= n:
                break
            pi_n += 1
        budget = pi_n / math.log(math.log(n + 16))
        limit = int(math.log(n + 2))
        best = 0.0
        for d in range(1, limit + 1):
            layer = []
            dd = d * d
            for p in primes:
                if p >= n:
                    break
                if (n - p) % dd:
                    continue
                m = (n - p) // dd
                layer.append((p, (-1) ** omega[m], mu[m]))
            if not layer:
                continue
            for q in range(1, limit + 1):
                lam = [0] * q
                mob = [0] * q
                for p, lv, mv in layer:
                    r = p % q
                    lam[r] += lv
                    mob[r] += mv
                for r in range(q):
                    best = max(best, abs(lam[r]), abs(mob[r]))
            if d == 1:
                break
        ratio = best / budget if budget else 0.0
        if best > budget:
            failures.append((n, best, budget, ratio))
    print("even integers where the blue test FAILS (max |sum| > E):")
    print("{:>8} {:>12} {:>12} {:>8}".format("N", "max|sum|", "E", "ratio"))
    for n, best, budget, ratio in failures[:30]:
        print("{:>8} {:>12.1f} {:>12.1f} {:>8.3f}".format(n, best, budget, ratio))
    print("total failures:", len(failures), "of", total,
          "({:.1f}%)".format(100.0 * len(failures) / max(total, 1)))
    if failures:
        print("worst ratio:", "{:.3f}".format(max(f[3] for f in failures)))


if __name__ == "__main__":
    main()
