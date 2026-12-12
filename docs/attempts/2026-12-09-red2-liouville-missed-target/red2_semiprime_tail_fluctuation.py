#!/usr/bin/env python3
"""Measure a semiprime tail proportion together with sigma(N) and a local z-score.

The earlier claim that the proportion tracks sigma(N) was retracted: it came from a
bug in the roughness condition of the blue set.  After the correction the measured
correlation with sigma(N) is weak, so this script merely reports both quantities and
lets the caller judge; it does not assert any dependence.

Usage: python docs/attempts/2026-12-09-red2-liouville-missed-target/red2_semiprime_tail_fluctuation.py [n_max] [window] [cut]
"""

import math
import sys
from collections import defaultdict



def sieve(limit):
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    i = 2
    while i * i <= limit:
        if is_prime[i]:
            is_prime[i * i :: i] = bytearray(len(is_prime[i * i :: i]))
        i += 1
    return is_prime

def smallest_factors(limit):
    spf = list(range(limit + 1))
    i = 2
    while i * i <= limit:
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf

def singular_series(N):
    if N % 2:
        return None
    sigma = 2.0 * 0.660161815846869573927812110014  # C2
    m = N
    while m % 2 == 0:
        m //= 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            sigma *= (d - 1.0) / (d - 2.0)
            while m % d == 0:
                m //= d
        d += 2
    if m > 1:
        sigma *= (m - 1.0) / (m - 2.0)
    return sigma

def main():
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    window = int(sys.argv[2]) if len(sys.argv) > 2 else 50
    cut = int(sys.argv[3]) if len(sys.argv) > 3 else 500
    limit = 2 * n_max + 10
    is_prime = sieve(limit)
    spf = smallest_factors(limit)
    raw = []
    for N in range(4, n_max + 1, 2):
        lo, hi = N // 3 + 1, (2 * N) // 3
        blue = []
        for p in range(lo, hi + 1):
            if not is_prime[p]:
                continue
            m = N - p
            if m <= 1 or not (spf[m] ** 5 > N):
                continue
            blue.append(p)
        if len(blue) < 5:
            continue
        hits = 0
        for p in blue:
            m = N - p
            q = spf[m]
            r = m // q
            if r < q or not is_prime[r]:
                continue
            if not (N ** 201 < q ** 1000):
                continue
            hits += 1
        raw.append((N, len(blue), hits, hits / len(blue), singular_series(N)))
    rows = [r for r in raw if r[0] >= cut]
    n = len(rows)
    counts = [r[1] for r in rows]
    local_z = []
    for i in range(n):
        a = max(0, i - window)
        b = min(n, i + window + 1)
        seg = counts[a:b]
        mu = sum(seg) / len(seg)
        var = sum((x - mu) ** 2 for x in seg) / len(seg)
        sd = math.sqrt(var)
        local_z.append((counts[i] - mu) / sd if sd > 0 else 0.0)
    mean_ratio = sum(r[3] for r in rows) / n
    def corr(xs):
        mx = sum(xs) / n
        cov = sum((xs[i] - mx) * (rows[i][3] - mean_ratio) for i in range(n)) / n
        vx = sum((x - mx) ** 2 for x in xs) / n
        vr = sum((r[3] - mean_ratio) ** 2 for r in rows) / n
        return cov / math.sqrt(vx * vr) if vx > 0 and vr > 0 else 0.0
    sigmas = [r[4] for r in rows]
    print('rows %d (N >= %d), window %d' % (n, cut, window))
    print('mean ratio %.6f   mean local z %+.4f   mean sigma %.4f' % (mean_ratio, sum(local_z) / n, sum(sigmas) / n))
    print('corr(ratio, local z of the blue count) = %+.4f' % corr(local_z))
    print('corr(ratio, sigma(N))                   = %+.4f' % corr(sigmas))
    bins = defaultdict(list)
    for r in rows:
        bins[round(r[4], 1)].append(r)
    print('--- by singular series: n, mean ratio, tail maximum, and the worst N ---')
    for key in sorted(bins):
        grp = bins[key]
        if len(grp) < 20:
            continue
        vals = [g[3] for g in grp]
        worst = max(grp, key=lambda g: g[3])
        print('  sigma ~ %-5s n=%-6d mean %.6f  max %.6f at N=%d (blue=%d)' % (key, len(grp), sum(vals) / len(vals), worst[3], worst[0], worst[1]))
    order = sorted(range(n), key=lambda i: -rows[i][3])
    top = order[:max(1, n // 100)]
    print('top 1%% ratio: mean sigma %.4f (overall %.4f), mean local z %+.4f (overall %+.4f)' % (
        sum(sigmas[i] for i in top) / len(top), sum(sigmas) / n,
        sum(local_z[i] for i in top) / len(top), sum(local_z) / n))
    print('worst five (N, ratio, local z, sigma):', [(rows[i][0], round(rows[i][3], 4), round(local_z[i], 2), round(rows[i][4], 3)) for i in order[:5]])
    print('threshold 1883/3000 = %.6f ; values above it:' % (1883 / 3000))
    print([ (rows[i][0], round(rows[i][3], 4), round(rows[i][4], 3)) for i in order if rows[i][3] > 1883 / 3000 ][:20])

if __name__ == '__main__':
    main()
