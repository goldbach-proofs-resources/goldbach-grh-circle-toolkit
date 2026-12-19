#!/usr/bin/env python3
"""Numerical verdict on the semiprime tail budget of the rough-fifth-parity route.

For every even N this script measures the proportion of the blue set

    C N = {p prime : N < 3p < 2N, 1 < N - p, N < (N - p).minFac^5}

whose complement N - p is a product of two primes q <= r with q^1000 > N^201, and
compares the proportion with the threshold 2/3 - 39/1000 = 1883/3000.

The bound is checked with exact integer arithmetic: q^1000 and N^201 are compared
as integers, never through floating point.  The smallest prime factor table and the
prime table are built by a single sieve up to 2 * n_max.

Usage: python docs/attempts/2026-12-09-red2-liouville-missed-target/red2_semiprime_tail_budget.py [n_max] [step]
"""

import sys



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

def main():
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    limit = 2 * n_max + 10
    is_prime = sieve(limit)
    spf = smallest_factors(limit)
    threshold_num, threshold_den = 1883, 3000   # 2/3 - 39/1000 exactly
    worst = None
    rows = []
    for N in range(4, n_max + 1, step):
        if N % 2:
            continue
        blue = []
        for p in range(N // 3 + 1, (2 * N) // 3 + 1):
            if not is_prime[p]:
                continue
            if not (N < 3 * p < 2 * N):
                continue
            m = N - p
            if m <= 1:
                continue
            if not (spf[m] ** 5 > N):          # (N-p).minFac^5 > N
                continue
            blue.append(p)
        if not blue:
            continue
        hits = 0
        for p in blue:
            m = N - p
            q = spf[m]
            r = m // q
            if r < q:
                continue
            if not is_prime[r]:
                continue
            if not (N ** 201 < q ** 1000):
                continue
            hits += 1
        ratio = hits / len(blue)
        rows.append((N, len(blue), hits, ratio))
        if worst is None or ratio > worst[3]:
            worst = (N, len(blue), hits, ratio)
    print('scanned even N up to', n_max, 'count', len(rows))
    if worst:
        N, nb, hits, ratio = worst
        print('worst: N=%d blue=%d hits=%d ratio=%.6f threshold=%.3f' % (N, nb, hits, ratio, threshold_num / threshold_den))
        print('over threshold:', ratio * threshold_den > threshold_num)
    over = [r for r in rows if r[3] * threshold_den > threshold_num]
    print('N violating the bound:', len(over))
    for r in over[:15]:
        print('  N=%d blue=%d hits=%d ratio=%.6f' % r)
    for cut in (200, 500, 1000, 2000, 5000, 10000, 20000):
        tail = [r for r in rows if r[0] >= cut]
        if not tail:
            continue
        m = max(tail, key=lambda r: r[3])
        print('N >= %-6d : max ratio %.6f at N=%d (blue=%d hits=%d), over threshold: %s' % (cut, m[3], m[0], m[1], m[2], m[3] * threshold_den > threshold_num))
    import statistics
    if rows:
        vals = [r[3] for r in rows]
        print('ratio mean %.6f median %.6f min %.6f' % (statistics.mean(vals), statistics.median(vals), min(vals)))

if __name__ == '__main__':
    main()

