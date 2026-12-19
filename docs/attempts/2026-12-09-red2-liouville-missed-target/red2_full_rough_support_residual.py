"""Forced residual of the fifth-root sieve identity on the full rough support.

The pointwise relation behind the verified fifth-root bridge,
2 * 1_{cardFactors = 1} = 1 - liouville - 2 * 1_{cardFactors = 3},
holds on any set of primes whose complements are fifth-root rough, that is
minFac(N - p) ^ 5 > N.  At a Goldbach miss the number of prime complements is
zero, so the identity forces the signed sum over the support to be
M - 2 * T3 with M the size of the support and T3 the number of three-factor
complements inside it.

This script measures M, T3 and the ratio (M - 2 * T3) / scale N, where the blue
budget is scale N = pi(N) / log log(N + 16).  A ratio above one means the
residual already exceeds the budget and only the transfer to a permitted
window is missing.
"""

import bisect
import math


def sieve(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0] = flags[1] = 0
    i = 2
    while i * i <= limit:
        if flags[i]:
            flags[i * i::i] = bytearray(len(flags[i * i::i]))
        i += 1
    return flags


def smallest_factors(limit):
    table = list(range(limit + 1))
    i = 2
    while i * i <= limit:
        if table[i] == i:
            for j in range(i * i, limit + 1, i):
                if table[j] == j:
                    table[j] = i
        i += 1
    return table


def omega(value, factors):
    count = 0
    while value > 1:
        count += 1
        value //= factors[value]
    return count


def main():
    limit = 1200000
    flags = sieve(limit + 2)
    factors = smallest_factors(limit + 2)
    primes = [p for p in range(2, limit) if flags[p]]
    header = "%8s %10s %8s %12s %10s %8s" % ("N", "support", "T3", "residual", "scale", "ratio")
    print(header)
    for n in [10000, 100000, 300000, 510510, 1000000]:
        support = 0
        three = 0
        for p in primes:
            if p >= n:
                break
            complement = n - p
            if complement < 2:
                continue
            if factors[complement] ** 5 > n:
                support += 1
                if omega(complement, factors) == 3:
                    three += 1
        residual = support - 2 * three
        scale = bisect.bisect_left(primes, n) / math.log(math.log(n + 16))
        print("%8d %10d %8d %12d %10.1f %8.3f"
              % (n, support, three, residual, scale, residual / scale))


if __name__ == "__main__":
    main()
