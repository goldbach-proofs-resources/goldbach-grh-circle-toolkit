"""Blue budget of the two channels after the prime complements are removed.

Deleting the prime-complement layer from the reflected prime sample is exactly
what a genuine Goldbach miss does.  The remaining sums are compared with the
blue budget scale N = pi(N) / log log(N + 16) for even N with many small prime
factors, where the circle method main term, and with it the number of Goldbach
representations, is unusually large.

The scan also prints the singular series factor C2(N) = prod p / (p - 1) over
the prime divisors of N.  The ratio grows with C2(N), so the margin of the blue
tests is smallest for the most divisible even integers.  The removal of the
prime complements is a simulation, not a genuine miss, and it is reported as
such: the number of Goldbach representations of the same N is printed for
reference.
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


def mobius(value, factors):
    if value == 1:
        return 1
    count = 0
    while value > 1:
        q = factors[value]
        count += 1
        if value % (q * q) == 0:
            return 0
        while value % q == 0:
            value //= q
    return -1 if count % 2 else 1


def singular_series(n):
    value = 1.0
    rest = n
    p = 2
    while p * p <= rest:
        if rest % p == 0:
            value *= p / (p - 1)
            while rest % p == 0:
                rest //= p
        p += 1
    if rest > 1:
        value *= rest / (rest - 1)
    return value


def main():
    limit = 1200000
    flags = sieve(limit + 2)
    factors = smallest_factors(limit + 2)
    primes = [p for p in range(2, limit) if flags[p]]
    mobius_table = [mobius(v, factors) for v in range(limit + 1)]
    omega_table = [omega(v, factors) for v in range(limit + 1)]
    targets = [30030, 120120, 300300, 510510, 870870, 1111110]
    print("%8s %7s %10s %10s %10s %10s %8s"
          % ("N", "C2", "scale", "mu_miss", "li_miss", "repr", "ratio"))
    for n in targets:
        mu_miss = 0
        li_miss = 0
        representations = 0
        for p in primes:
            if p >= n:
                break
            complement = n - p
            if complement > 1 and omega_table[complement] == 1:
                representations += 1
                continue
            mu_miss += mobius_table[complement]
            li_miss += (-1) ** omega_table[complement]
        scale = bisect.bisect_left(primes, n) / math.log(math.log(n + 16))
        ratio = max(abs(mu_miss), abs(li_miss)) / scale
        print("%8d %7.3f %10.1f %10d %10d %10d %8.3f"
              % (n, singular_series(n), scale, mu_miss, li_miss,
                 representations, ratio))


if __name__ == "__main__":
    main()
