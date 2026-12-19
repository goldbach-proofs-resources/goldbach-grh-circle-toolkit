"""Two decisive measurements for the Red 2 exclusion.

The first asks whether the pure arithmetic bound on the rough three-factor integers, the
one that needs no information about primes at all, becomes small compared with the size of
the rough support.  The second asks how the share of the three-factor plus odd-tail mass
among the primes below N behaves, that is the quantity the exclusion of the full window
actually needs.

Both are measured at a hypothetical genuine miss.  The first turns out not to decay, which
rules the rough support out on arithmetic grounds; the second is still around 0.35 over the
sampled range while the threshold of the exclusion is around 0.31, so the full window
excludes only part of the even integers in that range.
"""
import math
import sys


def sieve(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i::i] = b"\x00" * ((limit - i * i) // i + 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    pi = [0] * (limit + 1)
    count = 0
    for i in range(limit + 1):
        if i >= 2 and is_prime[i]:
            count += 1
        pi[i] = count
    spf = [0] * (limit + 1)
    for p in primes:
        for m in range(p, limit + 1, p):
            if spf[m] == 0:
                spf[m] = p
    omega = [0] * (limit + 1)
    for m in range(2, limit + 1):
        omega[m] = omega[m // spf[m]] + 1
    return pi, omega, primes, spf


def main():
    limit = 4100000
    pi, omega, primes, spf = sieve(limit)
    print("the pure arithmetic bound on the rough three-factor integers")
    print("N, |S|, rough three-factor integers, ratio, needed share")
    for N in (10000, 30030, 100000, 510510, 1000000, 2000000, 4000000):
        support = 0
        for p in primes:
            if p >= N:
                break
            m = N - p
            if m > 1 and spf[m] ** 5 > N:
                support += 1
        arithmetic = 0
        for m in range(2, N + 1):
            if omega[m] == 3 and spf[m] ** 5 > N:
                arithmetic += 1
        need = 0.5 - 0.5 / math.log(math.log(N + 16))
        ratio = arithmetic / support if support else 0.0
        print("{0}, {1}, {2}, {3:.4f}, {4:.4f}, {5}".format(
            N, support, arithmetic, ratio, need,
            "arithmetic bound suffices" if ratio < need else "arithmetic bound too weak"))
    print()
    print("the share the full window needs: (T3 + Eodd) / pi(N) against the needed share")
    print("N, pi(N), T3, Eodd, share, needed, full-window value over the budget")
    for N in (100000, 300000, 1000000, 2000000, 4000000):
        total = pi[N - 1]
        three = 0
        odd_tail = 0
        for p in primes:
            if p >= N:
                break
            k = omega[N - p]
            if k == 3:
                three += 1
            elif k >= 5 and k % 2 == 1:
                odd_tail += 1
        share = (three + odd_tail) / total
        need = (1.0 - 1.0 / math.log(math.log(N + 16))) / 2.0
        budget = total / math.log(math.log(N + 16))
        value = total - 2 * (three + odd_tail)
        print("{0}, {1}, {2}, {3}, {4:.3f}, {5:.3f}, {6:.3f}, {7}".format(
            N, total, three, odd_tail, share, need, abs(value) / budget,
            "excluded" if share < need else "not excluded"))
    print()
    print("the same share averaged over 120 even integers in each window")
    print("window, samples, mean, min, max, needed share, excluded, fraction")
    for lo in (20000, 100000, 400000, 1000000, 2000000, 3000000, 4000000):
        values = []
        for N in range(lo, lo + 2400, 20):
            if N % 2 or N > limit:
                continue
            total = pi[N - 1]
            three = 0
            odd_tail = 0
            for p in primes:
                if p >= N:
                    break
                k = omega[N - p]
                if k == 3:
                    three += 1
                elif k >= 5 and k % 2 == 1:
                    odd_tail += 1
            values.append((three + odd_tail) / total)
            if len(values) >= 120:
                break
        need = (1.0 - 1.0 / math.log(math.log(lo + 16))) / 2.0
        mean = sum(values) / len(values)
        excluded = sum(1 for v in values if v < need)
        print("{0}, {1}, {2:.3f}, {3:.3f}, {4:.3f}, {5:.3f}, {6}, {7:.3f}".format(
            lo, len(values), mean, min(values), max(values), need, excluded,
            excluded / len(values),
            "excluded on average" if mean < need else "not excluded on average"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
