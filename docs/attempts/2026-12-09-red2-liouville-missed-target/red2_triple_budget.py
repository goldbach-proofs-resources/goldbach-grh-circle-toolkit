"""Is a pure arithmetic bound on the three-factor mass enough for Red 2?

The exclusion needs an upper bound on the three-factor samples of the fifth-root rough
support:  2 T3(S) + |D| + 1 < |S| - scale N.

The support S only contains primes p < N, so T3(S) is at most the number of integers
m <= N with exactly three prime factors (counted with multiplicity) whose least prime
factor is fifth-root rough:  A(N) = #{m <= N : Omega(m) = 3, minFac(m)^5 > N}.
This bound ignores the requirement that N - m be prime, so it is an honest upper bound
that needs no analytic input about primes at all.

The script prints A(N) next to the threshold the exclusion demands, on the divisible
class (where the support covers nearly every prime below N, so |S| ~ pi(N)).
"""
import math
import sys


def sieve(limit):
    flag = bytearray([1]) * (limit + 1)
    flag[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if flag[i]:
            flag[i * i :: i] = bytearray(len(range(i * i, limit + 1, i)))
    return [i for i in range(2, limit + 1) if flag[i]]


def card_factors(m, spf):
    k = 0
    while m > 1:
        p = spf[m]
        m //= p
        k += 1
    return k


def least_fac(m, spf):
    return spf[m]


def main():
    limit = 3000000
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    pi = [0] * (limit + 1)
    c = 0
    for i in range(limit + 1):
        if i >= 2 and spf[i] == i:
            c += 1
        pi[i] = c

    print("N, pi(N), scale*N, A(N) [Omega=3, rough], (pi-scale-2)/2 threshold, A/threshold, A/N")
    targets = [20000, 30030, 60060, 120120, 300300, 510510, 1111110, 2000000]
    targets += [n for n in range(100000, 3000001, 100000) if n % 2 == 0]
    for N in sorted(set(targets)):
        if N > limit:
            continue
        # count m <= N with Omega(m) = 3 and minFac(m)^5 > N
        A = 0
        m = 1
        while True:
            # iterate over m by increasing order
            m += 1
            if m > N:
                break
        # faster: iterate over triples is expensive, so scan m in blocks
        # (simple linear scan is fine up to a few million)
        A = 0
        for v in range(2, N + 1):
            if card_factors(v, spf) == 3 and least_fac(v, spf) ** 5 > N:
                A += 1
        scale = pi[N] / math.log(math.log(N + 16))
        threshold = (pi[N] - scale - 2) / 2
        print("{0}, {1}, {2:.1f}, {3}, {4:.1f}, {5:.3f}, {6:.5f}".format(
            N, pi[N], scale, A, threshold, A / threshold, A / N))


if __name__ == "__main__":
    sys.exit(main())
