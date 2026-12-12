"""The thresholds that the Red 2 exclusion needs, computed with the corrected bookkeeping.

At a genuine miss the sample loses the prime-complement layer, so the support that
survives is S_miss = S minus the prime complements, and |S_miss| = |S| - P with P the
number of Goldbach representations.

Liouville channel:  sum over S_miss of lambda(N - p) = |S_miss| - 2 T3(S_miss),
so the exclusion needs  T3(S_miss) < (|S_miss| - scale N - |D| - 1) / 2.

Mobius channel:  sum over S_miss of mu(N - p) = |S_miss| - 2 A3' - NS, where A3' counts
the squarefree three-factor members and NS the non-squarefree members, so it needs
A3' < (|S_miss| - scale N - NS - rem)/2.

A(N) is the pure arithmetic count of all integers below N with three prime factors and a
fifth-root rough least prime factor; it ignores the requirement that N - m be prime.
"""
import math
import sys


def sieve(limit):
    spf = list(range(limit + 1))
    for i in range(2, int(limit ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    omega = [0] * (limit + 1)
    mu = [1] * (limit + 1)
    for i in range(2, limit + 1):
        if spf[i] == i:
            for j in range(i, limit + 1, i):
                mu[j] = -mu[j]
                if j % (i * i) == 0:
                    mu[j] = 0
    for m in range(2, limit + 1):
        omega[m] = omega[m // spf[m]] + 1
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, omega, mu, primes


def distinct_primes(n):
    k = 0
    d = 2
    while d * d <= n:
        if n % d == 0:
            k += 1
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        k += 1
    return k


def row(N, spf, omega, mu, primes):
    pi_count = 0
    for p in primes:
        if p >= N:
            break
        pi_count += 1
    scale = pi_count / math.log(math.log(N + 16))
    support = 0
    t3 = 0
    a3sq = 0
    ns = 0
    rem = 0
    rem_mu = 0
    pairs = 0
    A = 0
    for m in range(2, N + 1):
        if omega[m] == 3 and spf[m] ** 5 > N:
            A += 1
    for p in primes:
        if p >= N:
            break
        m = N - p
        if omega[m] == 1:
            pairs += 1
            continue
        if spf[m] ** 5 > N:
            support += 1
            if omega[m] == 3:
                t3 += 1
                if mu[m] != 0:
                    a3sq += 1
            if mu[m] == 0:
                ns += 1
        else:
            rem += 1 if omega[m] % 2 == 0 else -1
            rem_mu += mu[m]
    dsize = distinct_primes(N) + 1
    return {
        "N": N, "pi": pi_count, "scale": scale, "support": support, "pairs": pairs,
        "t3": t3, "a3sq": a3sq, "ns": ns, "rem": rem, "rem_mu": rem_mu, "A": A,
        "D": dsize,
        "liou_threshold": (support - scale - dsize - 1) / 2,
        "mob_threshold": (support - scale - ns - rem_mu) / 2,
    }


def main():
    limit = 600000
    spf, omega, mu, primes = sieve(limit)
    print("N, pi, scale, |S_miss|, P, T3, A3sq, NS, rem, A(N), Liouville threshold, Mobius threshold")
    for N in [30030, 60060, 120120, 300300, 510510, 1111110]:
        r = row(N, spf, omega, mu, primes)
        print("{N}, {pi}, {scale:.1f}, {support}, {pairs}, {t3}, {a3sq}, {ns}, {rem}, {A}, "
              "{liou_threshold:.1f}, {mob_threshold:.1f}".format(**r))


if __name__ == "__main__":
    sys.exit(main())
