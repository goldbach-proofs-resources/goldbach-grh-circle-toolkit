"""The channel values at a genuine miss, with the bookkeeping done correctly.

Fix an even N and ask what the blue test would look like at a genuine miss of that size.
The rough support S = {p < N prime : minFac(N - p)^5 > N} has |S| members; the three-factor
members T3(S) and the non-squarefree members NS(S) are properties of N, and so is the
remainder, the primes whose complement is not fifth-root rough.  At a genuine miss the
prime complements do not exist, so:

  * the prime-complement members of the support are not there, but the support still has
    |S| members (they are members with composite complements instead), and the
    fifth-root identity on the support reads  sum lambda = |S| - 2 T3(S);
  * in the remainder the prime complements are also absent, so its signed sum gains one
    per deleted prime complement.

Hence, at a genuine miss,

  Liouville channel = |S| - 2 T3(S) + (remainder sum) + (remainder prime pairs),
  Mobius channel    = |S| - NS(S) - 2 A3'(S) + (remainder Mobius sum) + (remainder pairs),

and the budget is scale N = pi(N)/log log(N+16).  The script also reports the pure
arithmetic count A(N) of all integers below N with three prime factors and a fifth-root
rough least prime factor, which ignores the requirement that the complement be prime and
therefore bounds the three-factor members from above.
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
    rem_pairs = 0
    for p in primes:
        if p >= N:
            break
        m = N - p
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
            if omega[m] == 1:
                rem_pairs += 1
    A = 0
    for m in range(2, N + 1):
        if omega[m] == 3 and spf[m] ** 5 > N:
            A += 1
    dsize = distinct_primes(N) + 1
    liouville = support - 2 * t3 + rem + rem_pairs
    mobius = support - ns - 2 * a3sq + rem_mu + rem_pairs
    return {
        "N": N, "pi": pi_count, "scale": scale, "support": support, "t3": t3,
        "a3sq": a3sq, "ns": ns, "rem": rem, "rem_mu": rem_mu, "rem_pairs": rem_pairs,
        "A": A, "D": dsize,
        "L": liouville, "L_ratio": liouville / scale,
        "M": mobius, "M_ratio": mobius / scale,
        "liou_thr": (support - scale - ns - dsize) / 2,
        "mob_thr": (support - scale - ns - rem_mu) / 2,
    }


def main():
    limit = 1200000
    spf, omega, mu, primes = sieve(limit)
    print("N, pi, scale, |S|, T3, A3', NS, rem, rem_pairs, A(N), L, L/E, M, M/E, "
          "Liouville threshold, Mobius threshold")
    for N in [30030, 60060, 120120, 300300, 510510, 1111110, 20000, 30000, 100000, 200000]:
        r = row(N, spf, omega, mu, primes)
        print("{N}, {pi}, {scale:.1f}, {support}, {t3}, {a3sq}, {ns}, {rem}, {rem_pairs}, {A}, "
              "{L}, {L_ratio:.3f}, {M}, {M_ratio:.3f}, {liou_thr:.1f}, {mob_thr:.1f}".format(**r))


if __name__ == "__main__":
    sys.exit(main())
