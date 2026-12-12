"""Detection power of the blue Liouville channel at a genuine miss.

For an even N let
  full  = sum over primes p < N of lambda(N - p)   (the channel sum as it stands)
  G     = number of primes p < N with N - p prime    (the Goldbach representations)
  miss  = full + G                                  (the value at a genuine miss:
                                                     the prime-complement primes are
                                                     removed from the sample, each of them
                                                     contributing lambda = -1)
The budget is scale N = pi(N) / log log (N + 16).  The rough support S is the set of
primes p < N whose complement is fifth-root rough; on it the fifth-root identity forces
the residual M_S - 2 T_3(S) at a miss.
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


def card_factors(m):
    k = 0
    while m % 2 == 0:
        m //= 2
        k += 1
    d = 3
    while d * d <= m:
        while m % d == 0:
            m //= d
            k += 1
        d += 2
    if m > 1:
        k += 1
    return k


def min_fac(m):
    d = 2
    while d * d <= m:
        if m % d == 0:
            return d
        d += 1 if d == 2 else 2
    return m


def report(N, primes, bisect):
    ps = primes[:bisect]
    pi = len(ps)
    budget = pi / math.log(math.log(N + 16))
    full = 0
    G = 0
    M = 0
    T3 = 0
    GS = 0
    rem = 0
    rem_pairs = 0
    for p in ps:
        m = N - p
        cf = card_factors(m)
        full += 1 if cf % 2 == 0 else -1
        if cf == 1:
            G += 1
        if 1 < m and N < min_fac(m) ** 5:
            M += 1
            if cf == 3:
                T3 += 1
            if cf == 1:
                GS += 1
        else:
            rem += 1 if cf % 2 == 0 else -1
            if cf == 1:
                rem_pairs += 1
    forced = M - 2 * T3
    # At a genuine miss the prime complements disappear.  On the rough support the fifth-root
    # identity then forces the residual M - 2 T3, and the remainder keeps only the part of its
    # signed sum that does not come from prime complements (each prime complement carried -1).
    miss = forced + rem + rem_pairs
    return {
        "N": N,
        "pi": pi,
        "budget": budget,
        "full": full,
        "G": G,
        "GS": GS,
        "rem": rem,
        "rem_pairs": rem_pairs,
        "miss": miss,
        "miss_ratio": miss / budget,
        "M": M,
        "T3": T3,
        "T3_over_M": T3 / M if M else 0.0,
        "forced": forced,
        "forced_ratio": forced / budget,
    }


def main():
    limit = 600000
    primes = sieve(limit)
    print("N, pi(N), budget, full, G, G_rough, rem_sum, rem_pairs, miss_full, miss/budget, "
          "M_S, T3, T3/M_S, forced, forced/budget")
    targets = [2000, 30000, 30030, 60060, 120120, 300300, 510510]
    targets += [n for n in range(20000, 200000, 20000) if n % 2 == 0]
    for N in sorted(set(targets)):
        if N > limit:
            continue
        bisect = len(primes) - len([p for p in primes if p > N])
        r = report(N, primes, bisect)
        print(
            "{N}, {pi}, {budget:.1f}, {full}, {G}, {GS}, {rem}, {rem_pairs}, {miss}, "
            "{miss_ratio:.3f}, {M}, {T3}, "
            "{T3_over_M:.4f}, {forced}, {forced_ratio:.3f}".format(**r)
        )


if __name__ == "__main__":
    sys.exit(main())
