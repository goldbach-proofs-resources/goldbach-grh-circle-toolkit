"""Where the three-factor members of the rough support sit.

The desk has a verified bound for the three-factor members of the central candidate set
C(N) whose smallest prime factor satisfies q^50000 <= N^10001, that is q <= N^0.20002
(module RoughFifthThreePrimeFirstBand20002).  This script splits the three-factor
members of the whole rough support into

  * the central band and the first band, which the verified module covers,
  * the central band and the larger factors, which it does not,
  * the outer bands, that is the primes outside (N/3, 2N/3),

and compares each part with the threshold the exclusion needs.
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
    for m in range(2, limit + 1):
        omega[m] = omega[m // spf[m]] + 1
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return spf, omega, primes


def split(N, spf, omega, primes):
    pi_count = 0
    for p in primes:
        if p >= N:
            break
        pi_count += 1
    scale = pi_count / math.log(math.log(N + 16))
    support = 0
    first_band = 0
    second_band = 0
    outer = 0
    outer_pairs = 0
    for p in primes:
        if p >= N:
            break
        m = N - p
        if spf[m] ** 5 <= N:
            continue
        support += 1
        if omega[m] != 3:
            continue
        central = N < 3 * p and 3 * p < 2 * N
        if central:
            if spf[m] ** 50000 <= N ** 10001:
                first_band += 1
            else:
                second_band += 1
        else:
            outer += 1
    return {
        "N": N, "pi": pi_count, "scale": scale, "support": support,
        "first": first_band, "second": second_band, "outer": outer,
        "threshold": (support - scale) / 2,
    }


def main():
    limit = 1200000
    spf, omega, primes = sieve(limit)
    print("N, pi, scale, |S|, central first band, central second band, outer bands, "
          "threshold, first/threshold, outer/threshold")
    for N in [30030, 60060, 120120, 300300, 510510, 1111110, 23100, 27300, 35700, 54600]:
        r = split(N, spf, omega, primes)
        print("{N}, {pi}, {scale:.1f}, {support}, {first}, {second}, {outer}, {threshold:.1f}, "
              "{first_ratio:.3f}, {outer_ratio:.3f}".format(
                  first_ratio=r["first"] / r["threshold"], outer_ratio=r["outer"] / r["threshold"],
                  **r))


if __name__ == "__main__":
    sys.exit(main())
