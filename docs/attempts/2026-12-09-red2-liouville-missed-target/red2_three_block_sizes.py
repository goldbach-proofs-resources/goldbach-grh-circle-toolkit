"""How much of the odd-factor mass sits in each of the three open blocks.

The three-way split of `odd_factor_mass_three_way_split` says the odd-factor mass of the
whole prime range falls into three pieces: the rough central band, which the desk's own
three-factor task controls; the non-rough central band, whose squarefree part is open; and
the two outer bands, which are open altogether.  This script measures the size of each
piece, so that the two open blocks can be judged as separate jobs.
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
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
    pi, omega, primes, spf = sieve(limit)
    print("N, pi(N), rough central, non-rough central, outer, odd mass, prime complements")
    for N in (10000, 30000, 60000, 100000):
        rough = 0
        nonrough = 0
        outer = 0
        odd_total = 0
        comps = 0
        for p in primes:
            if p >= N:
                break
            m = N - p
            k = omega[m]
            if k == 1:
                comps += 1
                continue
            if k % 2 == 0:
                continue
            odd_total += 1
            central = N < 3 * p and 3 * p < 2 * N
            if central:
                roughhere = 1 < m and spf[m] ** 5 > N
                if roughhere:
                    rough += 1
                else:
                    nonrough += 1
            else:
                outer += 1
        threshold = (1.0 - 1.0 / math.log(math.log(N + 16))) / 2.0
        allowed = threshold * pi[N - 1]
        excess = odd_total - allowed
        print("{0}, {1}, {2}, {3}, {4}, {5}, {6}, allowed {7:.0f}, excess {8:.0f}, "
              "excess share of outer {9:.3f}".format(
            N, pi[N - 1], rough, nonrough, outer, odd_total, comps, allowed, excess,
            excess / outer if outer else 0.0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
