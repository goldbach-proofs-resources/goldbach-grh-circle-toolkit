"""Does the desk's one-sided criterion exclude a genuine miss on the whole prime range?

The desk's second test extracts a prime from a sample as soon as the two-factor mass of
that sample exceeds the odd tail by more than the error budget.  The script evaluates the
two quantities on the whole prime range at a hypothetical miss and on the central band, and
compares their difference with the blue budget.

At a genuine miss the fifth-root identity forces the Liouville sum to be
pi(N) - 2 * (three-factor mass + odd tail mass), so the two-factor excess C2 - T is the
Liouville sum minus the even layers of four prime factors and more.  The script prints the
ratio of that excess to the blue budget; it never exceeds one, which is what the verified
theorem full_range_criterion_adds_nothing proves.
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
    return pi, omega, primes


def main():
    limit = 520000
    pi, omega, primes = sieve(limit)
    print("the two-factor excess of the one-sided criterion at a hypothetical miss")
    print("N, pi(N), C2, C4, odd tail, L = pi - 2*tail, budget, C2 - T, (C2 - T)/budget")
    for N in (10000, 9690, 30030, 100000, 200000, 399998, 510510):
        if N > limit:
            continue
        total = pi[N - 1]
        budget = total / math.log(math.log(N + 16))
        two = 0
        four = 0
        tail = 0
        band_two = 0
        band_tail = 0
        for p in primes:
            if p >= N:
                break
            k = omega[N - p]
            if k == 2:
                two += 1
            elif k == 4:
                four += 1
            if k >= 3 and k % 2 == 1:
                tail += 1
            if N < 3 * p and 3 * p < 2 * N:
                if k == 2:
                    band_two += 1
                if k >= 3 and k % 2 == 1:
                    band_tail += 1
        excess = two - tail
        print("{0}, {1}, {2}, {3}, {4}, {5}, {6:.1f}, {7}, {8:.3f}".format(
            N, total, two, four, tail, total - 2 * tail, budget, excess,
            excess / budget))
        print("    central band: C2 = {0}, tail = {1}, excess/budget = {2:.3f}".format(
            band_two, band_tail, (band_two - band_tail) / budget))
    return 0


if __name__ == "__main__":
    sys.exit(main())
