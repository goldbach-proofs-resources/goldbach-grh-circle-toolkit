"""Does any permitted blue window violate the budget at a genuine miss, for a general
even integer that is NOT on the divisible class?

The pass condition of Red 2 quantifies over every window (l, u), every modulus
q <= log(N + 2), every residue class r < q, every square layer d^2 | N - n with
d <= log(N + 2), every damping t in [0, 1], and both channels.  A window violates when

    |sum of the channel weights over the window sample| > scale N = pi(N)/log log(N+16).

At a genuine miss the prime complements are absent, so every prime p < N contributes
the weight of N - p and there is no prime p < N with N - p prime.

For a fixed (q, d, r) the maximum over all windows is the largest gap between two
prefix sums of the weights, which is a single pass over the primes.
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
    # Omega counts prime factors with multiplicity, which is what the Liouville sign uses.
    for m in range(2, limit + 1):
        omega[m] = omega[m // spf[m]] + 1
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return omega, mu, primes


def scan(N, primes, omega, mu, pi_count):
    budget = pi_count / math.log(math.log(N + 16))
    qmax = int(math.log(N + 2))
    dmax = int(math.log(N + 2))
    hits = []
    for q in range(1, qmax + 1):
        for d in range(1, dmax + 1):
            d2 = d * d
            for r in range(q):
                for channel in ("liouville", "moebius"):
                    run = 0
                    lo = 0
                    hi = 0
                    for p in primes:
                        if p >= N:
                            break
                        if p % q != r or (N - p) % d2 != 0:
                            continue
                        m = (N - p) // d2
                        if omega[m] == 1:
                            continue  # a prime complement does not exist at a genuine miss
                        if channel == "liouville":
                            w = 1 if omega[m] % 2 == 0 else -1
                        else:
                            w = mu[m]
                        run += w
                        if run < lo:
                            lo = run
                        if run > hi:
                            hi = run
                    span = hi - lo
                    if span > budget:
                        hits.append((span / budget, q, d, r, channel, span))
    hits.sort(reverse=True)
    return budget, hits


def main():
    limit = 600000
    omega, mu, primes = sieve(limit)
    print("N, pi(N), budget, best span/budget, window")
    for N in [30000, 100000, 120000, 180000, 200000, 510510]:
        pi_count = 0
        for p in primes:
            if p >= N:
                break
            pi_count += 1
        budget, hits = scan(N, primes, omega, mu, pi_count)
        if hits:
            ratio, q, d, r, channel, span = hits[0]
            print("{0}, {1}, {2:.1f}, {3:.3f}, q={4} d={5} r={6} {7} span={8:.0f}".format(
                N, pi_count, budget, ratio, q, d, r, channel, span))
        else:
            print("{0}, {1}, {2:.1f}, none".format(N, pi_count, budget))


if __name__ == "__main__":
    sys.exit(main())
