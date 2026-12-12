"""Window scan over every damping t in [0, 1], not only t = 1.

The pass condition quantifies over every t in [0, 1], so a violation at any t counts.
The weights are (-t)^(cardFactors m) for the Liouville channel and
mu(m) * t^(cardFactors m) for the Mobius channel.  For a fixed (q, d, r) the largest
absolute window sum is the largest gap between two prefix sums of the weights.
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
    return omega, mu, primes


def scan(N, primes, omega, mu, pi_count, tvalues):
    budget = pi_count / math.log(math.log(N + 16))
    qmax = int(math.log(N + 2))
    dmax = int(math.log(N + 2))
    best = []
    for t in tvalues:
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
                                w = ((-t) ** omega[m]) if t != 1 else (1 if omega[m] % 2 == 0 else -1)
                            else:
                                w = mu[m] * (t ** omega[m]) if t != 1 else mu[m]
                            run += w
                            if run < lo:
                                lo = run
                            if run > hi:
                                hi = run
                        span = hi - lo
                        if span > budget:
                            best.append((span / budget, t, q, d, r, channel))
    best.sort(reverse=True)
    return budget, best


def main():
    limit = 600000
    omega, mu, primes = sieve(limit)
    tvalues = [1, 0.9, 0.75, 0.5, 0.25]
    print("N, pi(N), budget, best span/budget, (t,q,d,r,channel)")
    for N in [20000, 30000, 100000, 120000, 180000, 200000, 300300, 510510]:
        pi_count = 0
        for p in primes:
            if p >= N:
                break
            pi_count += 1
        budget, best = scan(N, primes, omega, mu, pi_count, tvalues)
        if best:
            ratio, t, q, d, r, channel = best[0]
            print("{0}, {1}, {2:.1f}, {3:.3f}, t={4} q={5} d={6} r={7} {8}".format(
                N, pi_count, budget, ratio, t, q, d, r, channel))
        else:
            print("{0}, {1}, {2:.1f}, none".format(N, pi_count, budget))


if __name__ == "__main__":
    sys.exit(main())
