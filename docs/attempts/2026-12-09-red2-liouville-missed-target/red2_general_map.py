"""The full-window channel values at a genuine miss, for every even N in a range.

The prime-complement layer is deleted (a genuine miss has none), the Liouville and
Mobius sums are taken over the remaining sample, and both are compared with the blue
budget pi(N)/log log(N+16).  The question is whether any even integer outside the
divisible class also has a channel above the budget.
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


def main():
    limit = 420000
    omega, mu, primes = sieve(limit)
    rows = []
    for N in range(2000, 400000, 100):
        pi_count = 0
        for p in primes:
            if p >= N:
                break
            pi_count += 1
        budget = pi_count / math.log(math.log(N + 16))
        liouville = 0
        mobius = 0
        for p in primes:
            if p >= N:
                break
            m = N - p
            if omega[m] == 1:
                continue
            liouville += 1 if omega[m] % 2 == 0 else -1
            mobius += mu[m]
        rows.append((N, pi_count, budget, liouville, liouville / budget,
                     mobius, mobius / budget))
    rows.sort(key=lambda r: -max(r[4], r[6]))
    print("top 15 by channel ratio (N, pi, budget, L, L/E, M, M/E)")
    for r in rows[:15]:
        print("{0}, {1}, {2:.1f}, {3}, {4:.3f}, {5}, {6:.3f}".format(*r))
    over = [r for r in rows if max(r[4], r[6]) > 1]
    print("even N in [2000,400000) with a channel above the budget:", len(over), "of", len(rows))
    print("their N:", [r[0] for r in over][:40])


if __name__ == "__main__":
    sys.exit(main())
