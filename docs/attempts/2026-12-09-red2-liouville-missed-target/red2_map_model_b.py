"""Which even integers can the Red 2 route detect at all?

For every even N in a range the script computes, with the bookkeeping of a genuine miss,
the Liouville and Mobius values of the full window and compares them with the blue
budget pi(N)/log log(N+16).  A ratio above one means that a genuine miss of that size
would be detected by the full window, and the threshold row says how small the
three-factor mass has to be for the arithmetic bound to do the job.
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


def main():
    limit = 420000
    spf, omega, mu, primes = sieve(limit)
    rows = []
    for N in range(2000, 400000, 100):
        pi_count = 0
        for p in primes:
            if p >= N:
                break
            pi_count += 1
        scale = pi_count / math.log(math.log(N + 16))
        support = 0
        t3 = 0
        ns = 0
        rem = 0
        rem_pairs = 0
        for p in primes:
            if p >= N:
                break
            m = N - p
            if spf[m] ** 5 > N:
                support += 1
                if omega[m] == 3:
                    t3 += 1
                if mu[m] == 0:
                    ns += 1
            else:
                rem += 1 if omega[m] % 2 == 0 else -1
                if omega[m] == 1:
                    rem_pairs += 1
        liouville = support - 2 * t3 + rem + rem_pairs
        threshold = (support - scale - ns) / 2
        rows.append((N, pi_count, scale, support, t3, liouville, liouville / scale, threshold))
    rows.sort(key=lambda r: -r[6])
    print("top 15 by the Liouville ratio (N, pi, scale, |S|, T3, L, L/E, threshold)")
    for r in rows[:15]:
        print("{0}, {1}, {2:.1f}, {3}, {4}, {5}, {6:.3f}, {7:.1f}".format(*r))
    over = [r for r in rows if r[6] > 1]
    print("even N in [2000,400000) with L above the budget:", len(over), "of", len(rows))
    print("their N (first 40):", [r[0] for r in over][:40])
    print("of those, the ones with a positive arithmetic threshold:",
          len([r for r in over if r[7] > 0]))


if __name__ == "__main__":
    sys.exit(main())
