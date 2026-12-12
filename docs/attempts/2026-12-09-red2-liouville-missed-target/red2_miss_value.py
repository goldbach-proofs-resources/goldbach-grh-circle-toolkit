"""The Liouville and Mobius channel values at a genuine miss, against the blue budget.

At a genuine miss no prime p < N has N - p prime, so the sample loses the whole
prime-complement layer.  The fifth-root identity holds pointwise on the rough support,
so for the support that survives the deletion

    sum over the support of lambda(N - p) = |support| - 2 * (three-factor members),

and the rest of the sample (the primes whose complement is not fifth-root rough) has to
be added with its own signed sum.  The budget is scale N = pi(N)/log log(N + 16).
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


def report(N, spf, omega, mu, primes):
    budget = 0
    pi_count = 0
    for p in primes:
        if p >= N:
            break
        pi_count += 1
    budget = pi_count / math.log(math.log(N + 16))
    liouville = 0
    mobius = 0
    support = 0
    support3 = 0
    remainder = 0
    prime_pairs = 0
    for p in primes:
        if p >= N:
            break
        m = N - p
        if omega[m] == 1:
            prime_pairs += 1
            continue
        liouville += 1 if omega[m] % 2 == 0 else -1
        mobius += mu[m]
        if spf[m] ** 5 > N:
            support += 1
            if omega[m] == 3:
                support3 += 1
        else:
            remainder += 1 if omega[m] % 2 == 0 else -1
    identity = support - 2 * support3
    return {
        "N": N, "pi": pi_count, "budget": budget,
        "liouville": liouville, "mobius": mobius,
        "support": support, "support3": support3, "remainder": remainder,
        "prime_pairs": prime_pairs, "identity": identity,
        "L_ratio": liouville / budget, "M_ratio": mobius / budget,
    }


def main():
    limit = 1200000
    spf, omega, mu, primes = sieve(limit)
    print("N, pi(N), budget, support, T3, remainder, prime pairs, L, L/budget, M, M/budget")
    targets = [30030, 60060, 120120, 300300, 510510, 1111110, 20000, 100000, 200000]
    for N in sorted(set(targets)):
        r = report(N, spf, omega, mu, primes)
        print("{N}, {pi}, {budget:.1f}, {support}, {support3}, {remainder}, {prime_pairs}, "
              "{liouville}, {L_ratio:.3f}, {mobius}, {M_ratio:.3f}".format(**r))


if __name__ == "__main__":
    sys.exit(main())
