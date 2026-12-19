"""Split the non-rough central block into its squarefree and non-squarefree parts.

The square-error module of the community bounds the members of the central band whose
complement is not squarefree, so the open part of the non-rough central block is exactly
its squarefree members.  This script measures the two.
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
    sqfree = bytearray(b"\x01") * (limit + 1)
    for m in range(4, limit + 1):
        if (m // spf[m]) % spf[m] == 0:
            sqfree[m] = 0
    return pi, omega, primes, sqfree, spf


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 500000
    pi, omega, primes, sqfree, spf = sieve(limit)
    print("N, non-rough central odd, of which squarefree, of which not squarefree, outer odd")
    for N in (10000, 30000, 100000, 200000, 400000):
        nonrough = 0
        nsq = 0
        outer = 0
        for p in primes:
            if p >= N:
                break
            m = N - p
            k = omega[m]
            if k == 1 or k % 2 == 0:
                continue
            central = N < 3 * p and 3 * p < 2 * N
            if not central:
                outer += 1
                continue
            if 1 < m and spf[m] ** 5 > N:
                continue
            nonrough += 1
            if sqfree[m]:
                nsq += 1
        print("{0}, {1}, {2}, {3}, {4}".format(N, nonrough, nsq, nonrough - nsq, outer))
    return 0


if __name__ == "__main__":
    sys.exit(main())
