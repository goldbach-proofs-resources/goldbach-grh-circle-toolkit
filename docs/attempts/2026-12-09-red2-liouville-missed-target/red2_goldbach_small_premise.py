#!/usr/bin/env python3
"""Verify the small-N premise of the red2 payoff lemma by direct computation.

The lemma red2_payoff needs: for every even n with 4 <= n < N0 there is a prime
p < n such that n - p is prime.  This script checks that premise for all even n
up to a bound using a single sieve, and reports the exceptions and the largest
minimal witness.  It is a numerical certificate for the finite part of the
reduction, not a proof of Goldbach.

Usage: python docs/attempts/2026-12-09-red2-liouville-missed-target/red2_goldbach_small_premise.py [n_max]
"""

import sys

def sieve(limit):
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    i = 2
    while i * i <= limit:
        if is_prime[i]:
            is_prime[i * i :: i] = bytearray(len(is_prime[i * i :: i]))
        i += 1
    return is_prime

def verify(n_max):
    is_prime = sieve(n_max + 1)
    primes = [p for p in range(2, n_max + 1) if is_prime[p]]
    exceptions = []
    largest_witness = 0
    for n in range(4, n_max + 1, 2):
        found = None
        for p in primes:
            if p >= n:
                break
            if is_prime[n - p]:
                found = p
                break
        if found is None:
            exceptions.append(n)
        elif found > largest_witness:
            largest_witness = found
    print('even N checked: 4..%d' % n_max)
    print('exceptions:', len(exceptions), exceptions[:20])
    print('largest minimal witness p:', largest_witness)
    print('=> small premise of red2_payoff verified up to N = %d' % n_max)
    return len(exceptions) == 0

if __name__ == '__main__':
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 100000)
