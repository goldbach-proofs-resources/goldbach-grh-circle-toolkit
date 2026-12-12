"""Break the renormalisation threshold down by residue class.

The scan shows that the exclusion of Red 2 at a genuine miss is arithmetically possible
only at some even integers.  This script groups the outcome by the residue class of N
modulo 4 and modulo 6, and reports the smallest threshold inside each class.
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


def max_block(weights):
    best = 0.0
    cur = 0.0
    for w in weights:
        cur = w + cur if cur > 0 else w
        if abs(cur) > best:
            best = abs(cur)
    return best


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 12000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    pi, omega, primes = sieve(limit)
    groups = {}
    for N in range(start, limit + 1, stride):
        budget = pi[N - 1] / math.log(math.log(N + 16))
        qmax = int(math.log(N + 2))
        dmax = int(math.log(N + 2))
        best = None
        for q in range(1, qmax + 1):
            for r in range(q):
                for d in range(1, dmax + 1):
                    d2 = d * d
                    kept = []
                    dropped = 0
                    for p in primes:
                        if p >= N:
                            break
                        if p % q != r:
                            continue
                        m = N - p
                        if m % d2 != 0:
                            continue
                        if omega[m] == 1:
                            dropped += 1
                            continue
                        kept.append(m // d2)
                    if not kept or dropped == 0:
                        continue
                    value = max_block([((-1.0) ** omega[m]) for m in kept])
                    theta = 0.5 + (budget - value) / (2.0 * dropped)
                    if best is None or theta < best:
                        best = theta
        if best is None:
            continue
        for modulus in (4, 6):
            key = (modulus, N % modulus)
            slot = groups.setdefault(key, [0, 0, 2.0])
            slot[0] += 1
            if best < 1.0:
                slot[1] += 1
            if best < slot[2]:
                slot[2] = best
    for modulus in (4, 6):
        print("modulus", modulus)
        for residue in range(modulus):
            slot = groups.get((modulus, residue))
            if slot is None:
                continue
            print("  N = {0} mod {1}: {2} even integers, {3} possible ({4:.1f}%), "
                  "smallest threshold {5:.3f}".format(
                      residue, modulus, slot[0], slot[1],
                      100.0 * slot[1] / slot[0], slot[2]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
