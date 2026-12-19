"""How favourable must the renormalised prime-complement layer be for the exclusion to work?

At a genuine miss the prime-complement layer is absent, and the complements that would have
been prime are composite with some other factor counts.  For a permitted window let

  R  = the sum over the remaining sample, that is, the value of the window after the
       prime-complement layer is deleted,
  D  = the number of deleted terms inside the window.

If the deleted terms are renormalised with f of them ending on an even number of prime
factors and D - f on an odd number, the value of the window at the genuine miss is

  R + (f - (D - f)) = R + 2f - D.

The blue test fails at the genuine miss exactly when the absolute value of that exceeds the
budget E.  The smallest favourable fraction is therefore

  f / D > (D + E - R) / (2D) = 1/2 + (E - R) / (2D).

This script reports, for every even integer in the range, the smallest such threshold over
all permitted windows, and how many even integers admit a threshold below one, that is,
for how many even integers the exclusion is arithmetically possible at all.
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
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    pi, omega, primes = sieve(limit)
    possible = []
    thresholds = []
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
        thresholds.append((N, best))
        if best < 1.0:
            possible.append((N, best))
    print("even integers scanned:", len(thresholds))
    print("even integers where the exclusion is arithmetically possible:", len(possible),
          "({0:.1f}%)".format(100.0 * len(possible) / max(1, len(thresholds))))
    if possible:
        vals = sorted(v for _, v in possible)
        print("smallest threshold:", round(vals[0], 3),
              " median:", round(vals[len(vals) // 2], 3),
              " largest:", round(vals[-1], 3))
        print("first such even integers:", [(n, round(v, 3)) for n, v in possible[:8]])
        print("closest to one:", sorted(possible, key=lambda row: -row[1])[:6])
    return 0


if __name__ == "__main__":
    sys.exit(main())
