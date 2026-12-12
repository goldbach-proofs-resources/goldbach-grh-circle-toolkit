"""Where can the Red 2 exclusion bite?

The windowed localisation says that a genuine miss is excluded when some permitted window
has a small enough odd-factor mass.  This script looks at three structured families of
permitted windows, the full range, the central band and the two outer bands, each with the
residue classes and the square layers the blue test allows, and reports for every even
integer the best threshold `theta(N)` and which window achieved it.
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
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    pi, omega, primes = sieve(limit)
    tally = {}
    possible = 0
    total = 0
    examples = []
    for N in range(start, limit + 1, stride):
        budget = pi[N - 1] / math.log(math.log(N + 16))
        qmax = int(math.log(N + 2))
        dmax = int(math.log(N + 2))
        third = N // 3
        two_third = 2 * N // 3
        families = {
            "full": (0, N),
            "central": (third, two_third),
            "outer_low": (0, third),
            "outer_high": (two_third, N),
        }
        total += 1
        best = None
        for name, (lo, hi) in families.items():
            for q in range(1, qmax + 1):
                for r in range(q):
                    for d in range(1, dmax + 1):
                        d2 = d * d
                        kept = []
                        dropped = 0
                        for p in primes:
                            if p < lo or p > hi or p >= N:
                                continue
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
                        if best is None or theta < best[0]:
                            best = (theta, name, q, r, d)
        if best is None:
            continue
        key = (best[1], best[4])
        slot = tally.setdefault(key, [0, 2.0])
        slot[0] += 1
        if best[0] < slot[1]:
            slot[1] = best[0]
        if best[0] < 1.0:
            possible += 1
            if len(examples) < 8:
                examples.append((N, round(best[0], 3), best[1], best[2], best[3], best[4]))
    print("even integers scanned:", total)
    print("exclusion possible:", possible, "({0:.1f}%)".format(100.0 * possible / max(1, total)))
    print("best window family and square layer, counted over the even integers:")
    for (name, d), (count, best_theta) in sorted(tally.items(), key=lambda kv: -kv[1][0])[:14]:
        print("  {0:11s} d = {1}: {2} even integers, best theta {3:.3f}".format(
            name, d, count, best_theta))
    print("examples:", examples)
    return 0


if __name__ == "__main__":
    sys.exit(main())
