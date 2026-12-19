"""Rigorous bounds for the Red 2 detector at a genuine miss.

The pass condition of Red 2 asks, for every permitted window, whether the channel sum
exceeds the blue budget `E_N = pi(N) / log log (N + 16)`.  At a genuine miss every
complement `N - p` is composite, so the sample of a window has no prime-complement layer.

For a window with prime list `W` the value at a genuine miss is

  `sum over p in W of lambda (N - p) = |W| - 2 * #{p in W : cardFactors (N - p) odd}`,

where the odd count has no prime layer at all.  Two bounds are computable from a real
even integer `N`: deleting the prime-complement layer gives the value of the remaining
sample, and the deleted terms could contribute at most `|deleted|` in absolute value, so
the value at a genuine miss lies between

  `|sum over the remaining sample| - |deleted|` and `|sum over the remaining sample| + |deleted|`.

This script reports the largest window ratio over all permitted windows for both bounds,
and the even integers where the upper bound already exceeds the budget, that is, where
the full window provably excludes a genuine miss.  The damping `t` is scanned over
`{1, 1/2, 1/4}` and `t = 0` contributes at most one.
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
    mu = [0] * (limit + 1)
    mu[1] = 1
    for m in range(2, limit + 1):
        if omega[m] == 1:
            mu[m] = -1
        elif spf[m] == spf[m // spf[m]] and (m // spf[m]) % spf[m] == 0:
            mu[m] = 0
        else:
            mu[m] = -mu[m // spf[m]]
    return pi, omega, primes, mu


def max_block(weights):
    best = 0.0
    cur = 0.0
    for w in weights:
        cur = w + cur if cur > 0 else w
        if abs(cur) > best:
            best = abs(cur)
    return best


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    pi, omega, primes, mu = sieve(limit)
    upper_hits = []
    best_lower = (0.0, None)
    best_upper = (0.0, None)
    for N in range(start, limit + 1, stride):
        budget = pi[N - 1] / math.log(math.log(N + 16))
        qmax = int(math.log(N + 2))
        dmax = int(math.log(N + 2))
        low = 0.0
        up = 0.0
        up_info = None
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
                    if not kept:
                        continue
                    for t in (1.0, 0.5, 0.25):
                        for weights in (
                            [((-t) ** omega[m]) for m in kept],
                            [(mu[m] * (t ** omega[m])) for m in kept],
                        ):
                            value = max_block(weights)
                            if value > low:
                                low = value
                            if value + dropped > up:
                                up = value + dropped
                                up_info = (q, r, d, t, dropped)
        if low / budget > best_lower[0]:
            best_lower = (low / budget, N)
        if up / budget > best_upper[0]:
            best_upper = (up / budget, N)
        if up > budget:
            upper_hits.append(N)
    print("even integers scanned:", len(range(start, limit + 1, stride)))
    print("largest lower bound ratio (deleted prime layer removed):",
          round(best_lower[0], 3), "at N =", best_lower[1])
    print("largest upper bound ratio (worst case for the layer):",
          round(best_upper[0], 3), "at N =", best_upper[1])
    print("even integers where the upper bound already exceeds the budget:", len(upper_hits))
    print("first such:", upper_hits[:12])
    print("last such:", upper_hits[-12:])
    return 0


if __name__ == "__main__":
    sys.exit(main())
