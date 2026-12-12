"""Does the blue test of Red 2 fail at a given even integer?

The pass condition of Red 2 quantifies over every window `Ioc l u` with `u <= N`, over a
modulus `q` and a layer `d` with `q, d <= log (N + 2)`, over a residue `r < q` and over a
damping `t` in `[0, 1]`.  The sample of such a window is the set of primes `p < N` with
`p = r (mod q)` and `d^2 | (N - p)`, and the two channels weigh the complement `m =
(N - p) / d^2` by `(-t) ^ cardFactors m` and by `moebius m * t ^ cardFactors m`.

For a fixed `(N, q, r, d)` the admissible windows are the contiguous blocks of that prime
list, so the largest absolute window sum is found with the maximum subarray algorithm.
This script asks, for every even `N` in a range, whether some permitted window and some
damping break the blue budget `pi (N) / log log (N + 16)`, that is, whether the blue test
fails at `N`.  If it fails, Red 2 holds at `N` without any use of Goldbach; if it holds,
Red 2 at `N` needs the absence of a genuine miss.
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
        elif spf[m] == spf[m // spf[m]] and omega[m // spf[m]] >= 1 and (m // spf[m]) % spf[m] == 0:
            mu[m] = 0
        else:
            mu[m] = -mu[m // spf[m]]
    return pi, omega, primes, mu


def max_block(weights):
    """Largest absolute sum over the contiguous blocks of a weight list."""
    best = 0.0
    best_span = None
    cur = 0.0
    start = 0
    for idx, w in enumerate(weights):
        if cur <= 0:
            cur = w
            start = idx
        else:
            cur += w
        if abs(cur) > best:
            best = abs(cur)
            best_span = (start, idx)
    return best, best_span


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    simulate = len(sys.argv) > 4 and sys.argv[4] == "miss"
    pi, omega, primes, mu = sieve(limit)
    fails = []
    worst = []
    closest_list = []
    closest_ratio = 0.0
    closest = None
    for N in range(start, limit + 1, stride):
        budget = pi[N - 1] / math.log(math.log(N + 16))
        qmax = int(math.log(N + 2))
        dmax = int(math.log(N + 2))
        best_ratio = 0.0
        best_info = None
        for q in range(1, qmax + 1):
            for r in range(q):
                for d in range(1, dmax + 1):
                    d2 = d * d
                    row = []
                    for p in primes:
                        if p >= N:
                            break
                        if p % q != r:
                            continue
                        m = N - p
                        if m % d2 != 0:
                            continue
                        if simulate and m > 1 and omega[m] == 1:
                            continue
                        row.append((p, m // d2))
                    if not row:
                        continue
                    for t in (1.0, 0.5, 0.25):
                        liou = [((-t) ** omega[m]) for _, m in row]
                        moeb = [(mu[m] * (t ** omega[m])) for _, m in row]
                        for name, weights in (("liouville", liou), ("moebius", moeb)):
                            value, span = max_block(weights)
                            if value > budget:
                                ratio = value / budget
                                if ratio > best_ratio:
                                    best_ratio = ratio
                                    best_info = (name, q, r, d, t, span,
                                                 row[span[0]][0], row[span[1]][0])
                            elif value > 0 and value / budget > closest_ratio:
                                closest_ratio = value / budget
                                closest = (N, name, q, r, d, t, span,
                                           row[span[0]][0], row[span[1]][0])
        if best_info is not None:
            fails.append(N)
            worst.append((N, round(best_ratio, 3), best_info))
        if closest_ratio > 0:
            closest_list.append((N, round(closest_ratio, 3), closest[1:]))
    print("even integers scanned:", len(range(start, limit + 1, stride)))
    print("mode:", "simulated miss" if simulate else "actual even integer")
    print("blue test fails at:", len(fails), "of them")
    print("first failures:", fails[:20])
    print("last failures:", fails[-10:])
    for item in worst[:10]:
        print("N=%d ratio=%.3f channel=%s q=%d r=%d d=%d t=%s span=%s"
              % (item[0], item[1], item[2][0], item[2][1], item[2][2], item[2][3],
                 item[2][4], item[2][5]))
    print("closest calls (largest window sum below the budget):")
    for item in sorted(closest_list, key=lambda row: -row[1])[:10]:
        print("N=%d ratio=%.3f channel=%s q=%d r=%d d=%d t=%s span=%s"
              % (item[0], item[1], item[2][0], item[2][1], item[2][2], item[2][3],
                 item[2][4], item[2][5]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
