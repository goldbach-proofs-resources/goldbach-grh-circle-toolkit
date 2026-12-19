"""The fifth-root sieve identity on the whole prime range, and two readings of a genuine miss.

For every even N the script computes the prime count pi(N), the three-factor mass
(the primes below N whose complement has exactly three prime factors), the odd tail
mass (the primes below N whose complement has an odd number of prime factors, at
least five), and the number of prime complements.

The pointwise relation behind the fifth-root identity is

    1 - lambda(m) - 2 [cardFactors m = 3] = 2 [m prime] + 2 [cardFactors m odd and >= 5],

which holds for every positive integer, so summing it over the primes below N gives

    L = pi(N) - 2 P - 2 T3 - 2 Eodd.

Two readings of a genuine miss are compared.  The identity reading drops the prime
complement term P, because a genuine miss has none; the value is then
pi(N) - 2 T3 - 2 Eodd with both masses counted at N itself.  The deletion reading
removes the prime complement primes from the reflected sample of a real even integer;
that sum breaks the identity, and it is the smaller of the two.  The script prints the
ratio of each to the blue budget pi(N)/log log(N+16).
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


def stats(N, pi, omega, primes):
    total = pi[N - 1]
    t3 = 0
    eodd = 0
    pairs = 0
    liouville = 0
    for p in primes:
        if p >= N:
            break
        k = omega[N - p]
        if k % 2 == 0:
            liouville += 1
        else:
            liouville -= 1
        if k == 3:
            t3 += 1
        elif k >= 5 and k % 2 == 1:
            eodd += 1
        elif k == 1:
            pairs += 1
    scale = total / math.log(math.log(N + 16))
    identity = total - 2 * t3 - 2 * eodd - 2 * pairs
    if identity != liouville:
        raise AssertionError("identity check failed at {0}".format(N))
    at_miss = total - 2 * t3 - 2 * eodd
    deleted = liouville + pairs
    return total, t3, eodd, pairs, liouville, at_miss, deleted, scale


def main():
    limit = 400000
    pi, omega, primes = sieve(limit)
    rows = []
    for N in range(2000, 400000, 2):
        if N % 1993 != 0:
            continue
        row = stats(N, pi, omega, primes)
        rows.append((N,) + row + (abs(row[5]) / row[7], abs(row[6]) / row[7]))
    print("N, pi, T3, Eodd, P, L, identity value, deletion value, scale,"
          " identity/scale, deletion/scale")
    for row in rows:
        print("{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8:.1f}, {9:.3f}, {10:.3f}".format(*row))
    ident = [r[9] for r in rows]
    dele = [r[10] for r in rows]
    print("identity reading: ratio between {0:.3f} and {1:.3f}".format(min(ident), max(ident)))
    print("deletion reading: ratio between {0:.3f} and {1:.3f}".format(min(dele), max(dele)))
    print("even N sampled:", len(rows),
          "with the identity reading above the budget:", len([r for r in ident if r > 1.0]))
    print()
    print("the bound the exclusion needs, and the share of the prime count it takes")
    print("N, (T3+Eodd)/pi(N), needed share (1 - 1/log log N)/2, mass share, verdict")
    verdicts = []
    for r in rows:
        share = (r[2] + r[3]) / r[1]
        needed = (1.0 - 1.0 / math.log(math.log(r[0] + 16))) / 2.0
        verdict = "excluded" if share < needed else "not excluded"
        verdicts.append(verdict)
        print("{0}, {1:.3f}, {2:.3f}, {3:.3f}, {4}".format(r[0], share, needed, share, verdict))
    print("excluded by the full window:", len([v for v in verdicts if v == "excluded"]),
          "of", len(verdicts))
    print()
    print("the needed share is below the measured share only for large N: the share of the")
    print("three-factor plus odd-tail mass decays like (log log N)^2 / log N, so the full")
    print("window carries the exclusion once that mass is below the needed share.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
