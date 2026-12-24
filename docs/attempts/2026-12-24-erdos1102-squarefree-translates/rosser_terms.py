"""Exact-term numerics for Theorem A+ (Erdos #1102 attempt record).

For x given on the command line (default 1e12), take D = (2/pi^2)^(1/3) (x log x)^(1/3) and y = sqrt(x), and print
  deficit = (6/pi^2) x sum_{p > D} p^-2        (sieve deficit from dropping the primes in (D, sqrt x]),
  T2      = #{q < p <= D primes : p q > y},     (bounded in the proof by pi(D)^2 / 2),
  T4      = #{p1 > p2 > p3 > p4, all <= D : p1 p2 p3 <= y < p1 p2 p3 p4},
and the ratio (deficit + T2 + T4) / (x^(2/3) / (log x)^(4/3)), to compare with C = 27 / (2^(1/3) pi^(4/3)) ~ 4.66.
Standard library only. x = 1e12 takes a few seconds; larger x is much slower (T4 loops over prime triples).
"""
import bisect
import math
import sys


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(n + 1) if sieve[i]]


def main():
    x = float(sys.argv[1]) if len(sys.argv) > 1 else 1e12
    y = math.sqrt(x)
    L = math.log(x)
    D = int(round((2 / math.pi ** 2) ** (1 / 3) * (x * L) ** (1 / 3)))
    tail_cut = 50 * D
    ps = primes_upto(tail_cut)
    deficit = 6 / math.pi ** 2 * x * (sum(1.0 / (p * p) for p in ps if p > D) + 1.0 / (tail_cut * math.log(tail_cut)))
    pd = [p for p in ps if p <= D]
    # T2: for each p, count primes q < p with q > y / p
    T2 = 0
    for i, p in enumerate(pd):
        lo = bisect.bisect_right(pd, y / p, 0, i)
        T2 += i - lo
    # T4: p1 > p2 > p3 > p4 with e = p1 p2 p3 <= y and p4 > y / e (p4 < p3)
    T4 = 0
    for a, p1 in enumerate(pd):
        for b in range(a):
            p2 = pd[b]
            if p1 * p2 * 2 > y:
                break
            for c in range(b):
                p3 = pd[c]
                e = p1 * p2 * p3
                if e > y:
                    break
                lo = bisect.bisect_right(pd, y / e, 0, c)
                T4 += c - lo
    unit = x ** (2 / 3) / L ** (4 / 3)
    C = 27 / (2 ** (1 / 3) * math.pi ** (4 / 3))
    print(f"x={x:.0e}: D={D}, deficit={deficit:.3e}, T2={T2:.3e} (pi(D)^2/2={len(pd) ** 2 / 2:.3e}), T4={T4:.3e}")
    print(f"(deficit+T2+T4)/(x^(2/3)/log^(4/3) x) = {(deficit + T2 + T4) / unit:.2f}   (asymptotic constant C = {C:.2f})")


if __name__ == "__main__":
    main()
