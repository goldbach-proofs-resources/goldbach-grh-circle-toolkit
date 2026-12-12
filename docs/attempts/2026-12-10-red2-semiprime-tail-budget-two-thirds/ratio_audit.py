"""Layer counts for L-goldbach-red2-semiprime-tail-budget-two-thirds.

For each even N given on the command line, enumerate the central primes
p in (N/3, 2N/3) whose complement n = N - p satisfies N < minFac(n)^5,
and split them by Omega(n) (number of prime factors with multiplicity).
T2' counts the semiprime layer whose smaller factor q has q^1000 > N^201,
i.e. the frozen target set `semi N`.  All conditions are evaluated exactly
in integers, following the frozen statement.

Usage: python ratio_audit.py NMAX N1 [N2 ...]   (NMAX >= max Ni)
"""
from __future__ import annotations

import argparse


def smallest_prime_factors(nmax: int) -> list[int]:
    spf = [0] * (nmax + 1)
    for i in range(2, int(nmax**0.5) + 1):
        if spf[i] == 0:
            for j in range(i * i, nmax + 1, i):
                if spf[j] == 0:
                    spf[j] = i
    for i in range(2, nmax + 1):
        if spf[i] == 0:
            spf[i] = i
    return spf


def layer_counts(N: int, spf: list[int]) -> tuple[int, int, int, int, int, int]:
    lo, hi = N // 3 + 1, (2 * N - 1) // 3
    C = A1 = A2 = T2p = A3 = A4 = 0
    for p in range(lo, hi + 1):
        if spf[p] != p:
            continue
        n = N - p
        if n < 2 or spf[n] ** 5 <= N:
            continue
        C += 1
        q, m, k = spf[n], n, 0
        while m > 1:
            m //= spf[m]
            k += 1
        if k == 1:
            A1 += 1
        elif k == 2:
            A2 += 1
            if q**1000 > N**201:
                T2p += 1
        elif k == 3:
            A3 += 1
        else:
            A4 += 1
    return C, A1, A2, T2p, A3, A4


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("nmax", type=int, help="sieve limit, at least the largest N")
    ap.add_argument("N", type=int, nargs="+", help="even integers to audit")
    args = ap.parse_args()
    spf = smallest_prime_factors(args.nmax)
    print("N |C| A1 A2 T2' A3 A4 T2'/|C| A1/|C|")
    for N in args.N:
        C, A1, A2, T2p, A3, A4 = layer_counts(N, spf)
        print(f"{N} {C} {A1} {A2} {T2p} {A3} {A4} {T2p / C:.4f} {A1 / C:.4f}")


if __name__ == "__main__":
    main()
