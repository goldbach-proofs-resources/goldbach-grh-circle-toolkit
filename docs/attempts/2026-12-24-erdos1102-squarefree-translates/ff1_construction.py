"""Check the Theorem FF1 construction (Erdos #1102 attempt record, function-field model).

Model: q odd prime, V = {f in F_q[T] : deg f < 3} (so x = q^3). For each a in F_q the line
R_a = {f in V : (T - a)^2 | N + f} has direction (T - a)^2. The construction takes N = -P (mod P^2) for
P = T - a with a in A = {0, ..., (q-1)/2 - 1} and N = +P (mod P^2) for a in B (the rest), i.e. R_a = {s_a P + t P^2}
with s_a = +1 on A and -1 on B. The script computes M = sum_f (r(f) - 1)_+ and the maximal multiplicity, and
checks M = floor(q^2 / 4) with every multiplicity <= 2 (Mantel's bound gives M <= floor(q^2 / 4)).
Standard library only.
"""
import sys


def check(q):
    def poly_mul(u, v):
        out = [0] * (len(u) + len(v) - 1)
        for i, ui in enumerate(u):
            for j, vj in enumerate(v):
                out[i + j] = (out[i + j] + ui * vj) % q
        return out

    count = {}
    half = (q - 1) // 2
    for a in range(q):
        P = [(-a) % q, 1]  # T - a, coefficients low to high
        P2 = poly_mul(P, P)  # degree 2
        s = 1 if a < half else -1
        base = [(s * c) % q for c in P] + [0]  # s * P as a degree < 3 polynomial
        for t in range(q):
            f = tuple((base[k] + t * P2[k]) % q for k in range(3))
            count[f] = count.get(f, 0) + 1
    M = sum(r - 1 for r in count.values() if r > 1)
    rmax = max(count.values())
    ok = M == q * q // 4 and rmax <= 2
    print(f"q={q}: M={M}, floor(q^2/4)={q * q // 4}, max multiplicity={rmax} -> {'ok' if ok else 'MISMATCH'}")
    return ok


if __name__ == "__main__":
    qs = [int(a) for a in sys.argv[1:]] or [5, 7, 11, 13, 17, 19, 101]
    results = [check(q) for q in qs]
    sys.exit(0 if all(results) else 1)
