# Degree-d FF model nondegeneracy witnesses. M_p : (a,b,i) in (Poly_<d)^3 -> F[T]/q2^2 x F[T]/q3^2 (dim 4d).
# (i) rank M_p = 3d for a random p;  (ii) intersection of Im M_{p_j} over NP random p equals I = span(i-columns), dim d.
import sys, random
q = int(sys.argv[1]); d = int(sys.argv[2]); ntrip = int(sys.argv[3]); NP = int(sys.argv[4])
def pmul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j] = (r[i+j] + x*y) % q
    return r
def pmod(f, m):
    f = list(f); dm = len(m)-1
    for k in range(len(f)-1, dm-1, -1):
        c = f[k] % q
        if c:
            for j in range(dm+1): f[k-dm+j] = (f[k-dm+j] - c*m[j]) % q
    return [x % q for x in (f[:dm] + [0]*dm)[:dm]]
def rref_rank(rows):
    M = [list(r) for r in rows]; rk = 0; nc = len(M[0])
    for c in range(nc):
        pr = next((i for i in range(rk, len(M)) if M[i][c] % q), None)
        if pr is None: continue
        M[rk], M[pr] = M[pr], M[rk]; inv = pow(M[rk][c], q-2, q); M[rk] = [(x*inv) % q for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % q:
                f = M[i][c]; M[i] = [(x - f*y) % q for x, y in zip(M[i], M[rk])]
        rk += 1
    return rk
def nullspace(A):  # A: list of rows (m x n); returns basis of {x : A x = 0}
    m = len(A); n = len(A[0]); M = [r[:] for r in A]; piv = []; rk = 0
    for c in range(n):
        pr = next((i for i in range(rk, m) if M[i][c] % q), None)
        if pr is None: continue
        M[rk], M[pr] = M[pr], M[rk]; inv = pow(M[rk][c], q-2, q); M[rk] = [(x*inv) % q for x in M[rk]]
        for i in range(m):
            if i != rk and M[i][c] % q:
                f = M[i][c]; M[i] = [(x - f*y) % q for x, y in zip(M[i], M[rk])]
        piv.append(c); rk += 1
    out = []
    for fc in [c for c in range(n) if c not in piv]:
        v = [0]*n; v[fc] = 1
        for r, pc in enumerate(piv): v[pc] = (-M[r][fc]) % q
        out.append(v)
    return out
def is_irred(f):  # brute: no factor of degree <= d/2 (small q*d only) -> use random monic and accept (witness need not be irreducible)
    return True
def rand_monic(): return [rng.randrange(q) for _ in range(d)] + [1]
def cols(p, T):
    q1, q2, q3 = T; m2 = pmul(q2, q2); m3 = pmul(q3, q3)
    p2 = pmul(p, p); s = pmul(q1, q1); z = [0]*(2*d); C = []
    for j in range(d):
        Tj = [0]*j + [1]
        C.append(pmod(pmul(Tj, p2), m2) + z)
    for j in range(d):
        Tj = [0]*j + [1]
        C.append(z + pmod(pmul(Tj, p2), m3))
    for j in range(d):
        Tj = [0]*j + [1]; v = pmul(Tj, s)
        C.append([(-x) % q for x in pmod(v, m2) + pmod(v, m3)])
    return C   # list of 3d column vectors of length 4d
rng = random.Random(11)
good = 0
for t in range(ntrip):
    T = [rand_monic() for _ in range(3)]
    ps = [rand_monic() for _ in range(NP)]
    ranks = [rref_rank(cols(p, T)) for p in ps]
    ok_i = all(r == 3*d for r in ranks)
    B = cols(ps[0], T)
    for p in ps[1:]:
        C = cols(p, T)
        A = [[B[i][k] for i in range(len(B))] + [(-C[j][k]) % q for j in range(len(C))] for k in range(4*d)]
        N = nullspace(A)
        B = [[sum(v[i]*B[i][k] for i in range(len(B))) % q for k in range(4*d)] for v in N]
        if not B: break
    dimI = rref_rank(B) if B else 0
    ok = ok_i and dimI == d
    good += ok
    print(f"  d={d} q={q} trial {t}: ranks={set(ranks)} (need {3*d}), dim of intersection={dimI} (need {d}) -> {'good' if ok else 'BAD'}", flush=True)
print(f"d={d}, q={q}: {good}/{ntrip} good witnesses")
