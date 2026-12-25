# Check: for squarefree P and threshold y, with D-set = {d = p1>p2>...>pr : p1...pm <= y for all ODD m},
#   (a) 1[P=1] <= sum_{d|P, d in D} mu(d);
#   (b) every d in D with d > y has even length r and p1...p_{r-1} <= y < d (so mu(d) = +1).
import random, itertools, math
pr = [p for p in range(2, 120) if all(p % q for q in range(2, int(p**.5)+1))]
def inD(ps, y):  # ps sorted decreasing
    prod = 1
    for m, p in enumerate(ps, 1):
        prod *= p
        if m % 2 == 1 and prod > y: return False
    return True
rng = random.Random(0); bad = 0; checked = 0
for trial in range(20000):
    k = rng.randint(0, 7)
    P = sorted(rng.sample(pr, k), reverse=True)
    y = rng.choice([10, 50, 100, 500, 1000, 5000, 10**4, 10**5])
    s = 0
    for r in range(k+1):
        for sub in itertools.combinations(P, r):  # combinations preserve decreasing order
            if inD(sub, y):
                s += (-1)**r
                d = math.prod(sub)
                if d > y:
                    ok = (r % 2 == 0) and math.prod(sub[:-1]) <= y
                    if not ok: bad += 1
    if s < (1 if k == 0 else 0): bad += 1
    checked += 1
print("checked", checked, "violations", bad)
