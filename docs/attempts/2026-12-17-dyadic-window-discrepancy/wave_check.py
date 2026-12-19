"""Exact finite checks for shifted square waves, independent of the prime model.

The toy blocks have m=2,3 and include all dyadic widths up to sqrt(n), even
those below the logarithmic cutoff. These checks do not test asymptotic growth
or the unit bound for the large-m construction. Use integers a,b for a+b√2.
"""
from itertools import accumulate
from math import isqrt


def check(ok, *where):
    if not ok:
        raise ValueError(where)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(c, x):
    return c * x[0], c * x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + 2*b*d, a*d + b*c


def total(xs):
    a = b = 0
    for x, y in xs:
        a += x
        b += y
    return a, b


def bounded(x, cap):
    # Coefficientwise domination implies |a+b√2| ≤ cap[0]+cap[1]√2.
    return abs(x[0]) <= cap[0] and abs(x[1]) <= cap[1]


def wave(H, t):
    return 1 if 1 <= (t - H//4) % (2*H) <= H else -1


def correlation(H, q):
    # Sum over one period, not the mean. The reflection is at 1-q.
    r = (q + H//2) % (2*H)
    return 4*min(r, 2*H-r) - 2*H


def periodic_checks():
    widths = [2**j for j in range(2, 9)]
    shifts = layers = 0
    for H in widths:
        for K in widths:
            period = 2*max(H, K)
            f = [wave(H, t) for t in range(period)]
            g = [wave(K, t) for t in range(period)]
            for k in range(period):
                actual = sum(v*g[(-k-t) % period] for t, v in enumerate(f))
                check(actual == (correlation(H, k+1) if H == K else 0), H, K, k)
                shifts += 1
        for j in range(10):
            h = 2**j
            # The multiplicity of q=1+u+v with 0 ≤ u,v < h is min(q,2h-q).
            s = sum(min(q, 2*h-q)*correlation(H, q) for q in range(1, 2*h))
            check(s > 0 if h < H else s == 0, "sign", H, h)
            if 2*h == H:
                check(3*s == 2*H*(2*h*h+1), "half", H)
            layers += 1
    print(f"periods OK: {len(widths)**2} ordered pairs, {shifts} shifts, {layers} layers")


def block_check(m):
    B = 2**(4*m)
    n = 3*B
    hmax = 2**(isqrt(n).bit_length()-1)
    z = [(0, 0)]*(n+1)
    for p in range(2, m+1):
        b = 2**(4*p)
        # Common multiplier 2^m/(4 log 2) on every block, including older ones.
        # Thus log(b)/√H becomes p*√(2^(2m-j)) at H=2^j.
        weights = {}
        for j in range(p, 2*p+1):
            c = p * 2**((2*m-j)//2)
            weights[2**j] = (0, c) if j % 2 else (c, 0)
        for t in range(1, b+1):
            z[b+t] = total(scale(wave(H, t), w) for H, w in weights.items())
        check(total(z[b+1:2*b+1]) == (0, 0), "block mean", p)

    prefix = list(accumulate(z, add))
    support = [a for a in range(1, n+1) if z[a] != (0, 0)]
    if m > 2:
        check(any(a <= B//8 for a in support), "missing older block", m)
    # Direct S(n-j), using a prefix only for the inner b sum.
    sums = [total(mul(z[a], prefix[n-j-a]) for a in support if a <= n-j)
            for j in range(2*hmax)]
    check(n-2*hmax > 2*B+B//8, "separation", m)
    amp = total(weights.values())
    cap = mul(amp, amp)
    ideal, omitted = [], []

    def periodic(t):
        return z[B+1+(t-1) % B]

    for k in range(2*hmax-1):
        q = k+1
        full = total(scale((B//(2*H))*correlation(H, q), mul(w, w))
                     for H, w in weights.items())
        tail = total(mul(periodic(t), periodic(-t-k)) for t in range(B-k, B+1))
        diff = add(sums[k], scale(-1, sums[k+1]))
        check(add(diff, tail) == full, "coefficient", m, k)
        check(bounded(tail, scale(q, cap)), "boundary", m, k)
        ideal.append(full)
        omitted.append(tail)

    widths = [2**j for j in range(hmax.bit_length())]
    for h in widths:
        # Work with 2h L so there is no division or rounding.
        direct = add(scale(2, total(sums[:h])), scale(-1, total(sums[:2*h])))
        model = total(ideal[u+v] for u in range(h) for v in range(h))
        loss = total(omitted[u+v] for u in range(h) for v in range(h))
        check(add(direct, loss) == model, "layer", m, h)
        check(bounded(loss, scale(h**3, cap)), "layer boundary", m, h)
        check(model[1] == 0 and model[0] >= 0, "periodic sign", m, h)
    print(f"m={m} B={B} n={n} OK: {m-1} blocks, {len(ideal)} coefficients, "
          f"{len(widths)} direct layers h=1..{hmax}")


if __name__ == "__main__":
    periodic_checks()
    for exponent in (2, 3):
        block_check(exponent)
