"""Rational certificates for the mean and Fourier cost of a positive majorant.

See research_handoff/reports/blaschke_envelope.md for the construction.
The program certifies rates, without constructing a high-degree polynomial.
Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
"""
import argparse
import json
from fractions import Fraction as Q
from math import comb, factorial


EXAMPLE = {
    "base": 3, "threshold": "1/2",
    "roots": ["-1/4", "1/4"], "weights": ["1/10", "1/10"],
    "tangents": ["-1/2", 0, "1/2"],
    "witnesses": [[1], [1], [1]],
}


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (str, int, Q)):
        raise ValueError("use integers or rational strings")
    return Q(x)


def log_interval(x):
    """Enclose log(x) for a positive rational by range reduction."""
    if x <= 0:
        raise ValueError("positive log argument required")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    u = x / Q(2)**e
    if u < 1:
        u *= 2
        e -= 1

    def core(t):
        v = (t - 1) / (t + 1)
        low = 2 * sum(v**j / j for j in range(1, 43, 2))
        return low, low + 2*v**43 / (43*(1-v*v))

    a, b = core(u)
    l, h = core(Q(2))
    return a + min(e*l, e*h), b + max(e*l, e*h)


def round_up(value, unit=10**13):
    return Q(-((-value * unit) // 1), unit)


def upper_rate(base, slope, witness):
    """Upper transfer bound for a single cosine, including all residual modes."""
    w = list(map(rational, witness))
    if not 1 <= len(w) <= 33 or w[0] != 1 or abs(slope) > 2:
        raise ValueError("need w[0]=1, degree at most 32 and absolute slope at most 2")
    mass = 1 + 2 * sum(map(abs, w[1:]), Q(0))
    if mass >= 2:
        raise ValueError("positive witness lower bound required")
    degree = 24
    # Laurent expansion of the Taylor polynomial of exp(slope*cos).
    c = {k: sum((slope/2)**j * comb(j, (j-k)//2) / factorial(j)
                for j in range(abs(k), degree+1, 2))
         for k in range(-degree, degree+1)}
    width = len(w)-1

    def z(k):
        return sum(c.get(base*k-j, 0)*w[abs(j)] for j in range(-width, width+1))

    center = z(0)
    last = max(width, (degree + width)//base)
    residual = 2 * sum(abs(z(k) - center*(w[k] if k <= width else 0))
                       for k in range(1, last+1))
    error = 8 * abs(slope)**(degree+1) / factorial(degree+1)
    return round_up(center + (residual + error*mass)/(2-mass))


def verify(base, threshold, roots, weights, tangents, witnesses):
    """Return outward-rounded bounds in natural logarithms per digit."""
    if type(base) is not int or base < 2:
        raise ValueError("integer base >= 2 required")
    if not all(isinstance(x, list) for x in (roots, weights, tangents, witnesses)):
        raise ValueError("roots, weights, tangents and witnesses must be arrays")
    if not all(isinstance(w, list) for w in witnesses):
        raise ValueError("each witness must be an array")
    s = rational(threshold)
    a, w, t = [list(map(rational, seq)) for seq in (roots, weights, tangents)]
    if not (0 < len(a) == len(w) and len(t) == len(witnesses) == len(a)+1
            and -1 < s < 1 and a == sorted(set(a))
            and all(-1 < r < s for r in a) and all(u > 0 for u in w)):
        raise ValueError("invalid root geometry, weights or list lengths")

    def factor(x, r):
        return (x-r)/(1-r*x)

    cost = -sum(u*log_interval(factor(s, r))[0] for r, u in zip(a, w))
    rows = []
    for x, left, right, witness in zip(t, [-1]+a, a+[1], witnesses):
        if not left < x < right:
            raise ValueError("one interior tangent per component required")
        slope = sum(u*(1/(x-r) + r/(1-r*x)) for r, u in zip(a, w))
        rho = upper_rate(base, slope, witness)
        g = sum(u*log_interval(abs(factor(x, r)/factor(s, r)))[1] for r, u in zip(a, w))
        gain = slope*x - g - log_interval(rho)[1]
        rows.append({"slope": str(slope), "rate_upper": str(rho),
                     "decay_lower": str(-round_up(-gain))})
    return {"cost_upper": str(round_up(cost)),
            "decay_lower": str(min(Q(row["decay_lower"]) for row in rows)),
            "components": rows}


def self_test():
    def require(ok):
        if not ok:
            raise ArithmeticError("self-test failed")

    demo = verify(**EXAMPLE)
    require(Q(demo["decay_lower"]) > Q(1, 20))
    require(Q(demo["cost_upper"]) < Q(1, 5))
    require(demo["components"][1]["rate_upper"] == "1")
    # When the slope vanishes, high witness modes can still contribute.
    require(upper_rate(64, Q(0), [1, "1/4"]) == 2)
    require(upper_rate(2, Q(1, 2), [1]) > 1)
    require(log_interval(Q(1)) == (0, 0))
    lo, hi = log_interval(Q(1, 2))
    require(-Q(70, 100) < lo <= hi < -Q(69, 100))
    for patch in ({"base": True}, {"threshold": 0.5}, {"weights": [1, 0]},
                  {"roots": [0, 0]}, {"roots": [0, "1/2"]},
                  {"tangents": [-1, 0, 1]}, {"weights": [10, 10]},
                  {"witnesses": [[1], [1]]}, {"witnesses": [[1], [1, "1/2"], [1]]}):
        try:
            verify(**{**EXAMPLE, **patch})
        except ValueError:
            continue
        raise ArithmeticError("accepted an invalid example")
    print("self-test passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group()
    opts.add_argument("--spec", help="JSON object with the same fields as --example")
    opts.add_argument("--example", action="store_true", help="print the input data")
    opts.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        spec = EXAMPLE if args.spec is None else json.loads(args.spec)
        print(json.dumps(EXAMPLE if args.example else verify(**spec), indent=2))
    except (ArithmeticError, TypeError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
