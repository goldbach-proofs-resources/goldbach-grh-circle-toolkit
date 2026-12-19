"""Two-sided rational witnesses for weighted expanding circle maps.

Run without arguments for a worked example. Supply cosine coefficients in
increasing order starting at cos(2*pi*x), for example --cos 1/3 -0.1.
Only the standard library is required. See the accompanying report for the
normalization and the proof that finite witnesses bound all moment lengths.

Copyright (c) 2026 ZanyDReam, Apache-2.0. OpenAI Codex assisted.
"""
import argparse
from fractions import Fraction as Q
import json
from math import factorial
import sys


def multiply(a, b):
    result = {}
    for i, u in a.items():
        for j, v in b.items():
            result[i+j] = result.get(i+j, Q(0)) + u*v
    return result


def exponential(cosine, degree):
    """Fourier coefficients of the Taylor polynomial and a uniform error."""
    if not cosine or not 0 <= degree <= 64 or len(cosine) > 8:
        raise ValueError("use 1 to 8 coefficients and a Taylor degree in [0,64]")
    c = tuple(map(Q, cosine))
    radius = sum(map(abs, c))
    if radius > 2:
        raise ValueError("sum of absolute cosine coefficients exceeds 2")
    potential = {s*i: a/2 for i, a in enumerate(c, 1) for s in (-1, 1)}
    power = {0: Q(1)}
    poly = power.copy()
    for j in range(1, degree+1):
        power = multiply(power, potential)
        for k, v in power.items():
            poly[k] = poly.get(k, Q(0)) + v/factorial(j)
    return poly, 8*radius**(degree+1)/factorial(degree+1)


def transfer(poly, w, base):
    if type(base) is not int or base < 2:
        raise ValueError("the integer expansion base must be at least two")
    sym = {s*k: x for k, x in enumerate(w) for s in (-1, 1)}
    return {k//base: v for k, v in multiply(poly, sym).items() if k % base == 0}


def propose(cosine, base, degree, width, rounds):
    """A heuristic only. No convergence assertion is needed for the certificate."""
    if not 0 <= width <= 32 or not 0 <= rounds <= 100:
        raise ValueError("use width in [0,32] and rounds in [0,100]")
    poly, _ = exponential(cosine, degree)
    w = [Q(1)] + [Q(0)]*width
    scale = 10**12
    for _ in range(rounds):
        z = transfer(poly, w, base)
        if z[0] <= 0:
            raise ValueError("nonpositive normalization")
        w = [Q(round(scale*z.get(k, Q(0))/z[0]), scale) for k in range(width+1)]
    return w


def check(cosine, base, degree, witness):
    """Rebuild all frequencies and return positive rational moment bounds."""
    w = tuple(map(Q, witness))
    if not w or w[0] != 1:
        raise ValueError("the constant coefficient of the witness must be one")
    mass = 1 + 2*sum((abs(x) for x in w[1:]), Q(0))
    if mass >= 2:
        raise ValueError("the Fourier mass does not certify strict positivity")
    poly, error = exponential(cosine, degree)
    z = transfer(poly, w, base)
    center = z[0]
    # Include frequencies above the proposal cutoff, and witness frequencies
    # that have no matching transfer coefficient.
    last = max(max(z), len(w)-1)
    defect = 2*sum((abs(z.get(k, 0)-center*(w[k] if k < len(w) else 0))
                    for k in range(1, last+1)), Q(0))
    radius = (defect + mass*error)/(2-mass)
    if center <= radius:
        raise ValueError("no positive lower rate certified by this witness")
    return {"lower_rate": center-radius, "upper_rate": center+radius,
            "weight_min": 2-mass, "weight_max": mass}


def self_test():
    for base in (2, 3, 7):
        exact = check([0], base, 0, [1])
        if any(x != 1 for x in exact.values()):
            raise ArithmeticError("zero potential")
    # With width zero, the second harmonic in the linear Taylor term
    # survives doubling, contributing 1/8 to the defect plus 1/16 error.
    tail = check([0, Q(1, 8)], 2, 1, [1])
    if (tail["lower_rate"], tail["upper_rate"]) != (Q(13, 16), Q(19, 16)):
        raise ArithmeticError("lost out-of-band coefficient")
    gap = check([0], 5, 0, [1, Q(1, 8)])
    if gap["lower_rate"] != Q(2, 3) or gap["upper_rate"] != Q(4, 3):
        raise ArithmeticError("lost witness frequency")
    for args in (([3], 2, 8, [1]), ([0], 1, 8, [1]), ([0], 2, 8, [1, Q(1, 2)]),
                 ([0], 2, 8, [0]), ([2], 2, 0, [1])):
        try:
            check(*args)
        except ValueError:
            continue
        raise ArithmeticError("invalid witness accepted")
    c = [Q(1, 3), Q(-1, 10)]
    witness = propose(c, 3, 16, 5, 12)
    bounds = check(c, 3, 16, witness)
    if not 1 < bounds["lower_rate"] <= bounds["upper_rate"] < Q(11, 10):
        raise ArithmeticError("two-harmonic test")
    print("PASS: exact, tail, support, rejection and mixed-sign tests")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cos", nargs="+", type=Q, default=[Q(1, 3), Q(-1, 10)])
    parser.add_argument("--base", type=int, default=3)
    parser.add_argument("--degree", type=int, default=16)
    parser.add_argument("--width", type=int, default=5)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--witness", nargs="+", type=Q, help="supply W_0,...,W_N and skip search")
    parser.add_argument("--self-test", action="store_true")
    # argparse treats negative fractions such as -3/7 as option names.
    # A leading blank is accepted by Fraction and keeps the argument a value.
    args = parser.parse_args([" " + x if x.startswith("-") and "/" in x else x
                              for x in sys.argv[1:]])
    if args.self_test:
        self_test()
        return
    try:
        w = args.witness if args.witness is not None else propose(
            args.cos, args.base, args.degree, args.width, args.rounds)
        bounds = check(args.cos, args.base, args.degree, w)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps({"base": args.base, "cos": list(map(str, args.cos)),
                      "degree": args.degree, "witness": list(map(str, w)),
                      **{name: str(value) for name, value in bounds.items()}}, indent=2))


if __name__ == "__main__":
    main()
