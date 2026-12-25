"""Exponent bookkeeping for Theorem G: final parameter set of theoremG-completion.md section 9.
All quantities are exponents of N; polylog factors are ignored. Run: python3.11 -I params_check.py"""
import math
d4 = 0.0289
d5 = d4 * math.log(2)            # delta_5 ~ 0.02003
cp = 0.3 * d4                    # c'
cpp = cp / 0.69                  # c'' (class budget n_q >= 0.69 q^2)
a = d5 + cpp                     # |R| >= N^(1-a) before tau
eps = 1e-3
mtop = 1 - 3 * a - 5 * eps       # log_N M_top
rho = mtop / 2 - 2 * a           # Rankin gain
kappa, beta, y = 0.045, 0.1, 0.035    # caps N^-kappa; Q1 = N^beta; Y = N^y
checks = [
    ("n1 crude F_V = N^c'' absorbed above Y: y - 2c''", y - 2 * cpp),
    ("n2 pathwise F_V = N^a absorbed above N^0.38: 0.19 - a", 0.19 - a),
    ("n3 static sups up to modulus N^0.38: 1 - d5 - 2.5*0.38", 1 - d5 - 2.5 * 0.38),
    ("n4 (S0') union, Rankin part: mtop/2 - 2a - 2y", mtop / 2 - 2 * a - 2 * y),
    ("n5 (S0') union, floor E = N^(a-beta): beta - a - 1.5y", beta - a - 1.5 * y),
    ("s1 (S1),(S2) vs floor E: beta - a - kappa", beta - a - kappa),
    ("c6 (S1),(S2) Rankin part: rho - kappa", rho - kappa),
    ("o1 Lemma O.1 large part: 2a - (2d5 + 2mtop + 2beta + 3eps - 2)", 2 * a - (2 * d5 + 2 * mtop + 2 * beta + 3 * eps - 2)),
    ("b1 Lemma B +1 piece: (1-a)/2 - beta", (1 - a) / 2 - beta),
]
print(f"delta5={d5:.5f} c'={cp:.5f} c''={cpp:.5f} a={a:.5f} log_N M_top={mtop:.4f} rho={rho:.4f}")
print(f"kappa={kappa} beta={beta} y={y}")
ok = True
for name, v in checks:
    ok &= v > 0
    print(f"{'OK ' if v > 0 else 'BAD'} {v:+.4f}  {name}")
print(f"final constant c'*d4/2 = {cp * d4 / 2:.4e}")
print("ALL OK" if ok else "SOME CONSTRAINT FAILS")
