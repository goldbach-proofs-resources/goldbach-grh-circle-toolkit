"""Exponent bookkeeping for Theorem G-infinity (Ginf-rev3.md section 7). Exponents of N_j; polylogs ignored.
Run: python3.11 -I params_ginf.py"""
import math
d4 = 0.0289
d5 = d4 * math.log(2)
cpi = 0.15 * d4                         # c'_inf
# class budgets: greedy n_q >= 0.79 q^2 ; half-primes n^B_p >= 0.39 p^2
kz = cpi / d4                           # 2k_j/z_j^2 -> c'/d4
greedy_killed = (4 / 3) * kz            # fraction of q^2 killed at q >= z_j
half_killed = (4 / 3) * kz / 2          # fraction of p^2 killed at a half-prime
nB = 0.5 - half_killed
# mass (per unit c'_inf * L_j): stage-j steps 1/0.79 ; old steps <= sum_i s_i * max(2/0.79, 1/0.39)/2 <= 1.282
cppi = cpi * (1 / 0.79 + max(2 / 0.79, 1 / 0.39) / 2)
a = d5 + cppi
eps = 1e-3
mtop = 1 - 3 * a - 5 * eps
sigma = 0.46
rho = sigma * mtop - 2 * a
kappa, beta, y = 0.045, 0.1, 0.035
lnz0 = 1000.0  # lnln A0 >= 1e3 (review B1); was 60
dp = 0.02                       # delta': (Bi)/(BN) split at M_C M_V = N_j^(1-dp)
ustar = mtop - (a + beta) / sigma  # where alpha(M_C/M_top)^sigma meets E_j
lnL = 1000.0
wk_lnratio = math.log(3.3) + sigma * (2 * lnL + 3 * math.log(lnL)) - math.log(sigma * (2 * lnL + 3 * math.log(lnL))) - lnL
g1_half = 1.8 * math.exp(-0.08 * lnz0) / (0.08 * lnz0)
checks = [
    ("budget greedy: n_q/q^2 >= 0.79", 1 - greedy_killed - 0.79),
    ("budget half: n^B_p/p^2 >= 0.39", nB - 0.39),
    ("n1  y - 2c''", y - 2 * cppi),
    ("n1' 0.66y - c''", 0.66 * y - cppi),
    ("n2  0.19 - a", 0.19 - a),
    ("n3  1 - d5 - 0.95", 1 - d5 - 0.95),
    ("n4s sigma*mtop - 2a - (1.5+sigma)y", sigma * mtop - 2 * a - (1.5 + sigma) * y),
    ("n5  beta - a - 1.5y", beta - a - 1.5 * y),
    ("s1  beta - a - kappa", beta - a - kappa),
    ("c6s rho - kappa", rho - kappa),
    ("o1  2a - (2d5 + 2mtop + 2beta + 3eps - 2)", 2 * a - (2 * d5 + 2 * mtop + 2 * beta + 3 * eps - 2)),
    ("b1  (1-a)/2 - beta", (1 - a) / 2 - beta),
    ("g1  1/8 - half-prime Rankin row", 1 / 8 - g1_half),
    ("g2  a/2 + 2.5eps - dp/2 - 2ln2/ln z0  [e_N<0]", a / 2 + 2.5 * eps - dp / 2 - 2 * math.log(2) / lnz0),
    ("bi  (1-sigma)(1-a-2eps) - a - 0.2  [(Bi) branching]", (1 - sigma) * (1 - a - 2 * eps) - a - 0.2),
    ("xi  (a-beta) - [(s/2)(u*-1) + 2eps - (2-s/2)dp]", (a - beta) - ((sigma / 2) * (ustar - 1) + 2 * eps - (2 - sigma / 2) * dp)),
    ("dp  dp - eps  [xi <= N^-0.019 in (E),(Bi)]", dp - eps),
    ("wK  1 - 2 sigma  [w_i = L^2 (ln L)^3]", 1 - 2 * sigma),
    ("xi2 (a-beta) - (0.73 mtop - 0.7534)  [xi^2, Y < N_i]", (a - beta) - (0.73 * mtop - 0.7534)),
    ("dpw a + 2eps - dp  [nu windows up to M_max^(j)]", a + 2 * eps - dp),
    ("sw  1/4 - sigma/2  [Rankin s=0.24 above N_i]", 0.25 - sigma / 2),
    ("wK' ln(ratio) of C0*sum q^(s-1) to L_i < 0 at ln L = 1e3", -wk_lnratio),
    ("sig 1/2 - sigma", 0.5 - sigma),
]
print(f"d5={d5:.5f} c'_inf={cpi:.5f} c''_inf={cppi:.5f} a_inf={a:.5f} mtop={mtop:.4f} rho_sigma={rho:.4f}")
print(f"half-prime Rankin row at ln z0={lnz0}: {g1_half:.5f}")
ok = True
for name, v in checks:
    ok &= v > 0
    print(f"{'OK ' if v > 0 else 'BAD'} {v:+.4f}  {name}")
print(f"density constant c'_inf*d4/4/4 = {cpi * d4 / 4 / 4:.3e}")
print("ALL OK" if ok else "SOME CONSTRAINT FAILS")
