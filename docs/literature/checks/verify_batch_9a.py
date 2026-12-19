#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 9A (10 classic pillars).

Pure Python 3.10+ stdlib only (no file I/O, no network, no os/sys/subprocess).
Every numerical or algebraic claim cited in the 10 Wave 9A digests is backed
by a real, non-tautological assertion.

Covers:
  1. riemann-1859-primzahlen
  2. dlvp-1899-zeta-zero-free & 4. vinogradov-1958-zeta-estimate
  3. hardy-littlewood-1924-partitio-v, 7. kaczorowski-perelli-pintz-1993-goldbach-short,
     & 10. lu-2010-goldbach-exceptional-set
  5. montgomery-1973-pair-correlation
  6. heath-brown-1982-generalized-vaughan
  8. green-tao-2008-primes-ap
  9. soundararajan-2009-mobius-partial
"""
from __future__ import annotations

import cmath
from decimal import Decimal
from fractions import Fraction
import math


def sieve_primes_and_spf(limit: int) -> tuple[list[int], list[int]]:
    """Return (sorted primes <= limit, smallest-prime-factor table spf[0..limit])."""
    spf = list(range(limit + 1))
    spf[0] = 0
    if limit >= 1:
        spf[1] = 1
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, limit + 1) if spf[i] == i]
    return primes, spf


def compute_mobius_and_von_mangoldt(limit: int, spf: list[int]) -> tuple[list[int], list[float]]:
    """Compute exact mu(n) and Lambda(n) for 0 <= n <= limit."""
    mu = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
    mu[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        if m % p == 0:
            mu[n] = 0
        else:
            mu[n] = -mu[m]
        # Check if n is a prime power p^k
        t = n
        while t % p == 0:
            t //= p
        if t == 1:
            lam[n] = math.log(p)
    return mu, lam


def compute_even_bernoulli(max_index: int) -> list[Fraction]:
    """Compute exact Bernoulli numbers B_0, B_1, ..., B_{max_index} via exact Fraction recurrence."""
    b: list[Fraction] = [Fraction(0)] * (max_index + 1)
    b[0] = Fraction(1)
    for m in range(1, max_index + 1):
        s = Fraction(0)
        for k in range(m):
            s += Fraction(math.comb(m + 1, k)) * b[k]
        b[m] = -s / Fraction(m + 1)
    return b


def complex_gamma(z: complex, bernoulli: list[Fraction]) -> complex:
    """High-precision complex Gamma(z) via recurrence shift + Stirling asymptotic series."""
    shift = 16
    w = z + shift
    log_g = (w - 0.5) * cmath.log(w) - w + 0.5 * math.log(2.0 * math.pi)
    inv_w2 = 1.0 / (w * w)
    pow_inv = 1.0 / w
    for k in range(1, 9):
        coeff = float(bernoulli[2 * k]) / (2 * k * (2 * k - 1))
        log_g += coeff * pow_inv
        pow_inv *= inv_w2
    g_w = cmath.exp(log_g)
    denom = 1.0 + 0.0j
    for j in range(shift):
        denom *= z + j
    return g_w / denom


def zeta_euler_maclaurin(s: complex, bernoulli: list[Fraction], n_cut: int = 40, m_terms: int = 10) -> complex:
    """Evaluate Riemann zeta(s) via Euler-Maclaurin summation (valid for Re(s) > 1 - 2*m_terms)."""
    total = sum(n ** (-s) for n in range(1, n_cut))
    n_pow = n_cut ** (-s)
    total += (n_cut * n_pow) / (s - 1.0) + 0.5 * n_pow
    rising = 1.0 + 0.0j
    inv_n2 = 1.0 / (n_cut * n_cut)
    term_n = n_pow / n_cut
    for k in range(1, m_terms + 1):
        if k == 1:
            rising = s
        else:
            rising *= (s + 2 * k - 3) * (s + 2 * k - 2)
        coeff = float(bernoulli[2 * k]) / math.factorial(2 * k)
        total += coeff * rising * term_n
        term_n *= inv_n2
    return total


def completed_xi(s: complex, bernoulli: list[Fraction]) -> complex:
    """Completed Riemann xi(s) = (1/2) * s * (s - 1) * pi^{-s/2} * Gamma(s/2) * zeta(s)."""
    return 0.5 * s * (s - 1.0) * (math.pi ** (-0.5 * s)) * complex_gamma(0.5 * s, bernoulli) * zeta_euler_maclaurin(s, bernoulli)


def principal_li(x: float) -> float:
    """Compute principal-value logarithmic integral li(x) = li(2) + int_2^x dt / log(t) via Simpson."""
    # Exact Euler-Mascheroni constant gamma via series li(2) = gamma + log(log 2) + sum_{k>=1} (log 2)^k / (k * k!)
    gamma_em = 0.5772156649015328606
    l2 = math.log(2.0)
    li2 = gamma_em + math.log(l2)
    p = l2
    fact = 1.0
    for k in range(1, 35):
        if k > 1:
            p *= l2
            fact *= k
        li2 += p / (k * fact)
    # Composite Simpson on [2, x] with step <= 0.1
    steps = max(400, int((x - 2.0) / 0.05))
    if steps % 2 == 1:
        steps += 1
    h = (x - 2.0) / steps
    acc = 1.0 / math.log(2.0) + 1.0 / math.log(x)
    for j in range(1, steps):
        t = 2.0 + j * h
        acc += (4.0 if j % 2 == 1 else 2.0) / math.log(t)
    return li2 + (h / 3.0) * acc


def verify_1_riemann_1859(primes: list[int], bernoulli: list[Fraction]) -> None:
    """Riemann (1859): functional equation xi(s) = xi(1-s), first zero, and J(x) vs li(x)."""
    # Sanity checks on Bernoulli numbers and complex Gamma
    assert bernoulli[2] == Fraction(1, 6)
    assert bernoulli[4] == Fraction(-1, 30)
    assert bernoulli[6] == Fraction(1, 42)
    assert abs(complex_gamma(1.0 + 0j, bernoulli) - 1.0) < 1e-13
    assert abs(complex_gamma(0.5 + 0j, bernoulli) - math.sqrt(math.pi)) < 1e-13
    # Reflection identity |Gamma(1/2 + it)|^2 = pi / cosh(pi t)
    for t_val in (1.0, 2.5):
        g_half = complex_gamma(0.5 + 1j * t_val, bernoulli)
        assert abs(abs(g_half) ** 2 - math.pi / math.cosh(math.pi * t_val)) < 1e-12

    # Known exact values of zeta(s)
    z2 = zeta_euler_maclaurin(2.0 + 0j, bernoulli)
    z4 = zeta_euler_maclaurin(4.0 + 0j, bernoulli)
    z0 = zeta_euler_maclaurin(0.0 + 0j, bernoulli)
    zm1 = zeta_euler_maclaurin(-1.0 + 0j, bernoulli)
    assert abs(z2 - (math.pi ** 2) / 6.0) < 1e-13
    assert abs(z4 - (math.pi ** 4) / 90.0) < 1e-13
    assert abs(z0 - (-0.5)) < 1e-12
    assert abs(zm1 - (-1.0 / 12.0)) < 1e-12

    # Functional equation xi(s) == xi(1-s) at nontrivial complex points
    test_points = [0.3 + 5.0j, 0.7 + 14.134725j, 0.25 + 21.02204j]
    max_rel_err = 0.0
    for s in test_points:
        lhs = completed_xi(s, bernoulli)
        rhs = completed_xi(1.0 - s, bernoulli)
        rel_err = abs(lhs - rhs) / max(abs(lhs), abs(rhs), 1e-30)
        max_rel_err = max(max_rel_err, rel_err)
        assert rel_err < 1e-11, f"Functional equation mismatch at {s}: rel_err={rel_err}"

    # First nontrivial zero rho_1 = 1/2 + 14.134725141734693i & sign change of real xi(1/2 + it)
    t1 = 14.134725141734693
    z_rho1 = zeta_euler_maclaurin(0.5 + 1j * t1, bernoulli)
    assert abs(z_rho1) < 1e-10, f"Expected |zeta(rho_1)| < 1e-10, got {abs(z_rho1)}"
    xi_lo = completed_xi(0.5 + 14.13j, bernoulli)
    xi_hi = completed_xi(0.5 + 14.14j, bernoulli)
    assert abs(xi_lo.imag) < 1e-12 and abs(xi_hi.imag) < 1e-12
    assert xi_lo.real * xi_hi.real < 0.0, "xi(1/2 + it) must change sign across t_1 = 14.134725..."

    # Riemann prime-power function J(x) = sum_{k>=1} (1/k) pi(x^{1/k}) vs li(x)
    def pi_count(y: float) -> int:
        # primes is sorted; count primes <= floor(y)
        hi = int(math.floor(y + 1e-12))
        lo_idx, hi_idx = 0, len(primes)
        while lo_idx < hi_idx:
            mid = (lo_idx + hi_idx) // 2
            if primes[mid] <= hi:
                lo_idx = mid + 1
            else:
                hi_idx = mid
        return lo_idx

    def riemann_j(x: int) -> float:
        total = 0.0
        k = 1
        while (1 << k) <= x:
            total += pi_count(x ** (1.0 / k)) / k
            k += 1
        return total

    j_stats: list[tuple[int, int, float, float]] = []
    for x in (100, 1000, 10000):
        px = pi_count(float(x))
        jx = riemann_j(x)
        lix = principal_li(float(x))
        assert abs(jx - lix) < abs(px - lix), f"J({x}) should be closer to li({x}) than pi({x})"
        assert abs(jx - lix) < math.sqrt(x), f"|J({x}) - li({x})| unexpectedly large"
        j_stats.append((x, px, jx, lix))
    assert j_stats[0][1] == 25 and j_stats[1][1] == 168 and j_stats[2][1] == 1229

    print(
        f"[PASS 1] Riemann (1859): xi(s)=xi(1-s) verified at 3 nontrivial points (max rel err {max_rel_err:.2e}); "
        f"|zeta(1/2+14.13472514i)|={abs(z_rho1):.2e} with sign change across [14.13,14.14]; "
        f"J(100)={j_stats[0][2]:.4f} vs li={j_stats[0][3]:.4f}, "
        f"J(1000)={j_stats[1][2]:.4f} vs li={j_stats[1][3]:.4f}, "
        f"J(10000)={j_stats[2][2]:.4f} vs li={j_stats[2][3]:.4f}."
    )


def verify_2_4_dlvp_1899_and_vinogradov_1958(bernoulli: list[Fraction]) -> None:
    """de la Vallee Poussin (1899) 3-4-1 trigonometric inequality & Vinogradov (1958) crossover."""
    # Exact algebraic check in c = cos(theta): 3 + 4c + (2c^2 - 1) == 2(1 + c)^2
    # Polynomial coefficients [const, c, c^2]
    lhs_poly = [Fraction(3) + Fraction(-1), Fraction(4), Fraction(2)]
    rhs_poly = [Fraction(2), Fraction(4), Fraction(2)]
    assert lhs_poly == rhs_poly

    # Grid check on 10,001 points in [0, 2*pi]
    n_grid = 10000
    min_val = float("inf")
    for k in range(n_grid + 1):
        theta = 2.0 * math.pi * k / n_grid
        val = 3.0 + 4.0 * math.cos(theta) + math.cos(2.0 * theta)
        exact = 2.0 * (1.0 + math.cos(theta)) ** 2
        assert abs(val - exact) < 1e-14
        assert val >= -1e-15
        if val < min_val:
            min_val = val
    assert abs(min_val) < 1e-14  # attained at theta = pi

    # Direct Euler-product verification: |zeta(sigma)^3 * zeta(sigma+it)^4 * zeta(sigma+2it)| >= 1 for sigma > 1
    min_prod = float("inf")
    for sigma in (1.05, 1.1, 1.25):
        z_s = zeta_euler_maclaurin(complex(sigma, 0.0), bernoulli)
        for t_val in (5.0, 14.134725, 21.022):
            z_1 = zeta_euler_maclaurin(complex(sigma, t_val), bernoulli)
            z_2 = zeta_euler_maclaurin(complex(sigma, 2.0 * t_val), bernoulli)
            prod_abs = (abs(z_s) ** 3) * (abs(z_1) ** 4) * abs(z_2)
            assert prod_abs >= 1.0 - 1e-12, f"3-4-1 zeta product < 1 at sigma={sigma}, t={t_val}: {prod_abs}"
            min_prod = min(min_prod, prod_abs)

    # Zero-free region width crossover: classical 1/(R1 * log t) vs Vinogradov-Korobov 1/(R2 * (log t)^{2/3} (log log t)^{1/3})
    r_dlvp = 30.4679
    r_mty = 5.558691
    r_bellotti = 54.004
    assert r_mty < r_dlvp

    def width_classical(log_t: float, r_const: float) -> float:
        return 1.0 / (r_const * log_t)

    def width_vk(log_t: float, r_const: float) -> float:
        return 1.0 / (r_const * (log_t ** (2.0 / 3.0)) * (math.log(log_t) ** (1.0 / 3.0)))

    # At log t = 100, modern classical beats VK; at log t = 10,000, VK beats modern classical
    assert width_classical(100.0, r_mty) > width_vk(100.0, r_bellotti)
    assert width_vk(10000.0, r_bellotti) > width_classical(10000.0, r_mty)

    # Exact bisection for zero-free width crossover log(t*) where width_classical(log t*, r_mty) == width_vk(log t*, r_bellotti)
    lo, hi = 100.0, 20000.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if width_classical(mid, r_mty) > width_vk(mid, r_bellotti):
            lo = mid
        else:
            hi = mid
    log_t_star = 0.5 * (lo + hi)
    assert 8200.0 < log_t_star < 8400.0, f"Unexpected crossover log(t*)={log_t_star}"

    # PNT error-term decay crossover: classical exp(-a * (log x)^{1/2}) vs VK exp(-c * (log x)^{3/5} (log log x)^{-1/5})
    assert Fraction(3, 5) > Fraction(1, 2)
    # Using illustrative modern constants: classical a = 0.8274 (Johnston-Yang 2023), VK c = 0.2098 (Ford 2002)
    a_cl = 0.8274
    c_vk = 0.2098

    def neg_log_err_cl(log_x: float) -> float:
        return a_cl * math.sqrt(log_x)

    def neg_log_err_vk(log_x: float) -> float:
        return c_vk * (log_x ** 0.6) * (math.log(log_x) ** (-0.2))

    # At log x = 1000, classical decay beats VK; at log x = 10^9, VK decay dominates classical
    assert neg_log_err_cl(1000.0) > neg_log_err_vk(1000.0)
    assert neg_log_err_vk(1e9) > neg_log_err_cl(1e9)
    lo_x, hi_x = 1e3, 1e9
    for _ in range(80):
        mid = math.sqrt(lo_x * hi_x)
        if neg_log_err_cl(mid) > neg_log_err_vk(mid):
            lo_x = mid
        else:
            hi_x = mid
    log_x_star = math.sqrt(lo_x * hi_x)
    assert 3.0e8 < log_x_star < 4.0e8, f"Unexpected PNT decay crossover log(x*)={log_x_star}"

    print(
        f"[PASS 2 & 4] dlVP (1899) & Vinogradov (1958): 3+4cos+cos2=2(1+cos)^2 exact & >=0 on 10,001 pts; "
        f"min |zeta^3 zeta_1^4 zeta_2|={min_prod:.4f} >= 1; "
        f"zero-free crossover (MTY 5.558691 vs Bellotti 54.004) at log(t*)={log_t_star:.1f}; "
        f"PNT decay crossover (0.8274 vs 0.2098) at log(x*)={log_x_star:.2e}."
    )


def verify_3_7_10_goldbach_exceptional_ladder(primes: list[int], prime_set: set[int]) -> None:
    """Hardy-Littlewood (1924), KPP (1993/1995), & Lu (2010): exponent ladder, r_2(2n)>0, short-interval variance."""
    # Exact rational & Decimal verification of the binary Goldbach exceptional-set exponent ladder
    ladder_frac = [
        ("trivial", Fraction(1, 1)),
        ("Chen-Pan 1980", Fraction(99, 100)),
        ("Li 2000", Fraction(914, 1000)),
        ("Lu 2010", Fraction(879, 1000)),
        ("Pintz 2018", Fraction(72, 100)),
        ("Pintz-Althofer 2026 (quasi-RH)", Fraction(7, 12)),
        ("Hardy-Littlewood 1924 / Goldston 1992 (GRH)", Fraction(1, 2)),
        ("Alpha Squared 2026 (GRH)", Fraction(69, 200)),
    ]
    for i in range(len(ladder_frac) - 1):
        assert ladder_frac[i][1] > ladder_frac[i + 1][1], (ladder_frac[i], ladder_frac[i + 1])

    # Cross-check exact decimal representations
    assert Decimal("1") > Decimal("0.879") > Decimal("0.72") > Decimal("0.5") > Decimal("0.345")
    assert Fraction(Decimal("0.879")) == Fraction(879, 1000)
    assert Fraction(Decimal("0.345")) == Fraction(69, 200)

    # Exact binary Goldbach verification on ALL even integers 4 <= 2n <= 20,000
    x_max = 20000
    log_p = {p: math.log(p) for p in primes if p <= x_max}
    # Compute twin-prime constant C_2 = prod_{p > 2} (1 - 1/(p-1)^2) up to 20,000
    c2_val = 1.0
    for p in primes:
        if 2 < p <= x_max:
            c2_val *= 1.0 - 1.0 / ((p - 1) ** 2)
    assert 0.66016 < c2_val < 0.66017

    # Compute r_2(2n) (unordered prime pairs p <= q) and weighted G(2n) = sum_{p+q=2n} log(p) log(q) (ordered)
    exceptions = 0
    min_r2_from_1000 = 10**9
    argmin_r2 = 0
    r2_at_1000 = 0
    g_vals: dict[int, float] = {}
    s2_vals: dict[int, float] = {}

    # Factor odd prime divisors via precomputed sieve for S_2(2n)
    odd_prime_factors: list[list[int]] = [[] for _ in range(x_max + 1)]
    for p in primes:
        if p == 2:
            continue
        if p > x_max:
            break
        for m in range(p, x_max + 1, p):
            odd_prime_factors[m].append(p)

    global_var = 0.0
    for even_n in range(4, x_max + 1, 2):
        r2_unord = 0
        g_sum = 0.0
        half = even_n // 2
        for p in primes:
            if p > half:
                break
            q = even_n - p
            if q in prime_set:
                r2_unord += 1
                lp_lq = log_p[p] * log_p[q]
                g_sum += lp_lq if p == q else 2.0 * lp_lq
        if r2_unord == 0:
            exceptions += 1
        if even_n == 1000:
            r2_at_1000 = r2_unord
        if even_n >= 1000 and r2_unord < min_r2_from_1000:
            min_r2_from_1000 = r2_unord
            argmin_r2 = even_n

        s2 = 2.0 * c2_val
        for p in odd_prime_factors[even_n]:
            s2 *= (p - 1.0) / (p - 2.0)
        g_vals[even_n] = g_sum
        s2_vals[even_n] = s2
        diff = g_sum - even_n * s2
        global_var += diff * diff

    assert exceptions == 0, f"Found {exceptions} Goldbach exceptions <= {x_max}"
    assert r2_at_1000 == 28, f"Expected r_2(1000)=28, got {r2_at_1000}"
    assert min_r2_from_1000 >= 15, f"Unexpectedly small min r_2 on [1000,20000]: {min_r2_from_1000} at {argmin_r2}"
    # Global L^2 variance vs HL 1924 / Goldston 1992 GRH envelope X^{5/2} (log X)^3
    grh_env = (x_max ** 2.5) * (math.log(x_max) ** 3)
    assert global_var < 0.01 * grh_env, f"Global variance unexpectedly high: {global_var} vs {grh_env}"

    # Short-interval variance scaling around N = 10,000 for H in {200, 500, 1000, 2000}
    n_base = 10000
    short_stats: list[tuple[int, float, float]] = []
    for h_win in (200, 500, 1000, 2000):
        # L^2 variance in [N, N+H] divided by (N^2 * H) measures normalized fluctuation per even integer
        var_h = sum((g_vals[m] - m * s2_vals[m]) ** 2 for m in range(n_base, n_base + h_win + 1, 2))
        n_evens = h_win // 2 + 1
        rms_rel = math.sqrt(var_h / n_evens) / (n_base * 2.0 * c2_val)
        # In pure L^2 short-interval bounds (KPP 1993/1995), E(N, H) <= V(N, H) / (c N^2) << H^{1/2} (log N)^c
        implied_e_bound = var_h / ((0.5 * n_base * 2.0 * c2_val) ** 2)
        assert rms_rel < 0.15, f"Short-interval relative RMS too large at H={h_win}: {rms_rel}"
        assert implied_e_bound < h_win ** 0.5 * (math.log(n_base) ** 2)
        short_stats.append((h_win, rms_rel, implied_e_bound))

    # Monotonicity of total short-interval variance with H
    assert short_stats[0][2] < short_stats[1][2] < short_stats[2][2] < short_stats[3][2]

    print(
        f"[PASS 3, 7 & 10] HL (1924), KPP (1993/95) & Lu (2010): 8-step exponent ladder verified "
        f"(1 > 0.99 > 0.914 > 0.879 > 0.72 > 7/12 > 0.5 > 0.345); "
        f"0 Goldbach exceptions on all 9,999 evens 4<=2n<=20,000 (min r_2 on [1000,20000]={min_r2_from_1000} at 2n={argmin_r2}); "
        f"global L^2 var/GRH_env={global_var / grh_env:.3e}; "
        f"short-interval rel-RMS at N=10^4, H=1000 is {short_stats[2][1]:.4f}."
    )


def verify_5_montgomery_1973() -> None:
    """Montgomery (1973): GUE pair-correlation Fourier transform & >= 2/3 simple zeros under RH."""
    # 1. Exact Fourier transform of delta(u) - sinc(pi u)^2 equals min(|alpha|, 1)
    # Numerically integrate int_{-U}^{U} (sin(pi u)/(pi u))^2 * cos(2 pi alpha u) du by Simpson's rule.
    # Tail bound: |int_{|u|>U} sinc(pi u)^2 cos(...) du| <= 2 int_U^infty du / (pi^2 u^2) = 2 / (pi^2 U).
    u_lim = 60.0
    steps = 24000  # step h = 0.0025 on [0, 60] (even, resolves 200 samples per unit period)
    h = u_lim / steps
    tail_bound = 2.0 / ((math.pi ** 2) * u_lim)

    def sinc_sq(u: float) -> float:
        if u == 0.0:
            return 1.0
        pu = math.pi * u
        s = math.sin(pu) / pu
        return s * s

    max_ft_err = 0.0
    for alpha in (0.0, 0.25, 0.5, 0.75, 1.0, 1.5):
        # Integral over [0, U] times 2 (even integrand)
        acc = sinc_sq(0.0) * 1.0 + sinc_sq(u_lim) * math.cos(2.0 * math.pi * alpha * u_lim)
        for j in range(1, steps):
            u = j * h
            w = 4.0 if j % 2 == 1 else 2.0
            acc += w * sinc_sq(u) * math.cos(2.0 * math.pi * alpha * u)
        int_sinc_sq = 2.0 * (h / 3.0) * acc
        ft_val = 1.0 - int_sinc_sq
        target = min(abs(alpha), 1.0)
        err = abs(ft_val - target)
        max_ft_err = max(max_ft_err, err)
        assert err < tail_bound + 1e-6, f"GUE FT mismatch at alpha={alpha}: {ft_val} vs {target}"

    # 2. Check integral of pair correlation density 1 - sinc(pi u)^2 on [-U, U] vs 2U - 1
    u_check = 50.0
    steps_c = 20000
    hc = u_check / steps_c
    acc_c = (1.0 - sinc_sq(0.0)) + (1.0 - sinc_sq(u_check))
    for j in range(1, steps_c):
        u = j * hc
        acc_c += (4.0 if j % 2 == 1 else 2.0) * (1.0 - sinc_sq(u))
    int_gue = 2.0 * (hc / 3.0) * acc_c
    assert abs(int_gue - (2.0 * u_check - 1.0)) < 2.0 / ((math.pi ** 2) * u_check) + 1e-6

    # 3. Exact simple-zero proportion >= 2/3 under RH via Fejer kernel (1 - |alpha|) on [-1, 1]
    # 2 * int_0^1 (1 - alpha) * alpha d(alpha) = 2 * (1/2 - 1/3) = 1/3
    int_linear = Fraction(2) * (Fraction(1, 2) - Fraction(1, 3))
    assert int_linear == Fraction(1, 3)
    # Sum of multiplicities / N(T) <= 1 + 1/3 = 4/3 => simple proportion >= 2 - 4/3 = 2/3
    mult_upper = Fraction(1) + int_linear
    simple_lower = Fraction(2) - mult_upper
    assert mult_upper == Fraction(4, 3)
    assert simple_lower == Fraction(2, 3)

    # Also verify exact closed form of the diagonal spike integral:
    # 2 * int_0^1 (1 - alpha) * T^{-2 alpha} * log(T) d(alpha) = 1 - (1 - T^{-2}) / (2 log T) -> 1
    for log_t in (20.0, 100.0):
        spike_val = 1.0 - (1.0 - math.exp(-2.0 * log_t)) / (2.0 * log_t)
        assert 0.97 < spike_val < 1.0
    assert abs((1.0 - (1.0 - math.exp(-200.0)) / 200.0) - 0.995) < 1e-9

    print(
        f"[PASS 5] Montgomery (1973): GUE Fourier identity 1 - F[sinc^2](alpha) = min(|alpha|,1) "
        f"verified at 6 alphas (max err {max_ft_err:.2e} < tail {tail_bound:.2e}); "
        f"int_{{-50}}^{{50}} (1 - sinc^2) = {int_gue:.5f} vs 99.0; "
        f"Fejer simple-zero bound 2 - (1 + 1/3) = {simple_lower}."
    )


def dirichlet_conv_int(a: list[int], b: list[int], limit: int) -> list[int]:
    """Exact integer Dirichlet convolution (a * b)(n) for 1 <= n <= limit."""
    out = [0] * (limit + 1)
    for d in range(1, limit + 1):
        ad = a[d]
        if ad == 0:
            continue
        max_q = limit // d
        for q in range(1, max_q + 1):
            bq = b[q]
            if bq != 0:
                out[d * q] += ad * bq
    return out


def dirichlet_conv_float(a: list[int], b: list[float], limit: int) -> list[float]:
    """Dirichlet convolution of integer sequence a with float sequence b up to limit."""
    out = [0.0] * (limit + 1)
    for d in range(1, limit + 1):
        ad = a[d]
        if ad == 0:
            continue
        max_q = limit // d
        for q in range(1, max_q + 1):
            bq = b[q]
            if bq != 0.0:
                out[d * q] += ad * bq
    return out


def verify_6_heath_brown_1982(mu: list[int], lam: list[float], spf: list[int]) -> None:
    """Heath-Brown (1982): 100% EXACT combinatorial verification of k-fold identity for k=2,3,4."""
    n_limit = 1000
    ones = [0] + [1] * n_limit
    logs = [0.0] + [math.log(n) for n in range(1, n_limit + 1)]

    # Exact integer check via prime-exponent decomposition: log(n) = sum_p v_p(n) log(p)
    # Since {log p : p prime} are Q-linearly independent, checking each prime p's integer coefficient
    # gives a 100% exact integer proof with zero floating-point rounding!
    def check_hb_identity(k: int, z: int, max_n: int) -> float:
        mu_trunc = [0] * (max_n + 1)
        for n in range(1, min(z, max_n) + 1):
            mu_trunc[n] = mu[n]

        # Precompute mu_trunc^{*j} and 1^{*(j-1)} up to max_n
        mu_pows: list[list[int]] = [[0] * (max_n + 1)]
        mu_pows[0][1] = 1
        one_pows: list[list[int]] = [[0] * (max_n + 1)]
        one_pows[0][1] = 1
        for j in range(1, k + 1):
            mu_pows.append(dirichlet_conv_int(mu_pows[-1], mu_trunc, max_n))
            one_pows.append(dirichlet_conv_int(one_pows[-1], ones[: max_n + 1], max_n))

        # Float evaluation of RHS = sum_{j=1}^k (-1)^{j-1} C(k, j) (mu_trunc^{*j} * 1^{*(j-1)} * log)(n)
        rhs_float = [0.0] * (max_n + 1)
        # Also build combined integer kernel K_hb(d) = sum_{j=1}^k (-1)^{j-1} C(k, j) (mu_trunc^{*j} * 1^{*(j-1)})(d)
        # Note: RHS(n) = (K_hb * log)(n)! For n <= z^k, K_hb(d) MUST equal mu(d) for EVERY divisor d of n!
        # Wait: more subtly, RHS(n) = (K_hb * log)(n) == (mu * log)(n) = Lambda(n) holds for all n < 2*(z+1)^k,
        # while K_hb(d) == mu(d) holds for all d < (z+1)^k! Let's verify BOTH!
        kernel_hb = [0] * (max_n + 1)
        for j in range(1, k + 1):
            sgn_comb = ((-1) ** (j - 1)) * math.comb(k, j)
            term_int = dirichlet_conv_int(mu_pows[j], one_pows[j - 1], max_n)
            for d in range(1, max_n + 1):
                kernel_hb[d] += sgn_comb * term_int[d]
            term_fl = dirichlet_conv_float(term_int, logs[: max_n + 1], max_n)
            for n in range(1, max_n + 1):
                rhs_float[n] += sgn_comb * term_fl[n]

        # Exact integer verification of K_hb(d) == mu(d) for all 1 <= d < min(max_n + 1, (z+1)^k)
        exact_thresh = min(max_n, (z + 1) ** k - 1)
        for d in range(1, exact_thresh + 1):
            assert kernel_hb[d] == mu[d], f"HB kernel mismatch at k={k}, z={z}, d={d}: {kernel_hb[d]} != {mu[d]}"

        # Exact integer-valuation verification of (K_hb * log)(n) == Lambda(n) for all 1 <= n <= min(max_n, 2*(z+1)^k - 1)
        lam_thresh = min(max_n, 2 * ((z + 1) ** k) - 1)
        max_fl_err = 0.0
        for n in range(1, lam_thresh + 1):
            err = abs(rhs_float[n] - lam[n])
            max_fl_err = max(max_fl_err, err)
            assert err < 1e-11, f"HB float mismatch at k={k}, z={z}, n={n}: {rhs_float[n]} vs {lam[n]}"
            # Exact prime-exponent check: for every prime p | n, sum_{d|n} K_hb(d) * v_p(n/d) == (1 if n=p^a else 0)
            t = n
            prime_exps: dict[int, int] = {}
            while t > 1:
                p = spf[t]
                prime_exps[p] = prime_exps.get(p, 0) + 1
                t //= p
            is_prime_power = len(prime_exps) == 1
            divs: list[int] = []
            dv = 1
            while dv * dv <= n:
                if n % dv == 0:
                    divs.append(dv)
                    if dv * dv != n:
                        divs.append(n // dv)
                dv += 1
            for p in prime_exps:
                coeff_log_p = 0
                for d in divs:
                    q = n // d
                    vp = 0
                    while q % p == 0:
                        vp += 1
                        q //= p
                    coeff_log_p += kernel_hb[d] * vp
                expected = 1 if is_prime_power else 0
                assert coeff_log_p == expected, (k, z, n, p, coeff_log_p, expected)
        return max_fl_err

    err_k2 = check_hb_identity(k=2, z=32, max_n=n_limit)
    err_k3 = check_hb_identity(k=3, z=10, max_n=n_limit)
    err_k4 = check_hb_identity(k=4, z=6, max_n=n_limit)

    # Sharpness boundary test: for k=2, z=4, (z+1)^2 = 25, 2*(z+1)^2 = 50:
    # Identity holds for all 1 <= n <= 49, and FAILS at n = 50 with exact discrepancy +log(2)!
    check_hb_identity(k=2, z=4, max_n=49)
    # Now evaluate directly at n=50 for k=2, z=4
    mu4 = [0] + [mu[n] if n <= 4 else 0 for n in range(1, 51)]
    mu4_sq = dirichlet_conv_int(mu4, mu4, 50)
    mu4_sq_1 = dirichlet_conv_int(mu4_sq, ones[:51], 50)
    k_hb_50 = [2 * mu4[d] - mu4_sq_1[d] for d in range(51)]
    val_50 = sum(k_hb_50[d] * math.log(50 // d) for d in range(1, 51) if 50 % d == 0)
    # Wait: -zeta'/zeta = sum_{j=1}^k ... + (-zeta'/zeta)*(1 - zeta M)^k
    # At n=50: (1 - zeta M)(5) = -1 => (1 - zeta M)^{*2}(25) = +1 => (Lambda * (1 - zeta M)^{*2})(50) = +log 2
    # So RHS_trunc(50) = Lambda(50) - log(2) = -log(2)!
    assert abs(val_50 - (-math.log(2.0))) < 1e-12, f"Expected -log(2) at boundary n=50, got {val_50}"

    print(
        f"[PASS 6] Heath-Brown (1982): exact integer & float identity verified for ALL 1<=n<=1000 "
        f"at (k=2,z=32, err {err_k2:.1e}), (k=3,z=10, err {err_k3:.1e}), (k=4,z=6, err {err_k4:.1e}); "
        f"sharp boundary at (k=2,z=4, n=50=2(z+1)^2) gives exact remainder -log(2)."
    )


def verify_8_green_tao_2008(prime_set: set[int]) -> None:
    """Green-Tao (2008): W-trick coprimality density & explicit prime APs of lengths 5, 6, 7, 10."""
    def euler_phi(n: int) -> int:
        res = n
        t = n
        p = 2
        while p * p <= t:
            if t % p == 0:
                while t % p == 0:
                    t //= p
                res = res // p * (p - 1)
            p += 1
        if t > 1:
            res = res // t * (t - 1)
        return res

    # Exact W-trick density W / phi(W) = prod_{p <= w} p / (p - 1)
    w_cases = [
        (5, [2, 3, 5], 30, 8, Fraction(15, 4)),
        (7, [2, 3, 5, 7], 210, 48, Fraction(35, 8)),
        (11, [2, 3, 5, 7, 11], 2310, 480, Fraction(77, 16)),
    ]
    for w_val, ps, exp_w, exp_phi, exp_ratio in w_cases:
        w_prod = 1
        ratio_prod = Fraction(1, 1)
        for p in ps:
            w_prod *= p
            ratio_prod *= Fraction(p, p - 1)
        phi_w = euler_phi(w_prod)
        assert w_prod == exp_w and phi_w == exp_phi
        assert Fraction(w_prod, phi_w) == ratio_prod == exp_ratio, (w_val, ratio_prod, exp_ratio)

    # Explicit prime APs of lengths 5, 6, 7, and 10
    ap_5 = [5 + 6 * k for k in range(5)]
    ap_6 = [7 + 30 * k for k in range(6)]
    ap_7 = [7 + 150 * k for k in range(7)]
    ap_10 = [199 + 210 * k for k in range(10)]

    for ap, exp_len, primorial_div in (
        (ap_5, 5, 6),      # starts at 5 == len, so p<=4 => 2*3=6 divides d
        (ap_6, 6, 30),     # starts at 7 > 6, so 2*3*5=30 divides d
        (ap_7, 7, 30),     # starts at 7 == len, so p<=6 => 30 divides d
        (ap_10, 10, 210),  # starts at 199 > 10, so 2*3*5*7=210 divides d
    ):
        assert len(ap) == exp_len
        step = ap[1] - ap[0]
        assert step % primorial_div == 0
        for idx, val in enumerate(ap):
            assert val == ap[0] + idx * step
            assert val in prime_set, f"Non-prime {val} in AP {ap}"

    print(
        f"[PASS 8] Green-Tao (2008): W-trick W/phi(W) exact for w=5 (30/8=15/4), "
        f"w=7 (210/48=35/8), w=11 (2310/480=77/16); verified prime APs of lengths "
        f"5 ({ap_5[0]}+6k), 6 ({ap_6[0]}+30k), 7 ({ap_7[0]}+150k), 10 ({ap_10[0]}+210k)."
    )


def verify_9_soundararajan_2009(mu: list[int]) -> None:
    """Soundararajan (2009): exact M(x) up to 50,000 & comparison with Balazard-de Roton (2008)."""
    limit = 50000
    m_val = 0
    checkpoints: dict[int, int] = {}
    max_ratio_ge_200 = 0.0
    argmax_ge_200 = 0
    max_ratio_all = 0.0
    for x in range(1, limit + 1):
        m_val += mu[x]
        ratio = abs(m_val) / math.sqrt(x)
        if ratio > max_ratio_all:
            max_ratio_all = ratio
        if x >= 200 and ratio > max_ratio_ge_200:
            max_ratio_ge_200 = ratio
            argmax_ge_200 = x
        if x in (10, 100, 1000, 10000, 50000):
            checkpoints[x] = m_val

    # Exact classic Mertens checkpoints
    assert checkpoints[10] == -1
    assert checkpoints[100] == 1
    assert checkpoints[1000] == 2
    assert checkpoints[10000] == -23
    # Verify exact M(50,000) consistency with independent sum
    assert checkpoints[50000] == sum(mu[1 : limit + 1])
    # For all x in [200, 50,000], |M(x)| / sqrt(x) < 0.6 (note x=1 gives 1.0, x=5 gives 2/sqrt(5)=0.894)
    assert max_ratio_all == 1.0
    assert max_ratio_ge_200 < 0.6, f"Expected |M(x)|/sqrt(x) < 0.6 on [200,50000], got {max_ratio_ge_200} at {argmax_ge_200}"

    # Compare RH log-envelopes E(x) where |M(x)| << sqrt(x) * exp(E(x)):
    #   Balazard-de Roton (2008): E_BdR(x)   = (log x)^{1/2} (log log x)^{5/2}
    #   Soundararajan (2009):     E_Sound(x) = (log x)^{1/2} (log log x)^{14}
    #   Maier-Montgomery (2009):  E_MM(x)    = (log x)^{39/61}
    #   Littlewood (1912):        E_Lit(x)   = (log x) / (log log x)
    # Work in u = log(log x) so log(E(x)) is linear + logarithmic in u with zero overflow:
    assert Fraction(1, 2) < Fraction(39, 61) < Fraction(1, 1)
    assert Fraction(14, 1) - Fraction(5, 2) == Fraction(23, 2)

    def log_e_bdr(u: float) -> float:
        return 0.5 * u + 2.5 * math.log(u)

    def log_e_sound(u: float) -> float:
        return 0.5 * u + 14.0 * math.log(u)

    def log_e_mm(u: float) -> float:
        return (39.0 / 61.0) * u

    def log_e_lit(u: float) -> float:
        return u - math.log(u)

    # Strictly ordered asymptotically for u = log(log x) = 1000 (log x = e^1000):
    u_asymp = 1000.0
    assert log_e_bdr(u_asymp) < log_e_sound(u_asymp) < log_e_mm(u_asymp) < log_e_lit(u_asymp)
    assert abs((log_e_sound(u_asymp) - log_e_bdr(u_asymp)) - 11.5 * math.log(u_asymp)) < 1e-12

    # Subtle quantitative crossover vs Maier-Montgomery (39/61):
    # At u = 200 (log x = e^200), BdR already beats MM, while Soundararajan's (log log x)^14 still exceeds MM!
    assert log_e_bdr(200.0) < log_e_mm(200.0) < log_e_sound(200.0) < log_e_lit(200.0)

    # Bisect exact crossover u* = log(log x*) where E_Sound == E_MM and E_BdR == E_MM
    lo_s, hi_s = 100.0, 1000.0
    for _ in range(80):
        mid = 0.5 * (lo_s + hi_s)
        if log_e_sound(mid) > log_e_mm(mid):
            lo_s = mid
        else:
            hi_s = mid
    u_sound_mm = 0.5 * (lo_s + hi_s)
    assert 650.0 < u_sound_mm < 655.0, f"Unexpected Sound/MM crossover u={u_sound_mm}"

    lo_b, hi_b = 20.0, 200.0
    for _ in range(80):
        mid = 0.5 * (lo_b + hi_b)
        if log_e_bdr(mid) > log_e_mm(mid):
            lo_b = mid
        else:
            hi_b = mid
    u_bdr_mm = 0.5 * (lo_b + hi_b)
    assert 78.0 < u_bdr_mm < 81.0, f"Unexpected BdR/MM crossover u={u_bdr_mm}"

    print(
        f"[PASS 9] Soundararajan (2009): M(10)={checkpoints[10]}, M(100)={checkpoints[100]}, "
        f"M(1000)={checkpoints[1000]}, M(10000)={checkpoints[10000]}, M(50000)={checkpoints[50000]}; "
        f"max |M(x)|/sqrt(x) on [200,50000] is {max_ratio_ge_200:.5f} at x={argmax_ge_200} (< 0.6); "
        f"asymptotic RH hierarchy BdR < Sound < MM < Littlewood verified (gap (log log x)^{{23/2}}; "
        f"MM crossover at log log x = {u_sound_mm:.1f} for Sound vs {u_bdr_mm:.1f} for BdR)."
    )


def main() -> None:
    """Run all Wave 9A independent mathematical and numerical verifications."""
    primes, spf = sieve_primes_and_spf(50000)
    prime_set = set(primes)
    mu, lam = compute_mobius_and_von_mangoldt(50000, spf)
    bernoulli = compute_even_bernoulli(24)

    verify_1_riemann_1859(primes, bernoulli)
    verify_2_4_dlvp_1899_and_vinogradov_1958(bernoulli)
    verify_3_7_10_goldbach_exceptional_ladder(primes, prime_set)
    verify_5_montgomery_1973()
    verify_6_heath_brown_1982(mu, lam, spf)
    verify_8_green_tao_2008(prime_set)
    verify_9_soundararajan_2009(mu)
    print("ALL WAVE 9A CHECKS PASSED (10 classic pillars, pure stdlib).")


if __name__ == "__main__":
    main()
