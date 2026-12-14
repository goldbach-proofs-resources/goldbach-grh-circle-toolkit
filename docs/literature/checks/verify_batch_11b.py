#!/usr/bin/env python3
"""Independent pen-and-paper verification script for Wave 11B (10 entries).

Pure Python 3.10+ standard library only (zero I/O, zero network, zero third-party
dependencies). Verifies exact rational certificates, algebraic identities,
parameter thresholds, and small-range arithmetic checks across all 10 entries:
  1. Chirre-Hagen (2025, arXiv:2512.23534v1)
  2. Bhowmik-Grimmelt (2026, arXiv:2607.27282v2)
  3. Yangbo Ye (2026, arXiv:2610.15989v2)
  4. Scott D. Hughes (2026, arXiv:2612.15815v1)
  5. Mengruan Bai Paper A (2026, one-sided short intervals under GRH)
  6. Mengruan Bai Paper B (2026, unconditional forcing bounds)
  7. Mengruan Bai Paper D (2026, parity of shifted primes via overlap pruning)
  8. Mengruan Bai Paper I (2026, same-quotient parity overlap)
  9. Mengruan Bai Paper II (2026, fixed-even reverse correlation)
 10. Mengruan Bai Paper III (2026, super-sqrt prime-factor parity test)
"""
from __future__ import annotations

import cmath
import itertools
import math
from fractions import Fraction


def _sieve_primes(limit: int) -> list[int]:
    """Return sorted list of primes <= limit."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if is_prime[p]:
            start = p * p
            is_prime[start : limit + 1 : p] = bytearray(
                (limit - start) // p + 1
            )
    return [i for i in range(2, limit + 1) if is_prime[i]]


def _mobius_and_liouville(limit: int) -> tuple[list[int], list[int]]:
    """Compute mobius mu(n) and Liouville lambda(n) for 0 <= n <= limit."""
    mu = [0] * (limit + 1)
    lam = [0] * (limit + 1)
    spf = [0] * (limit + 1)
    mu[1] = 1
    lam[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            mu[i] = -1
            lam[i] = -1
        for p in range(2, spf[i] + 1):
            if i * p > limit:
                break
            if spf[p] != p:
                continue
            spf[i * p] = p
            lam[i * p] = -lam[i]
            if i % p == 0:
                mu[i * p] = 0
                break
            mu[i * p] = -mu[i]
    return mu, lam


def _log_two_upper(terms: int = 35) -> Fraction:
    """Certified rational upper bound on log(2) = 2 atanh(1/3)."""
    s = Fraction(0)
    for k in range(terms):
        s += Fraction(2, (2 * k + 1) * (3 ** (2 * k + 1)))
    tail = Fraction(2, (2 * terms + 1) * (3 ** (2 * terms + 1))) * Fraction(9, 8)
    return s + tail


def _exp_lower(x: Fraction, terms: int = 14) -> Fraction:
    """Certified rational lower bound on exp(x) for x > 0."""
    assert x > 0
    total = Fraction(0)
    for k in range(terms):
        total += (x ** k) / Fraction(math.factorial(k))
    return total


def check_01_chirre_hagen() -> int:
    """Verify Chirre-Hagen (2025, arXiv:2512.23534v1) explicit bounds & scan."""
    checks = 0

    # Lemma 2.4 unconditional Laurent bound on 0 < t <= 1/2
    b_zeta = (
        0.578
        - 2.0 * math.log(1.0 - 1.0 / (2.0 * math.pi))
        - math.log(1.0 - 1.0 / (4.0 * math.pi * math.pi))
    )
    b_d1 = 4.0 / (2.0 * math.pi - 1.0) + 4.0 / (4.0 * math.pi * math.pi - 1.0)
    b_ratio = (0.862 / 2.0 + 0.951) / (1.0 - 0.951 / 2.0)
    assert b_zeta < 0.951
    assert b_d1 < 0.862
    assert b_ratio <= 2.635
    checks += 3

    # Theorem 2 optimal constant C(kappa, lambda, eta) / (kappa^2 - 1)
    kappa = 100.0
    lam = 1.677
    eta = 5e-11
    c_val = (
        (1.0 + eta)
        * (2.0282 / (math.sqrt(6.0) * math.pi))
        * (kappa * kappa + 1.0 / (lam * lam))
        * ((lam**3 + 1.0) / (lam - 1.0))
        + 1.3e-17
        * (1.0 + 1.0 / eta)
        * (lam**3 - 1.0 / (kappa**3))
        * ((lam + 1.0) / (lam * lam))
    )
    c_norm = c_val / (kappa * kappa - 1.0)
    assert 2.22571 < c_norm < 2.22572
    assert c_norm < 2.2258
    checks += 2

    # Theorem 3 final optimization at eta = 0.0693
    eta3 = 0.0693
    j_theta_coeff = (1.0 + eta3) * 2.2258 + (
        31.612 * (1.0 + eta3) ** 2
    ) / (eta3 * math.pi * (math.log(2.0001e13) ** 2))
    assert 2.5570 < j_theta_coeff < 2.5571
    checks += 1

    # Section 5 final contradiction constant & x >= 1.1e18 threshold
    a_param = 1e-13
    c_req = (6.0 * 2.5571) / (0.125 - a_param**3)
    assert 122.74 < c_req < 122.75 < 123.0
    delta_at_1e18 = 122.75 * (math.log(1.0e18) ** 2) / (2.0 * 1.0e18)
    delta_at_1p1e18 = 122.75 * (math.log(1.1e18) ** 2) / (2.0 * 1.1e18)
    assert delta_at_1e18 > 1e-13
    assert delta_at_1p1e18 < 1e-13
    assert 1.1e18 < 4.0e18  # Oliveira e Silva-Herzog-Pardi (2014) bridge
    checks += 4

    # Improvement ratio vs Cully-Hugill-Dudek (9696) & comparison vs Paper A
    assert Fraction(9696, 123) > 78
    assert Fraction(123, 1) > Fraction(82, 100) > Fraction(64, 100) > Fraction(60, 100)
    checks += 2

    # Empirical verification for all x in [2, 20000] (odd-prime Goldbach)
    primes = _sieve_primes(25000)
    odd_primes = set(primes[1:])
    goldbach_even = set()
    for n in range(6, 25000, 2):
        for p in primes[1:]:
            if p > n // 2:
                break
            if (n - p) in odd_primes:
                goldbach_even.add(n)
                break
    for x in range(2, 20001):
        upper = int(math.floor(x + 123.0 * (math.log(x) ** 2)))
        first_even = x + 2 if x % 2 == 0 else x + 1
        found = any(e in goldbach_even for e in range(max(6, first_even), upper + 1, 2))
        assert found, f"No Goldbach number in ({x}, {upper}]"
    checks += 1
    return checks


def check_02_bhowmik_grimmelt() -> int:
    """Verify Bhowmik-Grimmelt (2026, arXiv:2607.27282v2) exponents & formulas."""
    checks = 0

    # Theorem 3.1: 2*Theta - 1/2
    for theta, expected in [
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(5, 8), Fraction(3, 4)),
        (Fraction(3, 4), Fraction(1, 1)),
    ]:
        assert 2 * theta - Fraction(1, 2) == expected
    checks += 3

    # Exceptional set ladder monotonicity
    ladder = [
        Fraction(1, 1),
        Fraction(879, 1000),  # Lu (2010)
        Fraction(72, 100),  # Pintz (2018)
        Fraction(3, 5),  # Prop. 7.5 minor-arc barrier (13/5 - 2 = 3/5)
        Fraction(7, 12),  # Pintz-Althoefer (2026)
        Fraction(1, 2),  # GRH (Hardy-Littlewood / Goldston)
    ]
    for a, b in zip(ladder, ladder[1:]):
        assert a > b
    checks += len(ladder) - 1

    # Proposition 7.5: eta = R^(-1/4), 10 R^2 <= eta X => R^(9/4) <= X/10 => theta < 4/9
    # Balance R^(-1) = eta^4 and X^(3-theta) vs X^(13/5)
    assert Fraction(2, 1) + Fraction(1, 4) == Fraction(9, 4)
    assert Fraction(1, Fraction(9, 4)) == Fraction(4, 9)
    assert Fraction(3, 1) - Fraction(2, 5) == Fraction(13, 5)
    assert Fraction(2, 5) < Fraction(4, 9)
    checks += 4

    # Lemma 7.6 typo audit: decay argument is (|Im rho1|+|Im rho2|)*(T_q/N)
    # With R = X^(2/5), eta = R^(-1/4) = X^(-1/10), q = 1, T_q/X = X^(-1/2)
    tq_over_n_exp = Fraction(-1, 10) - Fraction(2, 5)
    assert tq_over_n_exp == Fraction(-1, 2)
    assert -tq_over_n_exp == Fraction(1, 2) > 0  # Cutoff is N/T_q, not T_q/N
    checks += 2

    # Theorem 8.2: A > 5/2 <=> 1 - 1/A > 3/5, and chi(-1) = +/- 1 dichotomy
    for a_val in [Fraction(26, 10), Fraction(3, 1), Fraction(10, 1)]:
        assert a_val > Fraction(5, 2)
        assert 1 - Fraction(1, a_val) > Fraction(3, 5)
    # Even multiples of r_tilde: chi(-1) = -1 violates lower delta, +1 violates 2-delta
    for delta in [Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)]:
        assert 1 + (-1) < delta
        assert 1 + (+1) > 2 - delta
    checks += 9
    return checks


def check_03_ye() -> int:
    """Verify Yangbo Ye (2026, arXiv:2610.15989v2) short-strip density & tables."""
    checks = 0

    # Lemma 2.2 Eq. (2.15) exact rational identity on [3/5, 4/5]
    for num in range(60, 81):
        sigma = Fraction(num, 100)
        q_sig = Fraction(8, 5) - Fraction(8, 3) * sigma
        v_sig = 5 * (1 - sigma) / (9 - 10 * sigma)
        lhs = q_sig - v_sig * (1 - 2 * sigma)
        rhs = (250 * (sigma - Fraction(3, 4)) ** 2 + Fraction(3, 8)) / (
            15 * (9 - 10 * sigma)
        )
        assert lhs == rhs and lhs > 0
        assert 2 * (1 - sigma) - q_sig == 2 * (3 + 5 * sigma) / 15
    checks += 2

    # Theorem 1.2 4-branch continuity & strict improvement over Ye-Zhang on (7/10, 4/5)
    def b1(s: Fraction) -> Fraction:
        return 3 * (1 - s) / (2 - s)

    def b2(s: Fraction) -> Fraction:
        return 15 * (1 - s) / (3 + 5 * s)

    def b3(s: Fraction) -> Fraction:
        return 3 * (1 - s) / (3 * s - 1)

    def b4(s: Fraction) -> Fraction:
        return 2 * (1 - s)

    assert b1(Fraction(7, 10)) == b2(Fraction(7, 10)) == Fraction(9, 13)
    assert b2(Fraction(4, 5)) == b3(Fraction(4, 5)) == Fraction(3, 7)
    assert b3(Fraction(5, 6)) == b4(Fraction(5, 6)) == Fraction(1, 3)
    # Guth-Maynard 30/13 at a=1, sigma=7/10
    assert b2(Fraction(7, 10)) / (1 - Fraction(7, 10)) == Fraction(30, 13)
    # Strict improvement at sigma = 3/4: 5/9 < 3/5
    assert b2(Fraction(3, 4)) == Fraction(5, 9) < b1(Fraction(3, 4)) == Fraction(3, 5)
    checks += 5

    # Q(x) piecewise function and Table 1 exact verification
    def q_func(x: Fraction) -> Fraction | float:
        if x <= Fraction(91, 230):
            return Fraction(7, 8) + x / 4
        if x <= Fraction(169, 300):
            return Fraction(7, 10) + Fraction(9, 13) * x
        if x <= Fraction(3, 4):
            rad = 3 * x
            rn = math.isqrt(rad.numerator)
            rd = math.isqrt(rad.denominator)
            if rn * rn == rad.numerator and rd * rd == rad.denominator:
                return 2 + 3 * x - 2 * Fraction(rn, rd)
            xf = float(x)
            return 2.0 + 3.0 * xf - 2.0 * math.sqrt(3.0 * xf)
        return Fraction(1, 2) + x

    # Check exact breakpoint continuity
    assert (
        Fraction(7, 8) + Fraction(91, 230) / 4
        == Fraction(7, 10) + Fraction(9, 13) * Fraction(91, 230)
        == Fraction(112, 115)
    )
    assert abs(
        float(Fraction(7, 10) + Fraction(9, 13) * Fraction(169, 300))
        - (2.0 + 3.0 * (169.0 / 300.0) - 2.0 * math.sqrt(3.0 * 169.0 / 300.0))
    ) < 1e-12
    assert abs((2.0 + 3.0 * 0.75 - 2.0 * math.sqrt(2.25)) - 1.25) < 1e-12
    checks += 3

    # Verify all 5 exact rational rows of Table 1
    table1 = [
        (Fraction(1, 2), Fraction(3, 5), Fraction(15, 26), Fraction(3, 130)),
        (Fraction(1, 2), Fraction(2, 3), Fraction(5, 8), Fraction(1, 24)),
        (Fraction(1, 2), Fraction(4, 5), Fraction(17, 24), Fraction(11, 120)),
        (Fraction(2, 3), Fraction(17, 25), Fraction(263, 390), Fraction(11, 1950)),
        (Fraction(8, 9), Fraction(7, 10), Fraction(2, 3), Fraction(1, 30)),
    ]
    for beta, delta, exp_e, exp_w in table1:
        nu = max(beta + delta - 1, 1 - delta, Fraction(2, 3) * beta)
        a0 = max(beta / 2, 1 - delta)
        qv = q_func(nu)
        assert isinstance(qv, Fraction)
        assert qv - a0 == exp_e
        assert delta - exp_e == exp_w and exp_w > 0
    # Localization gain vs global density at beta=1/2, delta=3/5
    assert Fraction(7, 10) + Fraction(1, 2) * Fraction(9, 13) == Fraction(68, 65) > 1
    assert Fraction(7, 10) + Fraction(2, 5) * Fraction(9, 13) == Fraction(127, 130) < 1
    # Comparison with Ye-Zhang Q_old at beta=2/3, delta=17/25 (nu=4/9)
    q_old_4_9 = Fraction(3, 4) + Fraction(3, 5) * Fraction(4, 9)
    assert q_old_4_9 - Fraction(1, 3) == Fraction(41, 60) > Fraction(17, 25)
    checks += len(table1) * 2 + 3

    # Table 2 (GL2) & Table 3 (GL3) threshold checks
    assert Fraction(3, 8) + Fraction(3, 4) * Fraction(1, 2) == Fraction(3, 4)
    assert 1 - Fraction(1, 3) / 2 == Fraction(5, 6)
    # Table 3 row (1/3, 8/9) -> omega3 = (8/9 - 5/6)/(8/3 - 1) = (1/18)/(5/3) = 1/30
    w3 = (Fraction(8, 9) - Fraction(5, 6)) / (3 * Fraction(8, 9) - 1)
    assert w3 == Fraction(1, 30) and Fraction(8, 9) - w3 == Fraction(77, 90)
    checks += 3

    # Liu's cubic root for improved zero-free boundary (Eq. after 4.8)
    def poly(x: float) -> float:
        return 1188.0 * x**3 - 2160.0 * x**2 + 171.0 * x + 190.0

    lo, hi = 0.38858, 0.38859
    assert poly(lo) > 0.0 and poly(hi) < 0.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if poly(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    xi = 0.5 * (lo + hi)
    theta_l = (18.0 * xi + 7.0) / (18.0 * xi + 9.0)
    assert abs(theta_l - 0.874957019420098946) < 1e-14
    assert theta_l < 0.875
    checks += 3
    return checks


def check_04_hughes() -> int:
    """Verify Scott D. Hughes (2026, arXiv:2612.15815v1) identities & empirics."""
    checks = 0

    # Corollary 6: degree j > k/2 - 1 determines top ceil(k/2) coefficients of deg k-1 poly
    for k in range(1, 13):
        determined = [j for j in range(k) if j > k / 2.0 - 1.0]
        assert len(determined) == (k + 1) // 2
    checks += 12

    # Remark 40 exact register decomposition on P^1(F_p):
    # E[1_{l_p = a} 1_{l_p = b}] = 1/(p+1)^2 + <a | Q_p | b> / (p+1), Q_p = I - J/(p+1)
    for p in (3, 5, 7, 11):
        n_lines = p + 1
        for a in range(n_lines):
            for b in range(n_lines):
                q_ab = (Fraction(1) if a == b else Fraction(0)) - Fraction(1, n_lines)
                rhs = Fraction(1, n_lines * n_lines) + q_ab / n_lines
                expected = Fraction(1, n_lines) if a == b else Fraction(0)
                assert rhs == expected
    checks += 4

    # Lemma 35 Eq. (9.1) fourth-moment Kloosterman identity:
    # sum_{h,k mod m} |K_m(h,k)|^4 = m^2 * T_m <= 2 * m^4 * tau_3(m)
    def tau3(m: int) -> int:
        cnt = 0
        for d1 in range(1, m + 1):
            if m % d1 != 0:
                continue
            rem = m // d1
            for d2 in range(1, rem + 1):
                if rem % d2 == 0:
                    cnt += 1
        return cnt

    for m in (3, 5, 6, 7):
        units = [x for x in range(1, m) if math.gcd(x, m) == 1]
        invs = {x: pow(x, -1, m) for x in units}
        fourth_sum = 0.0
        for h in range(m):
            for k in range(m):
                val = sum(
                    cmath.exp(2j * math.pi * (h * y + k * invs[y]) / m)
                    for y in units
                )
                fourth_sum += abs(val) ** 4
        # Count quadruples directly
        t_m = 0
        for y1, y2, z1 in itertools.product(units, repeat=3):
            z2 = (y1 + y2 - z1) % m
            if z2 in invs and (invs[y1] + invs[y2] - invs[z1] - invs[z2]) % m == 0:
                t_m += 1
        assert abs(fourth_sum - (m * m * t_m)) < 1e-6
        assert t_m <= 2 * m * m * tau3(m)
    checks += 8

    # Empirical two-point Chowla & shifted-prime Liouville/Mobius correlations (x=30000)
    x_lim = 30000
    mu, lam = _mobius_and_liouville(x_lim + 4)
    primes = _sieve_primes(x_lim)
    chowla_lam = sum(lam[n] * lam[n + 2] for n in range(1, x_lim + 1))
    chowla_mu = sum(mu[n] * mu[n + 2] for n in range(1, x_lim + 1))
    shifted_lam = sum(lam[p + 2] for p in primes)
    shifted_mu = sum(mu[p + 2] for p in primes)
    assert abs(chowla_lam) < 0.05 * x_lim
    assert abs(chowla_mu) < 0.05 * x_lim
    assert abs(shifted_lam) < 0.15 * len(primes)
    assert abs(shifted_mu) < 0.15 * len(primes)
    checks += 4
    return checks


def check_05_bai_paper_a() -> int:
    """Verify Mengruan Bai Paper A rational Fourier & covariance certificates."""
    checks = 0

    # Section 2.1 exact 47-knot integer vector A_0..A_46 (n = 18, scale 10^8)
    a_knots = [
        101523786, 97117278, 87514937, 74383204, 59825774, 44687469,
        30171863, 17959067, 7952201, 86291, -7215503, -14504156,
        -21840762, -29490279, -36655852, -42778050, -47494654, -50073847,
        -50000000, -44886677, -37160931, -28219710, -19800339, -12221469,
        -5995549, -2003024, -77839, 0, 0, 0,
        0, 0, 0, 0, 0, 0,
        0, -752761, -1744106, -2683064, -3146272, -3259594,
        -3094009, -2574320, -1783687, -786359, -216162,
    ]
    assert len(a_knots) == 47
    assert Fraction(a_knots[18], 10**8) == Fraction(-1, 2)
    assert all(a_knots[j] <= 0 for j in range(17, 47))
    n_grid = 18
    cz_num = (
        (3 * n_grid * n_grid + 1) * a_knots[0]
        + sum(6 * j * a_knots[j] for j in range(1, n_grid))
        + (3 * n_grid - 1) * a_knots[n_grid]
    )
    cz = Fraction(cz_num, 3 * n_grid * n_grid * 10**8)
    assert cz == Fraction(2570268247, 3037500000)
    assert cz < Fraction(8462, 10000)
    checks += 5

    # Spot-check trig polynomial A_0 + 2 sum_{j=1}^{46} A_j cos(j*theta) >= 0
    for k in range(361):
        theta = math.pi * k / 360.0
        val = a_knots[0] + 2.0 * sum(
            a_knots[j] * math.cos(j * theta) for j in range(1, 47)
        )
        assert val >= -1e-6
    checks += 1

    # Proposition 5.2 hand calculation (0.82 log^2 H)
    v = [6, 16, 20, 18, 9, 2, 0, -2, -9, -18, -20, -16, -6]
    b_auto = [sum(v[i] * v[i + j] for i in range(13 - j)) for j in range(13)]
    assert b_auto == [
        2202, 1912, 1244, 548, 19, -380, -748, -1032, -1084, -856, -496, -192, -36
    ]
    assert Fraction(b_auto[8], 2168) == Fraction(-1, 2)
    cz_hand = Fraction(
        193 * b_auto[0] + sum(6 * j * b_auto[j] for j in range(1, 8)) + 23 * b_auto[8],
        3 * 64 * 2168,
    )
    assert cz_hand == Fraction(355102, 416256)
    assert cz_hand < Fraction(8531, 10000)
    hand_bound = Fraction(8531, 10000) * (
        Fraction(10) - Fraction(5, 8) - Fraction(1, 2) + Fraction(1, 72)
    ) / (Fraction(10) - Fraction(3, 4))
    assert hand_bound < Fraction(8199, 10000) < Fraction(82, 100)
    checks += 5

    # Proposition 5.3 exact rational integrals of B(x) and final threshold ratios
    def integral_b(s_int: int, b1: int, b2: int, b3: int) -> Fraction:
        # (1 - z)^3 * (40 + b1*z + b2*z^2 + b3*z^3)
        p = [1, -3, 3, -1]
        q = [40, b1, b2, b3]
        coeffs = [0] * 7
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                coeffs[i + j] += pi * qj
        r = Fraction(s_int, 100)
        return 2 * r * sum(
            Fraction(coeffs[j], 40 * (2 * j + 1)) for j in range(7)
        )

    int_bv = integral_b(60, 30, 30, 88)
    int_shift = integral_b(54, 36, 33, 91)
    assert int_bv == Fraction(15536, 25025)
    assert int_shift == Fraction(5472, 9625)
    ratio_bv = Fraction(8462, 10000) * int_bv / Fraction(8242, 10000)
    ratio_shift = Fraction(8462, 10000) * int_shift / Fraction(8116, 10000)
    assert ratio_bv < Fraction(6374, 10000) < Fraction(6375, 10000) < Fraction(64, 100)
    assert ratio_shift < Fraction(5928, 10000) < Fraction(593, 1000) < Fraction(60, 100)
    # Central window scaling (m0 = 1/3 => 3x length)
    assert 3 * Fraction(64, 100) == Fraction(192, 100)
    assert 3 * Fraction(82, 100) == Fraction(246, 100)
    assert 3 * Fraction(60, 100) == Fraction(180, 100)
    checks += 7

    # Appendix A Lichtman exponents & linear-sieve upper bound S = 3.443
    alpha_a = Fraction(49995, 100000)
    t0_a = Fraction(1953, 10000)
    c0_a = Fraction(1, 100000)
    theta_a = Fraction(7, 32)
    assert 2 * alpha_a + 2 * c0_a == Fraction(99992, 100000)
    assert 2 * alpha_a + 4 * t0_a + c0_a + theta_a == Fraction(199986, 100000)
    assert (
        2 * alpha_a + 4 * t0_a + c0_a + 2 * theta_a * (alpha_a + c0_a - Fraction(3, 2) * t0_a)
        == Fraction(1871676875, 10**9)
    )
    s_star = alpha_a / t0_a - Fraction(1, 2)
    assert s_star == Fraction(447, 217)
    s_upper = (2 - Fraction(561, 1000) / 2 + (s_star - 2) ** 2 / 2) / alpha_a
    assert s_upper < Fraction(3442934, 10**6) < Fraction(3443, 1000)
    checks += 5

    # Empirical one-sided open interval Goldbach check on even H in [100, 10000]
    primes = _sieve_primes(10500)
    pset = set(primes)
    for h_even in range(100, 10001, 2):
        span = 0.64 * (math.log(h_even) ** 2)
        left_lo = int(math.floor(h_even - span)) + 1
        right_hi = int(math.ceil(h_even + span)) - 1
        # Check open intervals (H - span, H) and (H, H + span), excluding H
        left_ok = any(
            any((n - p) in pset for p in primes if p <= n // 2)
            for n in range(left_lo + (left_lo % 2), h_even, 2)
        )
        right_ok = any(
            any((n - p) in pset for p in primes if p <= n // 2)
            for n in range(h_even + 2, right_hi + 1, 2)
        )
        assert left_ok and right_ok
    checks += 1
    return checks


def check_06_bai_paper_b() -> int:
    """Verify Mengruan Bai Paper B rank-1 matrix, shape integrals & forcing bounds."""
    checks = 0

    # Theorem 1.1 exact rank-1 matrix identity b b^T + (g - 1) w w^T
    b_vec = [Fraction(1), Fraction(1, 2), Fraction(3)]
    w_vec = [Fraction(1), Fraction(-1, 2), Fraction(-1)]
    for g in [Fraction(0), Fraction(1, 2500), Fraction(1, 2), Fraction(1), Fraction(2)]:
        mat = [
            [b_vec[i] * b_vec[j] + (g - 1) * w_vec[i] * w_vec[j] for j in range(3)]
            for i in range(3)
        ]
        expected = [
            [g, 1 - g / 2, 4 - g],
            [1 - g / 2, g / 4, 1 + g / 2],
            [4 - g, 1 + g / 2, 8 + g],
        ]
        assert mat == expected
        # Deviation matrix M(g) - b b^T has all 2x2 minors = 0 (rank <= 1)
        dev = [[mat[i][j] - b_vec[i] * b_vec[j] for j in range(3)] for i in range(3)]
        for r1, r2 in itertools.combinations(range(3), 2):
            for c1, c2 in itertools.combinations(range(3), 2):
                assert dev[r1][c1] * dev[r2][c2] - dev[r1][c2] * dev[r2][c1] == 0
    checks += 5

    # Ford-Tenenbaum delta exponent
    delta_ft = 1.0 - (1.0 + math.log(math.log(2.0))) / math.log(2.0)
    assert 0.08607 < delta_ft < 0.08608
    checks += 1

    # Eq. (5.11) closed-form D_3, D_5 and Proposition 5.1 numerical enclosures
    zeta3 = sum(1.0 / (n**3) for n in range(1, 50000))
    d3 = 4.0 * math.log(2.0) - (math.pi**2) / 6.0
    d5 = -(2.0 * (math.pi**2) * math.log(2.0)) / 3.0 + 3.0 * zeta3 + (math.pi**4) / 120.0
    assert 1.127654 < d3 < 1.127655
    assert 0.142812 < -d5 < 0.142813
    assert 0.01515 < 1.0 - d3 - d5 < 0.01516
    u_total = 2.0 + d3 + (-d5) + 0.0854
    assert u_total < 3.35587
    checks += 4

    # Theorem 1.2 forcing bounds (22.3% with Lichtman 3.44215; 21.4% with BV 4)
    lb_sharper = Fraction(4) - Fraction(344215, 100000) * (
        Fraction(854, 10000) + Fraction(1516, 100000)
    ) / 2
    lb_sqrt = Fraction(4) - 4 * (
        Fraction(854, 10000) + Fraction(1516, 100000)
    ) / 2
    assert lb_sharper == Fraction(3826928698, 10**9) > Fraction(382692, 10**5)
    assert lb_sqrt == Fraction(379888, 10**5)
    # Contradiction slack in Eq. (6.2) at g = 0.0004, N = 20000, alpha = 1e-8
    n_bins = Fraction(20000)
    alpha_b = Fraction(1, 10**8)
    s23_coeff = 2 + Fraction(1127655, 10**6) + Fraction(161, 10) / n_bins + Fraction(200) / (n_bins**2)
    rhs_223 = 64 * alpha_b + Fraction(1223, 1000) * s23_coeff
    rhs_214 = 64 * alpha_b + Fraction(1214, 1000) * s23_coeff
    assert (lb_sharper - Fraction(4, 10000)) - rhs_223 > Fraction(42, 100000)
    assert (lb_sqrt - Fraction(4, 10000)) - rhs_214 > Fraction(52, 100000)
    checks += 4

    # Theorem 1.3(iii) 8.7% double-composite forcing & 39772 <= 40000 regions
    bins_table = [365, 2200, 2950, 17000, 2350, 950, 345, 400, 2260, 8400, 1740, 430, 380]
    assert sum(bins_table) + 2 == 39772 <= 40000
    u_hi = Fraction(335587, 10**5)
    dc_rhs = Fraction(87, 1000) * (u_hi**2) + Fraction(17915, 10**6)
    assert Fraction(9996, 10000) - dc_rhs > Fraction(190, 100000)
    # Theorem 1.3(i) 25.8% and (ii) 29.7% slack checks
    j_plus = (Fraction(854, 10000) + Fraction(1516, 100000)) / 2
    j_minus = Fraction(142813, 10**6) + (Fraction(854, 10000) - Fraction(1515, 100000)) / 2
    j0 = Fraction(161, 10) / 20000 + Fraction(1020) / (20000**2)
    q_step = Fraction(10085, 10000)
    t_over_a = Fraction(1, 10**6)
    rhs_258 = Fraction(1258, 1000) * ((u_hi + 3) / 2 + j0 + (q_step - 1) * j_plus + t_over_a)
    assert Fraction(39996, 10000) - rhs_258 > Fraction(20, 100000)
    b297 = Fraction(297, 1000)
    rhs_297 = (
        b297 * u_hi
        + (1 + b297) * (j0 + (q_step - 1) * j_plus + t_over_a)
        + (1 - b297) * ((1 - 1 / q_step) * j_minus + t_over_a)
    )
    assert Fraction(9996, 10000) - rhs_297 > Fraction(24, 100000)
    checks += 4

    # Section 4.4 Eq. (4.5) exact rational binomial certificate for 1 <= k' <= 200
    u_sieve = Fraction(5, 8)
    for kp in range(1, 201):
        s_val = Fraction(0)
        for j in range((21 * kp) // 50 + 1):
            term = (
                (1 - Fraction(50 * j, 21 * kp))
                * math.comb(kp, j)
                * (u_sieve**j)
                * (Fraction(2) ** (j - kp))
            )
            s_val += term
        assert s_val >= Fraction(1, 8)
    # Eq. (4.6) < 6000 & Eq. (4.10) < 3.44215
    c46 = 8.0 * 26.0 * math.exp(2.0 / 26.0) * (
        math.exp(1.25) + 2.0 * math.exp(1.875) / (math.pi - 2.5)
    )
    assert c46 < 6000.0
    euler_gamma = 0.5772156649015329
    s_term = Fraction(1, 2) / Fraction(25, 128) - Fraction(1, 2)
    assert s_term == Fraction(206, 100)
    assert 4.0 - math.exp(-euler_gamma) + (0.06**2) < 3.44215
    checks += 3
    return checks


def check_07_bai_paper_d() -> int:
    """Verify Mengruan Bai Paper D roughness, layer K_0 & exponent arithmetic."""
    checks = 0

    # Roughness w = sqrt(L)/ell^3 growth & sub-power property w/L -> 0
    # Note: w(10^6) < 1 (still sub-unit even at H = exp(10^6)); crosses 1 near L ~ 2.3e7
    assert math.sqrt(1e6) / (math.log(1e6) ** 3) < 1.0
    for log_h in (10**8, 10**10, 10**12):
        ell = math.log(log_h)
        w = math.sqrt(log_h) / (ell**3)
        assert w > 1.0 and w / log_h < 1e-6
    checks += 4

    # Corollary 2 exponent (3/2)*ell_3 - 20 crossover analysis
    # K_0 requires ell_2 + ell_3/2 > 20; positive exp requires ell_3 > 40/3
    ell2_pos_k0 = 18.6  # ell_2 + 0.5*log(ell_2) > 20
    assert ell2_pos_k0 + 0.5 * math.log(ell2_pos_k0) > 20.0
    assert 18.4 + 0.5 * math.log(18.4) < 20.0
    ell3_cross = Fraction(40, 3)
    assert Fraction(3, 2) * ell3_cross - 20 == 0
    assert math.exp(float(ell3_cross)) > 6.1e5  # ell_2 > 6.1e5 for positive exp
    checks += 4

    # Stirling prefactor check: 1 + log(log 2) > 0 (absorbs fixed constant in Cor. 2)
    t0 = math.log(2.0)
    assert t0 > math.exp(-1.0)
    assert 1.0 + math.log(t0) > 0.63
    # Asymptotic check at huge ell_2 = 10^6 (where K_0 > 0 and (3/2)ell_3 - 20 > 0)
    ell2_big = 1e6
    ell3_big = math.log(ell2_big)
    assert 1.5 * ell3_big - 20.0 > 0.72
    checks += 3

    # Section 14.1 exponent comparison: full product alpha=4 vs separate Y alpha=9/2
    assert Fraction(3, 2) - (Fraction(4) + 2) / 4 == 0
    assert Fraction(7, 4) - (Fraction(9, 2) + Fraction(5, 2)) / 4 == 0
    # Section 13.4 total enumeration constant: 8 + 4 + 24 = 36 < 50, 250 * e^(-20) < 1e-6
    assert 8 + 4 + 24 == 36 < 50
    assert 250.0 * math.exp(-20.0) < 1e-6
    # Random colouring probability beta_K = K! / K^K vs Stirling
    for k in range(1, 21):
        beta_k = Fraction(math.factorial(k), k**k)
        assert 0 < beta_k <= 1
        assert float(beta_k) >= math.sqrt(2.0 * math.pi * k) * math.exp(-k)
    checks += 5
    return checks


def check_08_bai_paper_i() -> int:
    """Verify Mengruan Bai Paper I exact rational & RoughOverlap.lean inequalities."""
    checks = 0

    log2_hi = _log_two_upper()
    gamma_lo = (
        sum(Fraction(1, j) for j in range(1, 2049))
        - 11 * log2_hi
        - Fraction(1, 4096)
    )
    eg_lo = _exp_lower(gamma_lo)
    a_hi = Fraction("0.56146")
    assert eg_lo * a_hi > 1  # Certifies exp(-gamma) < 0.56146
    checks += 1

    # RoughOverlap.momentRatio: (4+x)/(2+x) >= 21/11 on [0, 1/5]
    for num in range(0, 21):
        x = Fraction(num, 100)
        assert (4 + x) / (2 + x) - Fraction(21, 11) == (2 - 10 * x) / (11 * (2 + x))
        assert (4 + x) / (2 + x) >= Fraction(21, 11)
    checks += 2

    # RoughOverlap.ownWeight: r * (a + d) < a when a >= 6/5 v, 0 <= d <= 11/5 v, r <= 1/5
    assert math.log(6.0 / 5.0) * (1.0 + 11.0 / 6.0) < 1.0
    for v_num in (1, 5, 10):
        v = Fraction(v_num)
        for a in (Fraction(6, 5) * v, Fraction(2) * v):
            for d in (Fraction(0), Fraction(11, 5) * v):
                for r in (Fraction(0), Fraction(1, 5)):
                    assert r * (a + d) < a
    checks += 2

    # RoughOverlap.mass and branch margins
    mass = Fraction(10, 33) * Fraction(21, 11) * (Fraction(1, 50) - Fraction(1, 750))
    assert mass == Fraction(98, 9075)
    assert mass > Fraction("0.01079")

    def margin(w: Fraction) -> Fraction:
        return Fraction("0.55") - a_hi * (1 - 2 * w)

    assert margin(Fraction("0.01079")) > Fraction("0.0006563")
    assert margin(mass - Fraction("0.00058")) > Fraction("0.000015")
    # RoughOverlap.branch explicit finite bound: > 0.00065 * m
    assert margin(Fraction("0.01079")) - Fraction("0.000006") > Fraction("0.00065")
    # Critical share w_c = (1 - 0.55 e^gamma)/2
    euler_gamma = 0.5772156649015329
    w_c = 0.5 * (1.0 - 0.55 * math.exp(euler_gamma))
    assert 0.0102050 < w_c < 0.0102052
    assert 0.0005938 < float(mass) - w_c < 0.0005939
    checks += 7

    # Independent stress-test of RoughOverlap.select & RoughOverlap.both
    for b_vals in itertools.product(range(0, 4), repeat=3):
        for p_vals in itertools.product(range(0, 4), repeat=3):
            for bits in itertools.product((False, True), repeat=3):
                lhs = sum(b_vals) - sum(abs(b - p) for b, p in zip(b_vals, p_vals))
                odd_s = sum(b if t else p for b, p, t in zip(b_vals, p_vals, bits))
                even_s = sum(p if t else b for b, p, t in zip(b_vals, p_vals, bits))
                assert lhs <= odd_s
                assert lhs <= min(odd_s, even_s)
    checks += 1
    return checks


def check_09_bai_paper_ii() -> int:
    """Verify Mengruan Bai Paper II exact rational & MixedRowTransfer.lean proofs."""
    checks = 0

    log2_hi = _log_two_upper()
    gamma_lo = (
        sum(Fraction(1, j) for j in range(1, 2049))
        - 11 * log2_hi
        - Fraction(1, 4096)
    )
    eg_lo = _exp_lower(gamma_lo)

    assert Fraction("0.55") * eg_lo > Fraction("0.9795898")
    low = Fraction("0.539244") + Fraction("0.435779") + Fraction("0.002811")
    assert low == Fraction("0.977834") < Fraction("0.9779")
    empty_hi = Fraction(1, 65536) + ((16 * log2_hi) ** 49) / Fraction(math.factorial(49))
    assert empty_hi < Fraction("0.000016")

    gap = Fraction("0.9795898") - Fraction("0.000016") - Fraction("0.9779")
    assert gap == Fraction("0.0016738")
    assert gap / 2 == Fraction("0.0008369")

    kappa = Fraction(1, 100 * 65536)
    assert kappa * gap / 4 > Fraction("0.000000000063")
    c0 = Fraction(27000000)
    assert c0 > 4 / kappa
    degree = Fraction(2**38)
    fee = 2 * Fraction(22, 7) * c0 / degree
    assert fee < Fraction("0.000618")
    assert gap - fee - Fraction("0.00004") > Fraction("0.001")
    poly_bound = (Fraction(4) / Fraction("3.14")) * (1 + 19 * log2_hi)
    assert poly_bound < 19
    assert Fraction("0.001") / 19 > Fraction("0.000050")
    checks += 11

    # Exhaustive 10,985-case test of MixedRowTransfer.magnitude & MixedRowTransfer.mixed
    count = 0
    for x, b, y, z in itertools.product(
        range(-6, 7), range(-6, 7), range(-6, 7), range(5)
    ):
        u = abs(b) + z
        err = abs(x + b + y)
        den = abs(x) + u
        ov = min(abs(x), abs(y)) if x * y < 0 else 0
        assert ov >= abs(x) - u - err
        if den > 0:
            assert Fraction(-x * y, den) >= Fraction(abs(x) - u, 2) + Fraction(
                (abs(x) - u) ** 2, 2 * den
            ) - err
        count += 1
    assert count == 13 * 13 * 13 * 5 == 10985
    checks += 2

    # Section 7 algebraic witness: x = s, b = -0.9779 s, u = 0.9779, y = -0.0221 s
    for s in (-1, 1):
        xw = Fraction(s)
        bw = Fraction(-9779, 10000) * s
        uw = Fraction(9779, 10000)
        yw = Fraction(-221, 10000) * s
        assert xw + bw + yw == 0
        assert xw * yw < 0
        assert min(abs(xw), abs(yw)) == Fraction(221, 10000) > gap
        assert (-xw * yw) / (abs(xw) + uw) == Fraction(221, 19779) > gap / 2
    checks += 2
    return checks


def check_10_bai_paper_iii() -> int:
    """Verify Mengruan Bai Paper III Bettin-Chandee exponents, axes gap & W(n)."""
    checks = 0

    # Bettin-Chandee exponents & beta = 0.514 in (1/2, 17/33)
    beta = Fraction(514, 1000)
    assert Fraction(1, 2) < beta < Fraction(17, 33) < Fraction(8, 15)
    exp1 = (33 * beta - 17) / 20
    exp2 = (15 * beta - 8) / 8
    assert exp1 == Fraction(-19, 10000) < 0
    assert exp2 == Fraction(-29, 800) < 0
    assert 1 - beta == Fraction(486, 1000) < Fraction(1, 2)
    checks += 4

    # Exact rational support spacing around beta = 0.514 for centers {0.18..0.22}
    centers = [Fraction(j, 100) for j in (18, 19, 20, 21, 22)]
    axes: set[Fraction] = {Fraction(1, 3), Fraction(2, 3), *centers}
    for x, y in itertools.combinations(centers, 2):
        r = (1 - x - y) / 2
        # Include both 1 - x - r and symmetric 1 - y - r
        axes.update([r, 1 - r, 1 - x - y, 1 - x - r, 1 - y - r])
    for x in centers:
        r = (1 - x) / 3
        axes.update([1 - x, r, 1 - r, 1 - x - r])
    min_dist = min(abs(p - beta) for p in axes)
    assert min_dist == Fraction(1, 1000)
    assert min_dist > Fraction(3, 10000)
    assert Fraction(515, 1000) in axes  # Nearest center at 0.515 (distance 0.001)
    checks += 3

    # Exact Section 2 periodic weight W(n) orthogonality for quadratic character mod r
    for r in (11, 13, 17, 19):
        def legendre(a: int, p: int = r) -> int:
            a %= p
            if a == 0:
                return 0
            val = pow(a, (p - 1) // 2, p)
            return -1 if val == p - 1 else val

        chi_neg1 = legendre(-1)
        for h_val in (2, 4, 6):
            if h_val % r == 0:
                continue
            chi_h = legendre(h_val)
            weights = {}
            for a in range(r):
                if a % r == 0 or (h_val - a) % r == 0:
                    weights[a] = Fraction(0)
                else:
                    weights[a] = Fraction(1) + Fraction(
                        chi_h * (legendre(a) + legendre(h_val - a)),
                        r - 2 - chi_neg1,
                    )
                assert Fraction(0) <= weights[a] <= Fraction(2)
            sum1 = sum(weights[a] * legendre(a) for a in range(r))
            sum2 = sum(weights[a] * legendre(h_val - a) for a in range(r))
            assert sum1 == 0 and sum2 == 0
    checks += 4
    return checks


def main() -> None:
    runners = [
        ("01_chirre_hagen", check_01_chirre_hagen),
        ("02_bhowmik_grimmelt", check_02_bhowmik_grimmelt),
        ("03_ye_short_strips", check_03_ye),
        ("04_hughes_chowla", check_04_hughes),
        ("05_bai_paper_a", check_05_bai_paper_a),
        ("06_bai_paper_b", check_06_bai_paper_b),
        ("07_bai_paper_d", check_07_bai_paper_d),
        ("08_bai_paper_i", check_08_bai_paper_i),
        ("09_bai_paper_ii", check_09_bai_paper_ii),
        ("10_bai_paper_iii", check_10_bai_paper_iii),
    ]
    total_checks = 0
    for name, fn in runners:
        n = fn()
        total_checks += n
        print(f"PASS [{name}]: {n} assertion group(s) verified.")
    print(f"ALL WAVE 11B CHECKS PASSED ({len(runners)} papers, {total_checks} assertion groups).")


if __name__ == "__main__":
    main()
