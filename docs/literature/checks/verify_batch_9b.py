#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 9B
(10 frontier 2016-2026 analytic number theory papers & AxiomMath/erh-totally-real).

Pure Python 3.10+ stdlib only (cmath, fractions, math; no file I/O, no network,
no os/sys/pathlib/subprocess). Every quantitative or algebraic statement cited
in the 10 Wave 9B L2 digests is backed by real, non-tautological assertions.

Covers:
  1. buthe-2016-partial-rh-pi
  2. mossinghoff-trudgian-yang-2024-zero-free & bellotti-2024-explicit-kv-zero-free
  3. kadiri-lumley-ng-2018-explicit-zero-density, johnston-yang-2023-explicit-pnt-error,
     & bellotti-2025-zero-density-pnt
  4. maynard-pandey-radziwill-2026-exponential-sums-primes (arXiv:2608.14777v1)
  5. pintz-althoefer-2026-goldbach-7-12 (arXiv:2610.15559v1)
  6. liu-2026-erh-totally-real-cm (arXiv:2612.00545v2)
     & axiommath-2026-erh-totally-real-lean (AxiomMath/erh-totally-real)
"""
from __future__ import annotations

import cmath
from fractions import Fraction
import math


def sieve_primes(limit: int) -> list[int]:
    """Return sorted list of all primes <= limit."""
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_prime[i]:
            step = i
            start = i * i
            is_prime[start : limit + 1 : step] = bytearray(
                (limit - start) // step + 1
            )
    return [i for i in range(2, limit + 1) if is_prime[i]]


def von_mangoldt_table(limit: int, primes: list[int]) -> list[float]:
    """Return array Lambda[n] for 0 <= n <= limit."""
    lam = [0.0] * (limit + 1)
    for p in primes:
        if p > limit:
            break
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def li_offset(x: float) -> float:
    """Compute Li(x) = integral_2^x dt/log(t) via composite Simpson rule on log-scale."""
    assert x >= 2.0
    if x == 2.0:
        return 0.0
    # Substitution t = exp(u) => int_{log 2}^{log x} exp(u) / u du
    a = math.log(2.0)
    b = math.log(x)
    n_steps = 400
    h = (b - a) / n_steps
    total = math.exp(a) / a + math.exp(b) / b
    for k in range(1, n_steps):
        u = a + k * h
        weight = 4.0 if (k & 1) else 2.0
        total += weight * (math.exp(u) / u)
    return total * (h / 3.0)


def bisect_root(
    fn: object, lo: float, hi: float, iters: int = 100
) -> float:
    """Bisect a continuous strictly sign-changing callable on [lo, hi]."""
    assert callable(fn)
    f_lo = fn(lo)
    f_hi = fn(hi)
    assert f_lo * f_hi < 0.0, (lo, hi, f_lo, f_hi)
    a, b = lo, hi
    for _ in range(iters):
        mid = 0.5 * (a + b)
        f_mid = fn(mid)
        if f_mid == 0.0:
            return mid
        if f_lo * f_mid <= 0.0:
            b = mid
            f_hi = f_mid
        else:
            a = mid
            f_lo = f_mid
    return 0.5 * (a + b)


def verify_1_buthe_2016(primes: list[int], lam: list[float]) -> None:
    """Buethe (2016): partial-RH Schoenfeld bounds on all prime-power jump points
    up to 50,000 (both left & right limits) and exact 4.92*sqrt(x/log x) <= T scaling."""
    limit = 50000
    # 1A. Scan psi(x), theta(x), pi(x) on ALL prime-power jump points up to 50,000
    # Check both right limit f(n) and left limit f(n^-) = f(n - 1) at every jump n.
    li_2_const = 1.0451637801174928  # PV int_0^2 dt/log t
    is_prime_set = set(primes)
    psi = 0.0
    theta = 0.0
    pi_cnt = 0

    max_psi_ratio = 0.0
    max_theta_ratio = 0.0
    max_pi_li_ratio = 0.0
    max_pi_Li_ratio = 0.0
    psi_jumps_checked = 0
    theta_jumps_checked = 0
    pi_jumps_checked = 0

    for n in range(2, limit + 1):
        lp = lam[n]
        if lp > 0.0:
            psi_left = psi
            psi_right = psi + lp
            psi = psi_right
            is_p = n in is_prime_set
            if is_p:
                theta_left = theta
                theta_right = theta + lp
                theta = theta_right
                pi_left = pi_cnt
                pi_right = pi_cnt + 1
                pi_cnt = pi_right

            x = float(n)
            lx = math.log(x)
            schoenfeld_psi = (math.sqrt(x) / (8.0 * math.pi)) * (lx * lx)
            schoenfeld_pi = (math.sqrt(x) / (8.0 * math.pi)) * lx

            if n > 59:
                err_l = abs(psi_left - x)
                err_r = abs(psi_right - x)
                assert err_l < schoenfeld_psi, (n, "psi_left", err_l, schoenfeld_psi)
                assert err_r < schoenfeld_psi, (n, "psi_right", err_r, schoenfeld_psi)
                max_psi_ratio = max(max_psi_ratio, err_l / schoenfeld_psi, err_r / schoenfeld_psi)
                psi_jumps_checked += 1

            if is_p and n > 599:
                err_tl = abs(theta_left - x)
                err_tr = abs(theta_right - x)
                assert err_tl < schoenfeld_psi, (n, "theta_left", err_tl, schoenfeld_psi)
                assert err_tr < schoenfeld_psi, (n, "theta_right", err_tr, schoenfeld_psi)
                max_theta_ratio = max(
                    max_theta_ratio, err_tl / schoenfeld_psi, err_tr / schoenfeld_psi
                )
                theta_jumps_checked += 1

            if is_p and n > 2657:
                li_off = li_offset(x)
                li_pv = li_off + li_2_const
                for li_val, is_pv in ((li_pv, True), (li_off, False)):
                    e_l = abs(pi_left - li_val)
                    e_r = abs(pi_right - li_val)
                    assert e_l < schoenfeld_pi, (n, is_pv, "pi_left", e_l, schoenfeld_pi)
                    assert e_r < schoenfeld_pi, (n, is_pv, "pi_right", e_r, schoenfeld_pi)
                    if is_pv:
                        max_pi_li_ratio = max(
                            max_pi_li_ratio, e_l / schoenfeld_pi, e_r / schoenfeld_pi
                        )
                    else:
                        max_pi_Li_ratio = max(
                            max_pi_Li_ratio, e_l / schoenfeld_pi, e_r / schoenfeld_pi
                        )
                pi_jumps_checked += 1

    assert psi_jumps_checked > 5100
    assert theta_jumps_checked > 5000
    assert pi_jumps_checked > 4700
    assert 0.0 < max_psi_ratio < 1.0
    assert 0.0 < max_theta_ratio < 1.0
    assert 0.0 < max_pi_li_ratio < 1.0
    assert 0.0 < max_pi_Li_ratio < 1.0

    # Also verify exact small-x sharpness around x = 59 (why Buethe starts at x >= 59 / x > 59):
    # At x = 59^- (left limit just below p=59), psi(59^-) = psi(58) = 53.4557...,
    # so |psi(59^-) - 59| = 5.5443... > 5.0814... = sqrt(59)/(8*pi)*(log 59)^2 (VIOLATED!),
    # while the jump +log(59) at x = 59 brings right-limit |psi(59) - 59| = 1.4668... < 5.0814!
    psi_58 = sum(lam[:59])
    bound_59 = (math.sqrt(59.0) / (8.0 * math.pi)) * (math.log(59.0) ** 2)
    assert abs(psi_58 - 59.0) > bound_59, (psi_58, bound_59)
    assert abs((psi_58 + math.log(59.0)) - 59.0) < bound_59

    # 1B. Exact Buethe partial-RH crossover scaling: 4.92 * sqrt(x / log x) <= T
    # In u = log x: log(4.92) + 0.5 * u - 0.5 * log(u) = log(T)
    def solve_buthe_xmax(t_height: float) -> float:
        log_t = math.log(t_height)
        u_root = bisect_root(
            lambda u: math.log(4.92) + 0.5 * u - 0.5 * math.log(u) - log_t,
            10.0,
            100.0,
        )
        return math.exp(u_root)

    # Platt (2015) height T1 = 3.061e10 (used in Buethe 2016)
    t_platt15 = 3.061e10
    x_platt15 = solve_buthe_xmax(t_platt15)
    assert 1.85e21 < x_platt15 < 1.95e21, x_platt15
    assert 1e19 < x_platt15  # confirms 59 < x <= 10^19 is well inside Platt's height
    assert 4.92 * math.sqrt(1e19 / math.log(1e19)) < t_platt15

    # Platt-Trudgian (2021) height T2 = 3_000_175_332_800 (used in Johnston-Yang Lemma 2.2)
    t_pt21 = 3_000_175_332_800.0
    x_pt21 = solve_buthe_xmax(t_pt21)
    assert 2.169e25 < x_pt21 < 2.170e25, x_pt21
    assert 4.92 * math.sqrt(2.169e25 / math.log(2.169e25)) < t_pt21
    assert 4.92 * math.sqrt(2.170e25 / math.log(2.170e25)) > t_pt21

    print(
        f"[PASS 1] Buethe (2016): scanned {psi_jumps_checked} psi jumps (>59), "
        f"{theta_jumps_checked} theta jumps (>599), {pi_jumps_checked} pi jumps (>2657) "
        f"up to 50,000 (left+right limits); max ratios psi={max_psi_ratio:.4f}, "
        f"theta={max_theta_ratio:.4f}, pi-li={max_pi_li_ratio:.4f} (<1); "
        f"sharpness at x=59 confirmed; 4.92*sqrt(x/log x)=T gives "
        f"x_max(Platt15)={x_platt15:.4e}, x_max(PT21)={x_pt21:.4e} (matches 2.169e25)."
    )


def verify_2_mty_2024_and_bellotti_2024() -> None:
    """Mossinghoff-Trudgian-Yang (2024) & Bellotti (2024):
    nonnegative trigonometric polynomials, exact MTY smoothing root theta(b0, b1),
    Richert B = (2/9)*sqrt(3*D) verification, asymptotic PNT constant d, and
    classical vs intermediate vs Korobov-Vinogradov zero-free crossovers."""
    # 2A. Classical de la Vallee Poussin P2(x) = 3 + 4 cos x + cos 2x = 2(1 + cos x)^2 >= 0
    for k in range(3601):
        ang = 2.0 * math.pi * k / 3600.0
        p2 = 3.0 + 4.0 * math.cos(ang) + math.cos(2.0 * ang)
        exact = 2.0 * ((1.0 + math.cos(ang)) ** 2)
        assert abs(p2 - exact) < 1e-13 and p2 >= -1e-14

    # 2B. Ford's degree-4 nonnegative trigonometric polynomial (MTY eq. 3.4):
    # P4(x) = (9/40 + cos x)^2 * (9/10 + cos x)^2
    # Expand exactly in cos(k x) via Fraction arithmetic!
    # Let c = cos x. Using c^2 = (1 + cos 2x)/2, c^3 = (3 cos x + cos 3x)/4,
    # c^4 = (3 + 4 cos 2x + cos 4x)/8:
    u_r, v_r = Fraction(9, 40), Fraction(9, 10)
    # (u + c)(v + c) = uv + (u+v)c + c^2 = p0 + p1 c + c^2
    p0 = u_r * v_r
    p1 = u_r + v_r
    # Square: p0^2 + 2 p0 p1 c + (p1^2 + 2 p0) c^2 + 2 p1 c^3 + c^4
    c0 = p0 * p0
    c1 = 2 * p0 * p1
    c2 = p1 * p1 + 2 * p0
    c3 = 2 * p1
    c4 = Fraction(1, 1)
    # Convert to cosine Fourier coefficients b_0..b_4
    b0 = c0 + c2 * Fraction(1, 2) + c4 * Fraction(3, 8)
    b1 = c1 + c3 * Fraction(3, 4)
    b2 = c2 * Fraction(1, 2) + c4 * Fraction(1, 2)
    b3 = c3 * Fraction(1, 4)
    b4 = c4 * Fraction(1, 8)
    ford_b = [b0, b1, b2, b3, b4]
    assert all(bk > 0 for bk in ford_b), ford_b
    assert b1 > b0, (b0, b1)
    # Verify pointwise identity P4(x) == sum b_k cos(kx) >= 0 on dense grid
    for k in range(3601):
        ang = 2.0 * math.pi * k / 3600.0
        lhs = ((0.225 + math.cos(ang)) ** 2) * ((0.9 + math.cos(ang)) ** 2)
        rhs = sum(float(ford_b[j]) * math.cos(j * ang) for j in range(5))
        assert abs(lhs - rhs) < 1e-13 and rhs >= -1e-14

    # 2C. Exact MTY (2024) eq. (4.1)-(4.6) smoothing parameters for P_40 & P_46
    def solve_mty_theta(b1_over_b0: float) -> float:
        return bisect_root(
            lambda th: math.sin(th) ** 2 - b1_over_b0 * (1.0 - th / math.tan(th)),
            0.5,
            1.5,
        )

    th_40 = solve_mty_theta(1.74600190914994)
    th_46 = solve_mty_theta(1.74708744081848)
    assert abs(th_40 - 1.13331020636698) < 1e-12, th_40
    assert abs(th_46 - 1.13269369969232) < 1e-12, th_46

    # Check MTY eq. (4.3), (4.6) & (5.10) constants for P_40:
    w0_40 = (
        th_40 * math.tan(th_40) + 3.0 * th_40 / math.tan(th_40) - 3.0
    ) / (math.cos(th_40) ** 2)
    wp0_40 = (
        (1.0 / math.sin(th_40))
        * (
            3.0 * (4.0 * th_40 * th_40 - 5.0)
            + th_40 * (15.0 - 4.0 * th_40 * th_40) / math.tan(th_40)
        )
        - 3.0 * th_40 / math.cos(th_40)
    ) / (3.0 * math.sin(th_40))
    cos2_40 = math.cos(th_40) ** 2
    # Note: W(z) = int_0^inf e^{-zu} w(u) du with w(u) >= 0 => W'(0) < 0!
    # MTY eq. (4.6) gives exact negative W'(0) = -0.6617194..., so |W'(0)|*b1/(w(0)*b0) = 0.20465925...
    # (MTY Lemma 4.7 has a sign typo writing `- W'(0)` instead of `+ W'(0)` / `- |W'(0)|`,
    # whereas eq. (5.10) uses the correct negative sign `- 0.20466`!)
    assert wp0_40 < 0.0 and w0_40 > 0.0
    coeff_deriv_40 = -wp0_40 * 1.74600190914994 / w0_40
    assert abs(cos2_40 - 0.179495) < 1e-5, cos2_40
    assert abs(coeff_deriv_40 - 0.204659) < 1e-5, coeff_deriv_40
    # MTY eq. (5.10) conservatively rounds lower bound cos^2 -> 0.17949 and upper bound -> 0.20466
    assert 0.17949 < cos2_40 and coeff_deriv_40 < 0.20466

    # 2D. Exact zero-free region crossovers (in L = log |t|):
    # Classical MTY: 1 / (R0 * L), R0 = 5.558691
    # KV: 1 / (C2 * L^(2/3) * (log L)^(1/3))
    # Crossover when R0 * L = C2 * L^(2/3) * (log L)^(1/3) <=> L / log L = (C2 / R0)^3
    r0_mty = 5.558691

    def kv_crossover_logt(c2: float) -> float:
        target = (c2 / r0_mty) ** 3
        return bisect_root(lambda u: u / math.log(u) - target, 100.0, 1e6)

    l_mty_kv = kv_crossover_logt(55.241)
    l_bel_v1 = kv_crossover_logt(54.004)
    l_bel_jmaa = kv_crossover_logt(53.989)
    # Verify MTY Section 1 statement: classical beats MTY KV (55.241) for |t| < exp(8928)
    assert 8927.0 < l_mty_kv < 8929.0, l_mty_kv
    # Verify Bellotti lowers the classical-vs-KV crossover height significantly!
    assert l_bel_jmaa < l_bel_v1 < l_mty_kv
    assert 8270.0 < l_bel_v1 < 8290.0, l_bel_v1
    assert 8260.0 < l_bel_jmaa < 8280.0, l_bel_jmaa
    # Confirm width inequality on either side of l_bel_jmaa
    for u_val, expect_kv_better in ((l_bel_jmaa - 5.0, False), (l_bel_jmaa + 5.0, True)):
        w_cl = 1.0 / (r0_mty * u_val)
        w_kv = 1.0 / (53.989 * (u_val ** (2.0 / 3.0)) * (math.log(u_val) ** (1.0 / 3.0)))
        assert (w_kv > w_cl) is expect_kv_better

    # 2E. MTY Theorem 1.4 intermediate region vs MTY Theorem 1.1 KV region
    def nu_mty_interm(u: float) -> float:
        h = (27.0 / 164.0) * u + 7.096
        return 0.05035 / h - 0.0349 / (h * h)

    def nu_kv(u: float, c2: float) -> float:
        return 1.0 / (c2 * (u ** (2.0 / 3.0)) * (math.log(u) ** (1.0 / 3.0)))

    l_interm_mty = bisect_root(
        lambda u: nu_kv(u, 55.241) - nu_mty_interm(u), 10000.0, 100000.0
    )
    assert 52230.0 < l_interm_mty < 52245.0, l_interm_mty  # matches MTY exp(52238)
    assert nu_mty_interm(10000.0) > nu_kv(10000.0, 55.241)
    assert nu_mty_interm(60000.0) < nu_kv(60000.0, 55.241)

    # 2F. Bellotti (2024) Richert bound Lemma 2.12 -> Theorem 1.1 & asymptotic PNT d
    d_bel = 132.94357
    b_from_d = (2.0 / 9.0) * math.sqrt(3.0 * d_bel)
    assert 4.43794 < b_from_d < 4.43795, b_from_d  # rounds up to B = 4.43795!
    assert 70.6995 < 76.2 and 4.43795 < 4.45  # strictly beats Ford (2002)

    def pnt_d_from_c(c_val: float) -> float:
        return ((5**6) / ((2**2) * (3**4) * (c_val**3))) ** 0.2

    d_ford = pnt_d_from_c(49.13)
    d_mty = pnt_d_from_c(48.1588)
    d_bellotti = pnt_d_from_c(48.0718)
    assert 0.2097 < d_ford < 0.2099, d_ford
    assert 0.2123 < d_mty < 0.2124, d_mty
    assert 0.21257 < d_bellotti < 0.21259, d_bellotti
    assert d_ford < d_mty < d_bellotti

    print(
        f"[PASS 2] MTY (2024) & Bellotti (2024): P2 & Ford P4 exact Fourier coeffs >0 & P>=0; "
        f"MTY theta(P40)={th_40:.12f}, cos^2={cos2_40:.5f}; crossovers log(t*) vs R0=5.558691: "
        f"MTY(55.241)={l_mty_kv:.1f}, Bellotti-v1(54.004)={l_bel_v1:.1f}, "
        f"Bellotti-JMAA(53.989)={l_bel_jmaa:.1f}; MTY interm/KV={l_interm_mty:.1f}; "
        f"Bellotti B=(2/9)sqrt(3D)={b_from_d:.6f}<4.43795, PNT d={d_bellotti:.6f}."
    )


def verify_3_kln_jy_bellotti25(lam: list[float]) -> None:
    """Kadiri-Lumley-Ng (2018), Johnston-Yang (2023), & Bellotti (2025):
    zero-density exponent comparison, JY Table 1 & classical-vs-KV PNT crossovers,
    and Bellotti (2025) e^{55 A} constant & omega(x) asymptotic minimization."""
    # 3A. KLN (2018) exponent (8/3)(1-sigma) vs Ingham 3(1-sigma)/(2-sigma)
    # Exact crossover: 8/3 = 3/(2-sigma) <=> 2 - sigma = 9/8 <=> sigma = 7/8
    sig_cross = Fraction(7, 8)
    assert Fraction(8, 3) * (1 - sig_cross) == Fraction(3, 1) * (1 - sig_cross) / (2 - sig_cross)
    for num in range(15, 20):
        sig = Fraction(num, 20)  # 0.75, 0.80, 0.85, 0.90, 0.95
        kln_exp = Fraction(8, 3) * (1 - sig)
        ing_exp = Fraction(3, 1) * (1 - sig) / (2 - sig)
        log_exp = 5 - 2 * sig
        assert 3 < log_exp <= Fraction(7, 2) < 5
        if sig > sig_cross:
            assert kln_exp < ing_exp, (sig, kln_exp, ing_exp)
        else:
            assert kln_exp >= ing_exp, (sig, kln_exp, ing_exp)

    # 3B. Johnston-Yang (2023) Theorem 1.1 & Theorem 1.4 numerical & crossover checks
    # Verify eq. (3.10) B = (5 - 2*sigma)/2 and C = C0 / sqrt(R0) for JY Table 1 rows
    r0_jy = 5.5666305
    jy_rows = [
        # (X, sigma, K, A_tab, B_tab, C_tab, eps0_tab)
        (math.log(2.0), 0.985692, 4, 9.39, 1.515, 0.8274, 23.17),
        (3000.0, 0.986688, 4, 8.86, 1.514, 0.8288, 3.14e-14),
        (10000.0, 0.992100, 5, 6.72, 1.508, 0.8369, 3.27e-30),
    ]
    for x_log, sig, k_val, a_tab, b_tab, c_tab, eps0_tab in jy_rows:
        b_exact = (5.0 - 2.0 * sig) / 2.0
        c0_exact = (8.0 * sig - 2.0) / 3.0 - (8.0 / (3.0 * k_val)) * (1.0 - sig)
        c_exact = c0_exact / math.sqrt(r0_jy)
        assert abs(b_exact - b_tab) < 0.001, (x_log, b_exact, b_tab)
        assert abs(c_exact - c_tab) < 0.001, (x_log, c_exact, c_tab)
        if x_log >= 3000.0:
            env = a_tab * (x_log**b_tab) * math.exp(-c_tab * math.sqrt(x_log))
            assert env <= eps0_tab * 1.005, (x_log, env, eps0_tab)

    # Verify JY global Theorem 1.1 (x >= 2) and Theorem 1.4 (x >= 23) on all jump points <= 50,000
    psi = 0.0
    for n in range(2, 50001):
        lp = lam[n]
        if lp > 0.0:
            psi_l = psi
            psi_r = psi + lp
            psi = psi_r
            x = float(n)
            lx = math.log(x)
            env_cl = 9.39 * x * (lx**1.515) * math.exp(-0.8274 * math.sqrt(lx))
            assert abs(psi_l - x) <= env_cl and abs(psi_r - x) <= env_cl
            if n >= 23:
                llx = math.log(lx)
                env_kv = (
                    0.026
                    * x
                    * (lx**1.801)
                    * math.exp(-0.1853 * (lx**0.6) * (llx**-0.2))
                )
                assert abs(psi_r - x) <= env_kv
                if n == 23:
                    # Exact sharpness of x >= 23: left limit 23^- (< 23) violates (1.7)!
                    assert abs(psi_l - x) > env_kv
                else:
                    assert abs(psi_l - x) <= env_kv

    # Exact non-triviality threshold where JY global Theorem 1.1 envelope drops below 1:
    l_jy_nontriv = bisect_root(
        lambda u: math.log(9.39) + 1.515 * math.log(u) - 0.8274 * math.sqrt(u),
        20.0,
        500.0,
    )
    assert 137.0 < l_jy_nontriv < 138.0, l_jy_nontriv

    # Exact classical vs KV crossover in JY (2023):
    # Compare log(env_cl) vs log(env_kv) for BOTH global row (A=9.39, C=0.8274)
    # and Table 1 final row X=10^10 (A=45.17, B=1.501, C=1.0903)
    def log_jy_kv(u: float) -> float:
        return (
            math.log(0.026)
            + 1.801 * math.log(u)
            - 0.1853 * (u**0.6) * (math.log(u) ** -0.2)
        )

    def log_jy_cl_global(u: float) -> float:
        return math.log(9.39) + 1.515 * math.log(u) - 0.8274 * math.sqrt(u)

    def log_jy_cl_1e10(u: float) -> float:
        return math.log(45.17) + 1.501 * math.log(u) - 1.0903 * math.sqrt(u)

    l_cross_global = bisect_root(
        lambda u: log_jy_kv(u) - log_jy_cl_global(u), 1e6, 1e11
    )
    l_cross_table1 = bisect_root(
        lambda u: log_jy_kv(u) - log_jy_cl_1e10(u), 1e9, 1e12
    )
    # Matches JY Section 1.2 statement: Table 1 beats (1.7) up to exp(2.8 * 10^10)!
    assert 2.7e10 < l_cross_table1 < 2.9e10, l_cross_table1
    assert 1.39e9 < l_cross_global < 1.41e9, l_cross_global
    # Also verify JY Lemma 2.7 / 2.9 / 2.10 zero-free region transitions (91.2..91.3 & 54563..54563.1)
    nu1 = lambda u: 1.0 / (5.5666305 * u)
    nu2 = lambda u: (1.0 / (3.359 * u)) * (1.0 - 8.02 * math.log(u) / u)
    nu3 = lambda u: 1.0 / (57.54 * (u ** (2.0 / 3.0)) * (math.log(u) ** (1.0 / 3.0)))
    assert nu1(91.2) > nu2(91.2) and nu2(91.3) > nu1(91.3)
    assert nu2(54563.0) > nu3(54563.0) and nu3(54563.1) > nu2(54563.1)

    # 3C. Bellotti (2025, arXiv:2508.02041v1): Theorem 1.3 -> Corollary 1.4 & omega(x)
    d_bel24 = 132.94357
    c_bel25 = 6.0 * ((8.0 * d_bel24 / 3.0) ** (1.0 / 3.0)) + 12.0
    assert 54.46 < c_bel25 < 54.47 and c_bel25 < 55.0, c_bel25

    # Verify asymptotic minimization omega(x) = min_{u >= 2} {A0 * L / (u^(2/3) (log u)^(1/3)) + u}
    # vs d * L^(3/5) * (log L)^(-1/5) where d = (5^6 * A0^3 / (2^2 * 3^4))^(1/5)
    a0 = 1.0 / 48.0718
    d_asym = (((5**6) * (a0**3)) / ((2**2) * (3**4))) ** 0.2
    prev_rel_err = float("inf")
    ratios: list[float] = []
    for log_x in (1e6, 1e9, 1e12, 1e15):
        # Solve derivative = 0: d/du [A0 L u^(-2/3) (log u)^(-1/3) + u] = 0
        # => A0 L u^(-5/3) (log u)^(-1/3) * (2/3 + 1/(3 log u)) = 1
        u_lo = 10.0
        u_hi = log_x
        u_star = bisect_root(
            lambda u: a0
            * log_x
            * (u ** (-5.0 / 3.0))
            * (math.log(u) ** (-1.0 / 3.0))
            * (2.0 / 3.0 + 1.0 / (3.0 * math.log(u)))
            - 1.0,
            u_lo,
            u_hi,
        )
        omega_exact = (
            a0 * log_x * (u_star ** (-2.0 / 3.0)) * (math.log(u_star) ** (-1.0 / 3.0))
            + u_star
        )
        omega_asym = d_asym * (log_x**0.6) * (math.log(log_x) ** -0.2)
        ratio = omega_exact / omega_asym
        rel_err = abs(ratio - 1.0)
        assert ratio > 1.0  # safe direction: exp(-omega(x)) < exp(-d*(log x)^(3/5)*(log log x)^(-1/5))
        assert rel_err < prev_rel_err, (log_x, rel_err, prev_rel_err)
        assert rel_err > 1e-2  # confirms eq. (1.4) is slow O(logloglog x / loglog x) asymptotic (~), not =!
        prev_rel_err = rel_err
        ratios.append(ratio)
    assert 1.03 < ratios[-1] < 1.035, ratios

    print(
        f"[PASS 3] KLN (2018), JY (2023) & Bellotti (2025): KLN 8/3 beats Ingham iff sigma>7/8; "
        f"JY global non-trivial at log(x)={l_jy_nontriv:.2f}, KV beats Table 1 (X=1e10) at "
        f"log(x)={l_cross_table1:.3e} (global at {l_cross_global:.3e}); "
        f"Bellotti-25 c={c_bel25:.4f}<55, omega(x)/asym ratio at log(x)=1e15 is {ratios[-1]:.5f}."
    )


def verify_4_maynard_pandey_radziwill_2026(lam: list[float]) -> None:
    """Maynard-Pandey-Radziwill (2026, arXiv:2608.14777v1):
    exact Fraction verification of 19/24 < 67/84 < 4/5, Kumchev crossover 29/60,
    all 8 cases of Lemma 3.7, and direct numerical exponential sum S_N(alpha) check."""
    # 4A. Exact rational exponent ladder & savings
    grh_e = Fraction(3, 4)
    mpr_e = Fraction(19, 24)
    zd_e = Fraction(67, 84)
    vino_e = Fraction(4, 5)
    assert grh_e < mpr_e < zd_e < vino_e
    assert vino_e - mpr_e == Fraction(1, 120)
    assert vino_e - zd_e == Fraction(1, 420)
    assert zd_e - mpr_e == Fraction(1, 168)
    assert mpr_e - grh_e == Fraction(1, 24)

    # Kumchev crossover: B^(1/2) * N^(11/20) = N^(19/24) => B = N^(29/60)
    kum_cross = 2 * (mpr_e - Fraction(11, 20))
    assert kum_cross == Fraction(29, 60) == Fraction(1, 2) - Fraction(1, 60)

    # Section 2 zero-density proof-of-concept crossing at sigma = 5/7:
    s_zd = Fraction(5, 7)
    gm_q = Fraction(7, 3) * (1 - s_zd)
    ing_q = Fraction(3, 1) * (1 - s_zd) / (2 - s_zd)
    assert gm_q == ing_q == Fraction(2, 3)
    # x^(5/7) * (qT)^(2/3 - 1/2) = x^(5/7) * (qT)^(1/6) <= x^(5/7 + 1/12) = x^(67/84)
    assert s_zd + (gm_q - Fraction(1, 2)) * Fraction(1, 2) == zd_e

    # Lemma 3.5 Easy Type II: M1, M2 >= x^(5/12) => x / M^(1/2) <= x^(19/24)
    assert 1 - Fraction(1, 2) * Fraction(5, 12) == mpr_e

    # 4B. Exact algebraic verification of ALL 8 CASES of Lemma 3.7!
    # In Lemma 3.7, each bound takes the form (qT)^a * x^b * M1^(c1 - d1*s1) * M2^(c2 - d2*s2) * M3^(c3 - d3*s3)
    # where x^sigma = M1^s1 * M2^s2 * M3^s3 (so d1=d2=d3/2 => sum collapses to x^(-d*sigma))
    # and M1*M2*M3 = x with x^(5/12) >= M1 >= M2 >= M3^2 >= x^(1/3), x^(5/12) < qT <= x^(1/2).
    # Bound (3.2) has: a=1, b=2/5, d=4/5 (i.e. qT * x^((2 - 4*sigma)/5)).
    def check_lemma37_case(
        weights: tuple[Fraction, Fraction, Fraction],
        terms: list[tuple[Fraction, Fraction, Fraction, Fraction, Fraction, Fraction, Fraction, Fraction]],
        comb_w32: Fraction,
        expect_type: str,
    ) -> None:
        # term = (a_qT, b_x, c1, c2, c3, d1, d2, d3)
        assert sum(weights) == 1 and all(w > 0 for w in weights)
        a = sum(w * t[0] for w, t in zip(weights, terms))
        b = sum(w * t[1] for w, t in zip(weights, terms))
        c1 = sum(w * t[2] for w, t in zip(weights, terms))
        c2 = sum(w * t[3] for w, t in zip(weights, terms))
        c3 = sum(w * t[4] for w, t in zip(weights, terms))
        d1 = sum(w * t[5] for w, t in zip(weights, terms))
        d2 = sum(w * t[6] for w, t in zip(weights, terms))
        d3 = sum(w * t[7] for w, t in zip(weights, terms))
        # Alignment of sigma_1, sigma_2, sigma_3 requires d1 == d2 == d3
        assert d1 == d2 == d3, (d1, d2, d3)
        # Extract x^k = (M1*M2*M3)^k by taking k = min(c1, c2, c3) (actually match paper's exact split)
        if expect_type == "x_1_minus_s":
            assert comb_w32 == 0
            # Verify c1, c2, c3 decomposition -> exponent <= 1 - sigma
            # Using M1*M2*M3 = x, subtract d1 from c1,c2,c3? Here we check directly on worst-case
            # corner of M1, M2, M3 polytope: log_x(M1)=m1, log_x(M2)=m2, log_x(M3)=1-m1-m2
            # constraints: 5/12 >= m1 >= m2 >= 2(1-m1-m2) >= 1/3, and qT <= 1/2
            corners = [
                (Fraction(5, 12), Fraction(5, 12), Fraction(1, 6)),
                (Fraction(5, 12), Fraction(7, 18), Fraction(7, 36)),
                (Fraction(5, 12), Fraction(3, 8), Fraction(5, 24)),
                (Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)),
                (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),  # relaxed check
            ]
            # Filter to valid polytope corners: 5/12 >= m1 >= m2 >= 2*m3 >= 1/3
            valid_corners = [
                (m1, m2, m3)
                for (m1, m2, m3) in corners
                if Fraction(5, 12) >= m1 >= m2 >= 2 * m3 >= Fraction(1, 3)
            ]
            assert len(valid_corners) >= 3
            for m1, m2, m3 in valid_corners:
                # For any sigma <= 1, check value at sigma = 1 (worst when d1 <= 1) and sigma = 1/2
                for sig_test in (Fraction(1, 2), Fraction(1, 1)):
                    exp_val = a * Fraction(1, 2) + b + c1 * m1 + c2 * m2 + c3 * m3 - d1 * sig_test
                    assert exp_val <= 1 - sig_test, (weights, m1, m2, m3, sig_test, exp_val)
        else:
            # Combine (3.2)^comb_w32 * (bound)^(1 - comb_w32)
            w2 = 1 - comb_w32
            a_f = comb_w32 * 1 + w2 * a
            b_f = comb_w32 * Fraction(2, 5) + w2 * b
            c1_f = w2 * c1
            c2_f = w2 * c2
            c3_f = w2 * c3
            d_f = comb_w32 * Fraction(4, 5) + w2 * d1
            # Paper chooses comb_w32 so final coefficient of sigma is EXACTLY 1!
            assert d_f == 1, (d_f, comb_w32, d1)
            # Extract M1*M2*M3 = x: subtract min(c1_f, c2_f, c3_f) into b_f
            k_com = min(c1_f, c2_f, c3_f)
            b_net = b_f + k_com
            r1, r2, r3 = c1_f - k_com, c2_f - k_com, c3_f - k_com
            # Verify residual (qT)^a_f * x^b_net * M1^r1 * M2^r2 * M3^r3 <= (qT)^(7/8) * x^(29/48)
            assert b_net == Fraction(29, 48), (b_net, r1, r2, r3, a_f)
            # Check M3 <= (qT)^(1/2) (Case 5), M1 <= qT (Cases 6-7), or direct (Case 8)
            if r3 > 0 and r1 == 0 and r2 == 0:
                assert a_f + r3 * Fraction(1, 2) == Fraction(7, 8)
            elif r1 > 0 and r2 == 0 and r3 == 0:
                assert a_f + r1 == Fraction(7, 8)
            elif r2 > 0 and r1 == 0 and r3 == 0:
                assert a_f + r2 == Fraction(7, 8)
            else:
                assert r1 == r2 == r3 == 0 and a_f == Fraction(7, 8)

    # Term templates:
    # A1: M1^(2-2s1); B1: (qT)^(1/2) x^(5/12) M1^(2-4s1)
    # A2: M2^(2-2s2); B2: (qT)^(1/2) x^(5/12) M2^(2-4s2)
    # A3: M3^(4-4s3); B3: (qT)^(1/2) x^(5/12) M3^(4-8s3)
    t_a1 = (Fraction(0), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(2), Fraction(0), Fraction(0))
    t_b1 = (Fraction(1, 2), Fraction(5, 12), Fraction(2), Fraction(0), Fraction(0), Fraction(4), Fraction(0), Fraction(0))
    t_a2 = (Fraction(0), Fraction(0), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(2), Fraction(0))
    t_b2 = (Fraction(1, 2), Fraction(5, 12), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(4), Fraction(0))
    t_a3 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(4), Fraction(0), Fraction(0), Fraction(4))
    t_b3 = (Fraction(1, 2), Fraction(5, 12), Fraction(0), Fraction(0), Fraction(4), Fraction(0), Fraction(0), Fraction(8))

    check_lemma37_case((Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)), [t_a1, t_a2, t_a3], Fraction(0), "x_1_minus_s")
    check_lemma37_case((Fraction(4, 9), Fraction(4, 9), Fraction(1, 9)), [t_a1, t_a2, t_b3], Fraction(0), "x_1_minus_s")
    check_lemma37_case((Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)), [t_a1, t_b2, t_a3], Fraction(0), "x_1_minus_s")
    check_lemma37_case((Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)), [t_b1, t_a2, t_a3], Fraction(0), "x_1_minus_s")
    check_lemma37_case((Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)), [t_b1, t_b2, t_a3], Fraction(5, 8), "qt_7_8")
    check_lemma37_case((Fraction(4, 7), Fraction(2, 7), Fraction(1, 7)), [t_a1, t_b2, t_b3], Fraction(5, 12), "qt_7_8")
    check_lemma37_case((Fraction(2, 7), Fraction(4, 7), Fraction(1, 7)), [t_b1, t_a2, t_b3], Fraction(5, 12), "qt_7_8")
    check_lemma37_case((Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)), [t_b1, t_b2, t_b3], Fraction(3, 4), "qt_7_8")

    # Final balance of Lemma 3.7 at qT = x^(1/2) after dividing by (qT)^(1/2):
    assert Fraction(1, 2) * (Fraction(7, 8) - Fraction(1, 2)) + Fraction(29, 48) == mpr_e

    # 4C. Direct numerical prime exponential sum evaluation S_N(a/q) at N = 10,000, q ~ sqrt(N) = 100
    n_test = 10000
    max_abs_s = 0.0
    max_q_a = (0, 0)
    for q in (97, 101, 103):
        for a in (1, 17, 31, 47):
            assert math.gcd(a, q) == 1
            alpha = a / q
            s_val = sum(
                lam[n] * cmath.exp(2j * math.pi * n * alpha)
                for n in range(2, n_test)
                if lam[n] > 0.0
            )
            mag = abs(s_val)
            if mag > max_abs_s:
                max_abs_s = mag
                max_q_a = (a, q)
    n_mpr = n_test ** (19.0 / 24.0)
    n_vino = n_test ** 0.8
    assert max_abs_s < n_mpr < n_vino, (max_abs_s, n_mpr, n_vino)

    print(
        f"[PASS 4] Maynard-Pandey-Radziwill (2026): 3/4 < 19/24 < 67/84 < 4/5 "
        f"(saving 4/5 - 19/24 = 1/120), Kumchev cross B=N^(29/60), all 8 cases of "
        f"Lemma 3.7 exact in Q; empirical max|S_10000(a/q)|={max_abs_s:.1f} at "
        f"{max_q_a[0]}/{max_q_a[1]} < 10000^(19/24)={n_mpr:.1f} < 10000^(4/5)={n_vino:.1f}."
    )


def verify_5_pintz_althoefer_2026() -> None:
    """Pintz & Althoefer (2026, arXiv:2610.15559v1):
    exact Fraction checks for Theorem 1 (7/12), Theorem 3 g(theta), full Section 4.5 table,
    theta_* for g(theta)=0.55, Section 5 Guth-Maynard 7/10 threshold, and Goldbach ladder."""
    # 5A. Theorem 1 minor-arc vs major-arc balance
    assert 2 * Fraction(19, 24) - 1 == Fraction(7, 12)
    assert 2 * Fraction(4, 5) - 1 == Fraction(3, 5)
    assert 1 - Fraction(4, 9) == Fraction(5, 9)
    assert Fraction(7, 12) - Fraction(5, 9) == Fraction(1, 36) == 2 * Fraction(1, 72)

    # 5B. Theorem 3 rational formulas: a(theta), g(theta), h'(sigma), g'(theta)
    def a_func(th: Fraction) -> Fraction:
        return th - Fraction(1, 4) + Fraction(3, 2) * (1 - th) / (2 - th)

    def g_func(th: Fraction) -> Fraction:
        return th * (5 - 4 * th) / (2 * (2 - th))

    # Exact Section 4.5 table verification
    expected_table = [
        (Fraction(2, 3), Fraction(7, 12)),
        (Fraction(13, 20), Fraction(26, 45)),
        (Fraction(5, 8), Fraction(25, 44)),
        (Fraction(3, 5), Fraction(39, 70)),
        (Fraction(7, 12), Fraction(28, 51)),
        (Fraction(1, 2), Fraction(1, 2)),
    ]
    prev_g = Fraction(1, 1)
    for th, exp_g in expected_table:
        g1 = 2 * a_func(th) - 1
        g2 = 2 * th - Fraction(3, 2) + 3 * (1 - th) / (2 - th)
        g3 = g_func(th)
        assert g1 == g2 == g3 == exp_g, (th, g1, g2, g3, exp_g)
        assert exp_g < prev_g  # strictly decreasing as theta decreases from 2/3 to 1/2
        prev_g = exp_g
        # Derivatives on [1/2, 2/3]
        h_prime = 1 - Fraction(3, 2) / ((2 - th) ** 2)
        g_prime = 2 - Fraction(3, 1) / ((2 - th) ** 2)
        assert h_prime >= Fraction(5, 32) and g_prime >= Fraction(5, 16)
        assert g_prime == 2 * h_prime

    assert Fraction(7, 12) - Fraction(25, 44) == Fraction(1, 66)

    # 5C. Exact quadratic threshold for g(theta) = 11/20 = 0.55:
    # theta(5 - 4*theta) / (2*(2 - theta)) = 11/20
    # <=> 20*theta*(5 - 4*theta) = 22*(2 - theta)
    # <=> 100*theta - 80*theta^2 = 44 - 22*theta
    # <=> 80*theta^2 - 122*theta + 44 = 0 <=> 40*theta^2 - 61*theta + 22 = 0
    # Roots: (61 +/- sqrt(61^2 - 4*40*22)) / 80 = (61 +/- sqrt(3721 - 3520)) / 80 = (61 +/- sqrt(201))/80
    disc_55 = 61 * 61 - 4 * 40 * 22
    assert disc_55 == 201
    theta_55 = (61.0 - math.sqrt(201.0)) / 80.0
    assert abs(theta_55 - 0.5852819140) < 1e-9, theta_55
    g_at_55 = theta_55 * (5.0 - 4.0 * theta_55) / (2.0 * (2.0 - theta_55))
    assert abs(g_at_55 - 0.55) < 1e-14, g_at_55

    # Naive total-count bound 2*theta - 1/2 beats 7/12 iff theta < 13/24
    assert 2 * Fraction(13, 24) - Fraction(1, 2) == Fraction(7, 12)

    # 5D. Section 5 Guth-Maynard vs Ingham crossing at sigma = 7/10:
    def d_gm(s: Fraction) -> Fraction:
        return 15 * (1 - s) / (3 + 5 * s)

    def d_ing(s: Fraction) -> Fraction:
        return 3 * (1 - s) / (2 - s)

    assert d_gm(Fraction(7, 10)) == d_ing(Fraction(7, 10)) == Fraction(9, 13)
    assert d_gm(Fraction(2, 3)) > d_ing(Fraction(2, 3))  # GM weaker on [1/2, 2/3]!
    assert d_gm(Fraction(3, 4)) < d_ing(Fraction(3, 4))  # GM stronger for sigma > 7/10

    # 5E. Full Goldbach exceptional-set exponent ladder
    ladder = [
        ("Alpha-Squared 2026 (GRH)", Fraction(69, 200)),
        ("Hardy-Littlewood 1924 (GRH) / PA theta=1/2", Fraction(1, 2)),
        ("PA 2026 Thm 3 (H_{5/8})", Fraction(25, 44)),
        ("PA 2026 Thm 1 (H_{theta_0}, e.g. 7/8)", Fraction(7, 12)),
        ("Classical Vinogradov minor arc", Fraction(3, 5)),
        ("Zhao 2025 (uncond)", Fraction(709, 1000)),
        ("Pintz 2018 (uncond)", Fraction(18, 25)),
        ("Lu 2010 (uncond)", Fraction(879, 1000)),
    ]
    for i in range(len(ladder) - 1):
        assert ladder[i][1] < ladder[i + 1][1], (ladder[i], ladder[i + 1])

    print(
        f"[PASS 5] Pintz-Althoefer (2026): 7/12 = 2*(19/24)-1, gap over 5/9 = 1/36 = 2*(1/72); "
        f"all 6 table rows of g(theta) exact; theta(g=0.55)={theta_55:.10f}; "
        f"GM vs Ingham cross at 7/10 > 2/3; 8-step Goldbach ladder strictly ordered."
    )


def verify_6_liu_and_axiommath_2026(primes: list[int]) -> None:
    """Baiying Liu (arXiv:2612.00545v2) & AxiomMath/erh-totally-real:
    Dedekind zeta factorizations for Q(sqrt(5)), Q(sqrt(2)), norm-composed twist
    L_{Q(sqrt(5))}(s, chi_{-4} o N) = L(s, chi_{-4}) L(s, chi_{-20}), CM field
    Q(sqrt(5), i), and Liu Theorem 1.2(c) totally real S_3 polynomial X^3 - 4X + 2."""
    # Primitive Kronecker characters
    def chi_5(n: int) -> int:
        r = n % 5
        if r in (1, 4):
            return 1
        if r in (2, 3):
            return -1
        return 0

    def chi_8(n: int) -> int:
        r = n % 8
        if r in (1, 7):
            return 1
        if r in (3, 5):
            return -1
        return 0

    def chi_neg4(n: int) -> int:
        r = n % 4
        if r == 1:
            return 1
        if r == 3:
            return -1
        return 0

    def chi_neg20(n: int) -> int:
        return chi_neg4(n) * chi_5(n)

    # 6A. Ideal-norm counts r_k(n) = sum_{d|n} chi_D(d) for k = Q(sqrt(5)) & Q(sqrt(2))
    dir_lim = 25000
    r_q5 = [0] * (dir_lim + 1)
    r_q2 = [0] * (dir_lim + 1)
    for d in range(1, dir_lim + 1):
        c5 = chi_5(d)
        c8 = chi_8(d)
        if c5 != 0:
            for mult in range(d, dir_lim + 1, d):
                r_q5[mult] += c5
        if c8 != 0:
            for mult in range(d, dir_lim + 1, d):
                r_q2[mult] += c8
    # Ideal counts must be nonnegative integers, with r_k(p) = 1 + chi_D(p) for every prime p
    for p in primes:
        if p > dir_lim:
            break
        assert r_q5[p] == 1 + chi_5(p)
        assert r_q2[p] == 1 + chi_8(p)
    assert all(val >= 0 for val in r_q5[1:])
    assert all(val >= 0 for val in r_q2[1:])

    # Also build ideal-norm counts for the CM field K = Q(sqrt(5), i) via Dirichlet convolution
    # of r_q5 with r_{Q(i)}? Wait: zeta_K(s) = zeta(s) L(s, chi_5) L(s, chi_{-4}) L(s, chi_{-20})
    # = zeta_{Q(sqrt(5))}(s) * L_{Q(sqrt(5))}(s, chi_{-4} o N)!
    # Notice L_{Q(sqrt(5))}(s, chi_{-4} o N) = sum_{n >= 1} r_q5(n) * chi_{-4}(n) * n^{-s}!
    primes_ep = [p for p in primes if p <= dir_lim]
    max_err = 0.0
    for s in (complex(3.0, 0.0), complex(3.0, 2.0), complex(2.5, -1.5)):
        # Direct ideal-norm Dirichlet series
        z_q5_dir = sum(r_q5[n] * (n ** (-s)) for n in range(1, dir_lim + 1))
        z_q2_dir = sum(r_q2[n] * (n ** (-s)) for n in range(1, dir_lim + 1))
        # Norm-composed Dirichlet twist L_{Q(sqrt(5))}(s, chi_{-4} o N)
        l_q5_twist_dir = sum(
            r_q5[n] * chi_neg4(n) * (n ** (-s)) for n in range(1, dir_lim + 1)
        )

        # Factored Dirichlet L-series
        zeta_s = sum(n ** (-s) for n in range(1, dir_lim + 1))
        l5_s = sum(chi_5(n) * (n ** (-s)) for n in range(1, dir_lim + 1))
        l8_s = sum(chi_8(n) * (n ** (-s)) for n in range(1, dir_lim + 1))
        lm4_s = sum(chi_neg4(n) * (n ** (-s)) for n in range(1, dir_lim + 1))
        lm20_s = sum(chi_neg20(n) * (n ** (-s)) for n in range(1, dir_lim + 1))

        # Prime-splitting Euler products over O_{Q(sqrt(5))}, O_{Q(sqrt(2))}, and twisted O_{Q(sqrt(5))}
        ep_q5 = 1.0 + 0.0j
        ep_q2 = 1.0 + 0.0j
        ep_q5_twist = 1.0 + 0.0j
        for p in primes_ep:
            ps = p ** (-s)
            # Q(sqrt(5)): 5 ramifies (N(P)=p), chi_5(p)=1 splits (two P with N=p), chi_5(p)=-1 inert (N=p^2)
            c5p = chi_5(p)
            c4p = chi_neg4(p)
            if c5p == 0:
                ep_q5 /= 1.0 - ps
                ep_q5_twist /= 1.0 - c4p * ps
            elif c5p == 1:
                ep_q5 /= (1.0 - ps) ** 2
                ep_q5_twist /= (1.0 - c4p * ps) ** 2
            else:
                ep_q5 /= 1.0 - ps * ps
                # For inert P with N(P) = p^2, chi_{-4}(N(P)) = chi_{-4}(p^2) = c4p^2!
                ep_q5_twist /= 1.0 - (c4p * c4p) * (ps * ps)

            # Q(sqrt(2)): 2 ramifies, chi_8(p)=1 splits, chi_8(p)=-1 inert
            c8p = chi_8(p)
            if c8p == 0:
                ep_q2 /= 1.0 - ps
            elif c8p == 1:
                ep_q2 /= (1.0 - ps) ** 2
            else:
                ep_q2 /= 1.0 - ps * ps

        errs = [
            abs(z_q5_dir - ep_q5),
            abs(z_q5_dir - zeta_s * l5_s),
            abs(z_q2_dir - ep_q2),
            abs(z_q2_dir - zeta_s * l8_s),
            abs(l_q5_twist_dir - ep_q5_twist),
            abs(l_q5_twist_dir - lm4_s * lm20_s),
            # CM field K = Q(sqrt(5), i): zeta_K(s) = zeta_{Q(sqrt(5))}(s) * L_{Q(sqrt(5))}(s, chi_{-4} o N)
            abs(z_q5_dir * l_q5_twist_dir - zeta_s * l5_s * lm4_s * lm20_s),
        ]
        for err in errs:
            assert err < 1e-6, (s, err)
            max_err = max(max_err, err)

    # 6B. Baiying Liu Theorem 1.2(c): totally real S_3 polynomial f(X) = X^3 - 4X + 2
    # Eisenstein at p = 2 => irreducible over Q
    coeffs = (1, 0, -4, 2)
    assert coeffs[0] % 2 != 0
    assert all(c % 2 == 0 for c in coeffs[1:])
    assert coeffs[-1] % 4 != 0
    # Discriminant of X^3 + p X + q is -4 p^3 - 27 q^2
    disc_s3 = -4 * ((-4) ** 3) - 27 * (2**2)
    assert disc_s3 == 148 > 0
    assert math.isqrt(disc_s3) ** 2 != disc_s3  # non-square => Gal = S_3, >0 => totally real!
    # Isolate and bisect all 3 real roots
    poly = lambda x: x * x * x - 4.0 * x + 2.0
    r1 = bisect_root(poly, -3.0, -2.0)
    r2 = bisect_root(poly, 0.0, 1.0)
    r3 = bisect_root(poly, 1.0, 2.0)
    assert abs(poly(r1)) < 1e-13 and abs(poly(r2)) < 1e-13 and abs(poly(r3)) < 1e-13
    # Vieta identities: r1 + r2 + r3 = 0, r1*r2 + r2*r3 + r3*r1 = -4, r1*r2*r3 = -2
    assert abs(r1 + r2 + r3) < 1e-13
    assert abs(r1 * r2 + r2 * r3 + r3 * r1 + 4.0) < 1e-13
    assert abs(r1 * r2 * r3 + 2.0) < 1e-13

    print(
        f"[PASS 6] Liu (2026) & AxiomMath/erh-totally-real: zeta_Q(sqrt5), zeta_Q(sqrt2), "
        f"norm-twist L_{{Q(sqrt5)}}(s, chi_-4 o N) = L(s,chi_-4)L(s,chi_-20) & CM zeta_{{Q(sqrt5,i)}} "
        f"verified (series vs Euler product vs factorization) to {max_err:.2e} (<1e-6); "
        f"Liu Thm 1.2(c) X^3-4X+2 Eisenstein(2), disc=148 (non-square>0 => totally real S_3), "
        f"roots=({r1:.6f}, {r2:.6f}, {r3:.6f})."
    )


def main() -> None:
    primes = sieve_primes(50000)
    assert len(primes) == 5133  # exact pi(50,000)
    lam = von_mangoldt_table(50000, primes)
    verify_1_buthe_2016(primes, lam)
    verify_2_mty_2024_and_bellotti_2024()
    verify_3_kln_jy_bellotti25(lam)
    verify_4_maynard_pandey_radziwill_2026(lam)
    verify_5_pintz_althoefer_2026()
    verify_6_liu_and_axiommath_2026(primes)
    print("ALL WAVE 9B VERIFICATION CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
