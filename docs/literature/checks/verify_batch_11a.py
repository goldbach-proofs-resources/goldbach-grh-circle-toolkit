#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 11A (10 classic pillars).

Pure Python 3.10+ stdlib only (no file I/O, no network, no os/sys/subprocess).
Every numerical or algebraic claim cited in the 10 Wave 11A digests is backed
by a genuine, non-tautological assertion.

Covers:
  1. hadamard-1896-zeros-zeta-pnt
  2. selberg-1943-primes-short-intervals
  3. jutila-1977-zero-density-l-functions
  4. iwaniec-1978-almost-primes-quadratic
  5. bombieri-iwaniec-1986-order-zeta
  6. heath-brown-1992-linnik-constant
  7. perelli-pintz-1993-goldbach-short-intervals
  8. friedlander-iwaniec-1998-x2-plus-y4
  9. baker-harman-pintz-2001-consecutive-primes
 10. bettin-chandee-2018-trilinear-kloosterman
"""
from __future__ import annotations

import cmath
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


def compute_arith_tables(
    limit: int, spf: list[int]
) -> tuple[list[int], list[int], list[float], list[int]]:
    """Compute (omega_big, mobius, von_mangoldt, phi) for 0..limit."""
    omega_big = [0] * (limit + 1)
    mu = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
    phi = [0] * (limit + 1)
    mu[1] = 1
    phi[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        omega_big[n] = omega_big[m] + 1
        if m % p == 0:
            mu[n] = 0
            phi[n] = phi[m] * p
        else:
            mu[n] = -mu[m]
            phi[n] = phi[m] * (p - 1)
        t = n
        while t % p == 0:
            t //= p
        if t == 1:
            lam[n] = math.log(p)
    return omega_big, mu, lam, phi


def simpson_integrate(func, a: float, b: float, n_even: int) -> float:
    """Composite Simpson quadrature on [a, b] with an even number of subintervals."""
    assert n_even > 0 and n_even % 2 == 0
    if a == b:
        return 0.0
    h = (b - a) / n_even
    total = func(a) + func(b)
    for j in range(1, n_even):
        x = a + j * h
        total += (4.0 if j % 2 == 1 else 2.0) * func(x)
    return total * (h / 3.0)


def verify_1_hadamard_1896(primes: list[int], lam: list[float]) -> None:
    """Hadamard (1896): 3-4-1 trigonometric positivity, -zeta'/zeta series, & Euler product."""
    # 1. Exact identity 3 + 4*cos(theta) + cos(2*theta) == 2*(1 + cos(theta))^2 >= 0
    grid_n = 720
    min_val = float("inf")
    zeros_at: list[int] = []
    for k in range(grid_n):
        theta = 2.0 * math.pi * k / grid_n
        lhs = 3.0 + 4.0 * math.cos(theta) + math.cos(2.0 * theta)
        rhs = 2.0 * ((1.0 + math.cos(theta)) ** 2)
        assert abs(lhs - rhs) < 1e-13, f"Trig identity mismatch at k={k}: {lhs} vs {rhs}"
        assert lhs >= -1e-15
        if lhs < min_val:
            min_val = lhs
        if lhs < 1e-12:
            zeros_at.append(k)
    assert abs(min_val) < 1e-14 and zeros_at == [grid_n // 2]

    # 2. Truncated Dirichlet series for -zeta'/zeta(s) = sum_{n <= N} Lambda(n) n^{-s}
    #    Verify Re(-3*z'/z(sigma) - 4*z'/z(sigma+it) - z'/z(sigma+2it)) >= 0
    #    on sigma in {1.1, 1.3, 1.5} and t grid including first two zeta zero heights.
    n_cut = 10000
    nz_terms = [(n, lam[n], math.log(n)) for n in range(2, n_cut + 1) if lam[n] > 0.0]
    sigmas = (1.1, 1.3, 1.5)
    t_grid = (0.5, 5.0, 14.134725142, 21.022039639, 30.0)
    min_comb = float("inf")
    max_ident_err = 0.0
    for sig in sigmas:
        neg_logderiv_sig = sum(lv * (n ** (-sig)) for n, lv, _ in nz_terms)
        for t_val in t_grid:
            z_it = sum(lv * (n ** (-sig)) * cmath.exp(-1j * t_val * lgn) for n, lv, lgn in nz_terms)
            z_2it = sum(lv * (n ** (-sig)) * cmath.exp(-2j * t_val * lgn) for n, lv, lgn in nz_terms)
            comb_dirichlet = 3.0 * neg_logderiv_sig + 4.0 * z_it.real + z_2it.real
            comb_direct = sum(
                lv * (n ** (-sig)) * (3.0 + 4.0 * math.cos(t_val * lgn) + math.cos(2.0 * t_val * lgn))
                for n, lv, lgn in nz_terms
            )
            err = abs(comb_dirichlet - comb_direct)
            if err > max_ident_err:
                max_ident_err = err
            assert err < 1e-10
            assert comb_dirichlet > 0.0
            if comb_dirichlet < min_comb:
                min_comb = comb_dirichlet

    # 3. Multiplicative 3-4-1 Euler product inequality: |zeta_P(sigma)|^3 |zeta_P(sigma+it)|^4 |zeta_P(sigma+2it)| >= 1
    primes_2k = [p for p in primes if p <= 2000]
    min_mult = float("inf")
    for sig in sigmas:
        ep_0 = 1.0
        for p in primes_2k:
            ep_0 /= 1.0 - p ** (-sig)
        for t_val in t_grid:
            ep_1 = 1.0 + 0j
            ep_2 = 1.0 + 0j
            for p in primes_2k:
                p_sig = p ** (-sig)
                lpg = math.log(p)
                ep_1 /= 1.0 - p_sig * cmath.exp(-1j * t_val * lpg)
                ep_2 /= 1.0 - p_sig * cmath.exp(-2j * t_val * lpg)
            prod_val = (ep_0 ** 3) * (abs(ep_1) ** 4) * abs(ep_2)
            assert prod_val >= 1.0 - 1e-12, f"Multiplicative 3-4-1 failed at ({sig},{t_val}): {prod_val}"
            if prod_val < min_mult:
                min_mult = prod_val

    # 4. Euler product convergence vs Dirichlet series at sigma in {1.5, 2.0, 3.0} & exact zeta(2) = pi^2/6
    primes_10k = [p for p in primes if p <= n_cut]
    ep_err_by_sig: dict[float, float] = {}
    for sig in (1.5, 2.0, 3.0):
        ep = 1.0
        for p in primes_10k:
            ep /= 1.0 - p ** (-sig)
        ds = sum(n ** (-sig) for n in range(1, n_cut + 1))
        rel_diff = abs(ep - ds) / ds
        ep_err_by_sig[sig] = rel_diff
        assert ep > 1.0 and ds > 1.0
    assert ep_err_by_sig[1.5] < 1.5e-2
    assert ep_err_by_sig[2.0] < 2.0e-4
    assert ep_err_by_sig[3.0] < 1.0e-8
    zeta2_ep = 1.0
    for p in primes_10k:
        zeta2_ep /= 1.0 - 1.0 / (p * p)
    zeta2_exact = (math.pi ** 2) / 6.0
    assert abs(zeta2_ep - zeta2_exact) < 2.5e-5

    print(
        f"[PASS 1] Hadamard (1896): 3+4cos+cos2 == 2(1+cos)^2 verified on 720 angles (unique zero at pi); "
        f"truncated -zeta'/zeta 3-4-1 sum strictly positive across 15 (sigma,t) pairs (min={min_comb:.4f}, "
        f"identity err={max_ident_err:.1e}); multiplicative Euler product >= 1 (min={min_mult:.4f}); "
        f"zeta(2) Euler product vs pi^2/6 err={abs(zeta2_ep - zeta2_exact):.2e}."
    )


def verify_2_selberg_1943(primes: list[int], pi_pref: list[int]) -> None:
    """Selberg (1943): RH prime-gap second moment sum(p_{n+1}-p_n)^2 << x log^3 x & normal short-interval density."""
    # 1. Exact prime-gap second moment S_2(x) = sum_{p_{n+1} <= x} (p_{n+1} - p_n)^2
    x_lim = 100000
    assert len(primes) == 9592 and primes[-1] == 99991
    checkpoints = (10000, 30000, x_lim)
    s2_vals: dict[int, int] = {}
    ratios_log3: dict[int, float] = {}
    ratios_log1: dict[int, float] = {}
    acc_sq = 0
    cp_idx = 0
    for i in range(len(primes) - 1):
        p_next = primes[i + 1]
        while cp_idx < len(checkpoints) and p_next > checkpoints[cp_idx]:
            xc = checkpoints[cp_idx]
            s2_vals[xc] = acc_sq
            ratios_log3[xc] = acc_sq / (xc * (math.log(xc) ** 3))
            ratios_log1[xc] = acc_sq / (xc * math.log(xc))
            cp_idx += 1
        d = p_next - primes[i]
        acc_sq += d * d
    while cp_idx < len(checkpoints):
        xc = checkpoints[cp_idx]
        s2_vals[xc] = acc_sq
        ratios_log3[xc] = acc_sq / (xc * (math.log(xc) ** 3))
        ratios_log1[xc] = acc_sq / (xc * math.log(xc))
        cp_idx += 1

    # Verify S_2(x) / (x log^3 x) stays tiny (< 0.05) and decreases monotonically as x grows
    assert ratios_log3[10000] > ratios_log3[30000] > ratios_log3[100000]
    assert ratios_log3[100000] < 0.02
    # Also confirm true Cramér-scale growth S_2(x) / (x log x) in (1.2, 2.2)
    assert 1.2 < ratios_log1[100000] < 2.2

    # 2. Normal density of primes in short intervals (n, n + floor(c * log^2 n)] over n in [2000, 99000] (step 5)
    c_grid = (1.0, 2.0, 4.0)
    means: dict[float, float] = {}
    variances: dict[float, float] = {}
    normal_fracs: dict[float, float] = {}
    sample_ns = list(range(2000, 99001, 5))
    n_samples = len(sample_ns)
    assert n_samples == 19401

    for c_val in c_grid:
        ratios_win: list[float] = []
        normal_cnt = 0
        for n in sample_ns:
            lgn = math.log(n)
            h_len = int(c_val * lgn * lgn)
            cnt = pi_pref[n + h_len] - pi_pref[n]
            expected = h_len / lgn
            r = cnt / expected
            ratios_win.append(r)
            if 0.75 <= r <= 1.25:
                normal_cnt += 1
        mean_r = sum(ratios_win) / n_samples
        var_r = sum((r - 1.0) ** 2 for r in ratios_win) / n_samples
        means[c_val] = mean_r
        variances[c_val] = var_r
        normal_fracs[c_val] = normal_cnt / n_samples
        assert 0.96 < mean_r < 1.04, f"Short-interval mean ratio off at c={c_val}: {mean_r}"

    # Verify Selberg's 1/Phi(x) = 1/c variance decay and normal-fraction increase
    assert all(0.96 < m < 1.04 for m in means.values())
    assert variances[4.0] < variances[2.0] < variances[1.0]
    assert normal_fracs[1.0] < normal_fracs[2.0] < normal_fracs[4.0]
    assert normal_fracs[4.0] > 0.85
    # Check rough 1/c scaling: 4*Var(4) / Var(1) should stay bounded near 1 (typically 0.6..1.4)
    var_scale_ratio = (4.0 * variances[4.0]) / variances[1.0]
    assert 0.6 < var_scale_ratio < 1.4

    print(
        f"[PASS 2] Selberg (1943): S_2(1e5)={s2_vals[100000]}, S_2(x)/(x log^3 x) drops "
        f"{ratios_log3[10000]:.4f}->{ratios_log3[30000]:.4f}->{ratios_log3[100000]:.4f} "
        f"(S_2/(x log x)={ratios_log1[100000]:.3f}); short-interval (n, n+c log^2 n] over {n_samples} windows: "
        f"Var(c=1/2/4)=({variances[1.0]:.4f}, {variances[2.0]:.4f}, {variances[4.0]:.4f}), "
        f"normal-within-25% frac=({normal_fracs[1.0]:.3f}, {normal_fracs[2.0]:.3f}, {normal_fracs[4.0]:.3f})."
    )


def verify_3_jutila_1977() -> None:
    """Jutila (1977): exact rational zero-density exponent comparison across [1/2, 1)."""
    def a_ingham(s: Fraction) -> Fraction:
        return Fraction(3, 1) / (2 - s)

    def a_huxley(s: Fraction) -> Fraction:
        return Fraction(3, 1) / (3 * s - 1)

    a_jutila = Fraction(2, 1)
    a_gm = Fraction(30, 13)

    # Exact crossover points
    assert a_ingham(Fraction(3, 4)) == a_huxley(Fraction(3, 4)) == Fraction(12, 5)
    assert a_ingham(Fraction(7, 10)) == a_gm
    assert a_huxley(Fraction(23, 30)) == a_gm
    assert a_huxley(Fraction(5, 6)) == a_jutila

    # Exact ordering of density-hypothesis & transition thresholds
    thresholds = [
        Fraction(1, 2),
        Fraction(7, 10),
        Fraction(3, 4),
        Fraction(23, 30),
        Fraction(25, 32),  # Bourgain (2000)
        Fraction(11, 14),  # Jutila (1977)
        Fraction(4, 5),    # Huxley (1975) / Jutila L-func q-aspect
        Fraction(5, 6),    # Huxley (1972)
        Fraction(9, 10),   # Montgomery (1969/1971)
        Fraction(1, 1),
    ]
    for i in range(len(thresholds) - 1):
        assert thresholds[i] < thresholds[i + 1]

    # Jutila strictly beats Huxley on EVERY rational sample in [11/14, 5/6)
    jutila_samples = [
        Fraction(11, 14),
        Fraction(79, 100),
        Fraction(4, 5),
        Fraction(81, 100),
        Fraction(82, 100),
        Fraction(83, 100),
    ]
    for s in jutila_samples:
        assert Fraction(11, 14) <= s < Fraction(5, 6)
        assert a_jutila < a_huxley(s) < a_gm < Fraction(12, 5)

    # Exact endpoint saving at sigma = 11/14 and exact interval widths
    hux_at_11_14 = a_huxley(Fraction(11, 14))
    assert hux_at_11_14 == Fraction(42, 19)
    saving_at_11_14 = hux_at_11_14 - a_jutila
    assert saving_at_11_14 == Fraction(4, 19)
    assert Fraction(5, 6) - Fraction(11, 14) == Fraction(1, 21)
    assert Fraction(11, 14) - Fraction(25, 32) == Fraction(1, 224)

    # Check global envelope min(Ingham, GM, Huxley, Jutila) monotonicity & exact pieces
    assert a_ingham(Fraction(1, 2)) == Fraction(2, 1)
    assert a_jutila < a_gm < Fraction(12, 5)
    for s in (Fraction(23, 30), Fraction(31, 40), Fraction(11, 14)):
        assert a_huxley(s) <= a_gm

    print(
        f"[PASS 3] Jutila (1977): exact rational density thresholds 1/2 < 7/10 < 3/4 < 23/30 < 25/32 < 11/14 "
        f"< 4/5 < 5/6 < 9/10 verified; Huxley=2 at 5/6, Jutila strictly beats Huxley on [11/14, 5/6) "
        f"(width 1/21, exact saving at 11/14 is 42/19 - 2 = 4/19 = {float(saving_at_11_14):.4f}); "
        f"GM=30/13 beats Ingham/Huxley on (7/10, 23/30) while Jutila gives exact DH=2 on [11/14, 1)."
    )


def verify_4_iwaniec_1978(primes: list[int]) -> None:
    """Iwaniec (1978): exact factorization of n^2 + 1 for 1 <= n <= 5000, P_1/P_2 frequencies & local obstructions."""
    n_max = 5000
    # Primes up to sqrt(5000^2 + 1) = 5000 suffice for 100% exact factorization
    trial_primes = [p for p in primes if p <= n_max]
    p1_cnt = 0
    p2_exact_cnt = 0
    p2_even_n_cnt = 0
    omega_hist: dict[int, int] = {}

    for n in range(1, n_max + 1):
        val = n * n + 1
        assert val % 4 != 0, f"4 divided n^2+1 at n={n}"
        rem = val
        om = 0
        for p in trial_primes:
            if p * p > rem:
                break
            if rem % p == 0:
                assert p == 2 or p % 4 == 1, f"Illegal prime p={p} (3 mod 4) divided {n}^2+1"
                while rem % p == 0:
                    rem //= p
                    om += 1
        if rem > 1:
            assert rem == 2 or rem % 4 == 1, f"Illegal cofactor {rem} (3 mod 4) divided {n}^2+1"
            om += 1
        omega_hist[om] = omega_hist.get(om, 0) + 1
        if om == 1:
            p1_cnt += 1
        elif om == 2:
            p2_exact_cnt += 1
            if n % 2 == 0:
                p2_even_n_cnt += 1

    p2_cnt = p1_cnt + p2_exact_cnt
    scale = n_max / math.log(n_max)
    p1_norm = p1_cnt / scale
    p2_norm = p2_cnt / scale

    # Hardy-Littlewood F constant: C_HL = prod_{p >= 3} (1 - chi_4(p)/(p-1)) ~ 1.3728, prime density ~ (C_HL/2) * x / log x
    c_hl = 1.0
    for p in trial_primes:
        if p == 2:
            continue
        chi4 = 1.0 if p % 4 == 1 else -1.0
        c_hl *= 1.0 - chi4 / (p - 1.0)
    assert 1.35 < c_hl < 1.40
    # Finite-scale prime count around (C_HL/2) * 5000 / log(5000) ~ 403 (actual is ~437 due to li(x) > x/log x)
    assert 0.60 < p1_norm < 0.85
    assert p2_cnt > 2 * p1_cnt
    assert p2_norm > 2.0
    assert p2_even_n_cnt > 350  # even n (odd n^2+1) alone produces abundant odd semiprimes!

    # Compare linear-sieve level-of-distribution threshold: naive theta=1/2 -> Richert 2+log4/log3=3.2619 (P_3 only),
    # whereas Iwaniec's bilinear excess 1/15 gives D = x^{1+1/15} (theta = 8/15 > 1/2 relative to x^2) enabling P_2!
    richert_half = 2.0 + math.log(4.0) / math.log(3.0)
    theta_iwaniec = Fraction(1 + Fraction(1, 15), 2)
    assert theta_iwaniec == Fraction(8, 15) > Fraction(1, 2)
    assert 3.26 < richert_half < 3.27

    print(
        f"[PASS 4] Iwaniec (1978): exact factorization of n^2+1 for 1<=n<=5000: 0 divisors p==3(mod 4), "
        f"0 multiples of 4; #P_1={p1_cnt} ({p1_norm:.3f}*x/log x vs HL C/2={c_hl/2:.3f}), "
        f"#(Omega=2)={p2_exact_cnt} (even-n odd semiprimes={p2_even_n_cnt}), "
        f"#P_2={p2_cnt} ({p2_norm:.3f}*x/log x); bilinear level theta=8/15 > 1/2 breaks Richert P_3 wall."
    )


def verify_5_bombieri_iwaniec_1986() -> None:
    """Bombieri-Iwaniec (1986): exact mu(1/2) exponent ladder, Double Large Sieve, & dyadic zeta benchmark."""
    # 1. Exact rational subconvexity exponent ladder for mu(1/2)
    e_conv = Fraction(1, 4)        # Convexity (Phragmen-Lindelof)
    e_weyl = Fraction(1, 6)        # Hardy-Littlewood / Weyl (1921)
    e_kol82 = Fraction(35, 216)    # Kolesnik (1982)
    e_kol85 = Fraction(139, 858)   # Kolesnik (1985)
    e_bi86 = Fraction(9, 56)       # Bombieri-Iwaniec (1986) <-- THIS PAPER
    e_watt89 = Fraction(89, 560)   # Watt (1989)
    e_hux93 = Fraction(89, 570)    # Huxley (1993)
    e_hux05 = Fraction(32, 205)    # Huxley (2005)
    e_bou17 = Fraction(13, 84)     # Bourgain (2017)

    ladder = [e_conv, e_weyl, e_kol82, e_kol85, e_bi86, e_watt89, e_hux93, e_hux05, e_bou17, Fraction(0, 1)]
    for i in range(len(ladder) - 1):
        assert ladder[i] > ladder[i + 1], f"Ladder order broken at index {i}: {ladder[i]} <= {ladder[i+1]}"

    # Exact historical margins
    assert e_weyl - e_bi86 == Fraction(1, 168)
    assert e_kol82 - e_bi86 == Fraction(1, 756)
    assert e_kol85 - e_bi86 == Fraction(31, 24024)
    assert e_bi86 - e_bou17 == Fraction(1, 168)

    # 2. Exact 1D Bombieri-Iwaniec Double Large Sieve (with proved Fejer-sinc constant pi^4 / 4):
    #    |sum_{m,n} a_m b_n e(x_m y_n)|^2 <= (pi^4 / 4) * (X*Y + 1/4) * C_X(a) * C_Y(b)
    #    where C_X(a) = sum_{|x_m - x_{m'}| <= 1/(2Y)} |a_m a_{m'}|, C_Y(b) = sum_{|y_n - y_{n'}| <= 1/(2X)} |b_n b_{n'}|.
    const_dls = (math.pi ** 4) / 4.0
    dls_cases = [
        # (label, x_pts, y_pts, a_coef, b_coef)
        # Choose M=N=61 with X=6, Y=6 (spacing 0.2 > 1/(2*6)=1/12) so (pi^4/4)*(XY+1/4) ~ 883 << MN = 3721.
        (
            "well-spaced-rational",
            [-6.0 + 0.2 * m for m in range(61)],
            [-6.0 + 0.2 * n for n in range(61)],
            [cmath.exp(2j * math.pi * (m * m) / 61.0) for m in range(61)],
            [complex(1.0 if n % 2 == 0 else -1.0, 0.5) for n in range(61)],
        ),
        (
            "curved-bi-phase",
            [6.0 * (2.0 * ((m / 60.0) ** 1.35) - 1.0) for m in range(1, 61)],
            [6.0 * (2.0 * ((n / 60.0) ** 1.25) - 1.0) for n in range(1, 61)],
            [complex(1.0, 0.0) for _ in range(60)],
            [complex(1.0, 0.0) for _ in range(60)],
        ),
    ]
    dls_summary: list[tuple[str, float, float]] = []
    for label, xs, ys, a_c, b_c in dls_cases:
        x_rad = max(abs(x) for x in xs)
        y_rad = max(abs(y) for y in ys)
        bilin = 0j
        for x, av in zip(xs, a_c):
            inner = 0j
            for y, bv in zip(ys, b_c):
                inner += bv * cmath.exp(2j * math.pi * x * y)
            bilin += av * inner
        lhs_sq = abs(bilin) ** 2
        c_x = sum(
            abs(a_c[i]) * abs(a_c[j])
            for i in range(len(xs))
            for j in range(len(xs))
            if abs(xs[i] - xs[j]) <= 0.5 / y_rad + 1e-12
        )
        c_y = sum(
            abs(b_c[i]) * abs(b_c[j])
            for i in range(len(ys))
            for j in range(len(ys))
            if abs(ys[i] - ys[j]) <= 0.5 / x_rad + 1e-12
        )
        rhs_dls = const_dls * (x_rad * y_rad + 0.25) * c_x * c_y
        triv_sq = (sum(abs(v) for v in a_c) * sum(abs(v) for v in b_c)) ** 2
        assert lhs_sq <= rhs_dls + 1e-9, f"Double large sieve violated on {label}: {lhs_sq} > {rhs_dls}"
        assert rhs_dls < 0.5 * triv_sq, f"DLS not beating trivial bound on {label}: {rhs_dls} vs {triv_sq}"
        dls_summary.append((label, math.sqrt(lhs_sq / triv_sq), math.sqrt(lhs_sq / rhs_dls)))

    # 3. Dyadic Riemann-Siegel zeta polynomial benchmark S(N, t) = sum_{N < n <= 2N} n^{-1/2 - it}
    #    at N = floor(sqrt(t / (2*pi))) for t in {1000, 5000, 20000}
    rs_ratios_bi: list[float] = []
    for t_val in (1000.0, 5000.0, 20000.0):
        n_dy = int(math.sqrt(t_val / (2.0 * math.pi)))
        s_val = sum((n ** -0.5) * cmath.exp(-1j * t_val * math.log(n)) for n in range(n_dy + 1, 2 * n_dy + 1))
        ratio_bi = abs(s_val) / (t_val ** float(e_bi86))
        ratio_conv = abs(s_val) / (t_val ** 0.25)
        assert ratio_bi < 1.5 and ratio_conv < 0.7
        rs_ratios_bi.append(ratio_bi)

    print(
        f"[PASS 5] Bombieri-Iwaniec (1986): exact mu(1/2) ladder 1/4 > 1/6 > 35/216 > 139/858 > 9/56 "
        f"(={float(e_bi86):.6f}) > 89/560 > 89/570 > 32/205 > 13/84 > 0 verified (margins 1/168 over Weyl, "
        f"1/756 over Kolesnik 1982); 1D Double Large Sieve verified on 2 boxes "
        f"(|S|/triv={[round(r[1], 4) for r in dls_summary]}, |S|/DLS={[round(r[2], 4) for r in dls_summary]}); "
        f"dyadic zeta |S|/t^(9/56)={[round(r, 3) for r in rs_ratios_bi]}."
    )


def verify_6_heath_brown_1992(primes: list[int], phi: list[int]) -> None:
    """Heath-Brown (1992): exact Linnik exponent ladder & exhaustive least-prime p(a,q) scan for q <= 100."""
    # 1. Exact rational Linnik constant compression ladder
    linnik_ladder = [
        Fraction(5448, 1),    # Pan (1957/1958)
        Fraction(777, 1),     # Chen (1965)
        Fraction(80, 1),      # Jutila (1977)
        Fraction(17, 1),      # Chen (1979)
        Fraction(27, 2),      # Chen-Liu (1989): 13.5
        Fraction(11, 2),      # Heath-Brown (1992): 5.5 <-- THIS PAPER
        Fraction(518, 100),   # Xylouris (2009/2011 Acta Arith.): 5.18
        Fraction(5, 1),       # Xylouris (2011 PhD thesis): 5
        Fraction(2, 1),       # GRH exponent benchmark
    ]
    for i in range(len(linnik_ladder) - 1):
        assert linnik_ladder[i] > linnik_ladder[i + 1]
    assert linnik_ladder[4] / linnik_ladder[5] == Fraction(27, 11)  # > 2.45x drop from 13.5 to 5.5!

    # 2. Exhaustive least prime p(a, q) == a (mod q) for ALL 2 <= q <= 100 and ALL gcd(a, q) == 1
    q_max = 100
    expected_classes = sum(phi[q] for q in range(2, q_max + 1))
    assert expected_classes == 3043

    tested = 0
    max_p = 0
    max_p_witness = (0, 0)
    max_exp_all = 0.0
    max_exp_all_w = (0, 0, 0)
    max_exp_q10 = 0.0
    max_exp_q10_w = (0, 0, 0)
    max_ratio_55 = 0.0
    max_ratio_q2 = 0.0

    for q in range(2, q_max + 1):
        found: dict[int, int] = {}
        target_cnt = phi[q]
        for p in primes:
            r = p % q
            if r not in found and math.gcd(r, q) == 1:
                found[r] = p
                if len(found) == target_cnt:
                    break
        assert len(found) == target_cnt, f"Did not find all primitive least primes for q={q}"
        q_55 = q ** 5.5
        q_2 = float(q * q)
        log_q = math.log(q)
        for a, p_min in found.items():
            tested += 1
            assert p_min < q_55, f"p({a},{q})={p_min} >= q^5.5={q_55}"
            if p_min > max_p:
                max_p = p_min
                max_p_witness = (a, q)
            emp_exp = math.log(p_min) / log_q
            if emp_exp > max_exp_all:
                max_exp_all = emp_exp
                max_exp_all_w = (a, q, p_min)
            if q >= 10 and emp_exp > max_exp_q10:
                max_exp_q10 = emp_exp
                max_exp_q10_w = (a, q, p_min)
            r55 = p_min / q_55
            if r55 > max_ratio_55:
                max_ratio_55 = r55
            rq2 = p_min / q_2
            if rq2 > max_ratio_q2:
                max_ratio_q2 = rq2

    assert tested == expected_classes == 3043
    assert max_ratio_55 < 0.07  # p(a,q) <= 0.07 * q^5.5 across all 3043 classes!
    assert max_exp_all < 2.25   # even at tiny q, log(p)/log(q) stays below 2.25
    assert max_exp_q10 < 1.85   # for q >= 10, empirical exponent stays well below GRH 2!

    print(
        f"[PASS 6] Heath-Brown (1992): Linnik ladder 5448>777>80>17>13.5>5.5>5.18>5>2 verified; "
        f"exhaustive least-prime scan over all {tested} primitive classes (2<=q<=100): "
        f"0 violations of p(a,q)<q^5.5 (max p/q^5.5={max_ratio_55:.4f}, max p/q^2={max_ratio_q2:.4f}); "
        f"max p(a,q)={max_p} at ({max_p_witness[0]} mod {max_p_witness[1]}), "
        f"max log(p)/log(q)={max_exp_all:.3f} at p({max_exp_all_w[0]},{max_exp_all_w[1]})={max_exp_all_w[2]} "
        f"(q>=10 max={max_exp_q10:.3f} at p({max_exp_q10_w[0]},{max_exp_q10_w[1]})={max_exp_q10_w[2]})."
    )


def verify_7_perelli_pintz_1993(primes: list[int], prime_set: set[int]) -> None:
    """Perelli-Pintz (1993): unconditional short-interval Goldbach exponent ladder & empirical coverage <= 20,000."""
    # 1. Exact rational unconditional short-interval Goldbach exceptional-set exponent ladder (H = N^{theta+eps})
    gb_ladder = [
        Fraction(3, 5),     # Ramachandra (1973)
        Fraction(7, 12),    # Montgomery-Vaughan / Huxley benchmark
        Fraction(1, 2),     # Square-root barrier (still open for single-prime intervals!)
        Fraction(1, 3),     # Perelli-Pintz (1993, JLMS 47, 41-49) <-- THIS PAPER
        Fraction(7, 36),    # Subsequent refinement (Perelli-Pintz / Jia / Li era)
        Fraction(7, 48),    # Mikawa (1992/1993)
        Fraction(7, 108),   # Jia (1996)
        Fraction(0, 1),
    ]
    for i in range(len(gb_ladder) - 1):
        assert gb_ladder[i] > gb_ladder[i + 1]
    assert Fraction(7, 12) - Fraction(1, 3) == Fraction(1, 4)
    assert Fraction(1, 2) - Fraction(1, 3) == Fraction(1, 6)

    # 2. Exact binary Goldbach representation counts R(2n) for ALL 4 <= 2n <= 20,000
    n_lim = 20000
    odd_primes = [p for p in primes if 3 <= p <= n_lim]
    # Compute full Goldbach count r(2n) = #{(p1, p2) : p1 + p2 = 2n} for 4 <= 2n <= 20,000
    r_cnt = [0] * (n_lim + 1)
    r_cnt[4] = 1
    for i, p1 in enumerate(odd_primes):
        if 2 * p1 > n_lim:
            break
        r_cnt[2 * p1] += 1
        for p2 in odd_primes[i + 1 :]:
            s = p1 + p2
            if s > n_lim:
                break
            r_cnt[s] += 2

    # Assert 0 exceptions on ALL 9,999 even integers in [4, 20000]
    evens_checked = 0
    for m in range(4, n_lim + 1, 2):
        evens_checked += 1
        assert r_cnt[m] >= 1, f"Goldbach exception at {m}"
    assert evens_checked == 9999

    # 3. Short-interval Hardy-Littlewood average over [N, N + floor(N^{1/3})] for N in {2000, 5000, 10000, 18000}
    #    Twin-prime constant C_2 = prod_{p >= 3} (1 - 1/(p-1)^2) ~ 0.6601618158...
    c2 = 1.0
    for p in primes:
        if p >= 3:
            c2 *= 1.0 - 1.0 / ((p - 1.0) ** 2)
    assert abs(c2 - 0.6601618158) < 2e-5

    hl_window_ratios: dict[int, float] = {}
    for n0 in (2000, 5000, 10000, 18000):
        h_len = int(round(n0 ** (1.0 / 3.0)))
        emp_sum = 0.0
        hl_sum = 0.0
        ev_in_win = 0
        for m in range(n0 + (n0 % 2), n0 + h_len + 1, 2):
            ev_in_win += 1
            emp_sum += r_cnt[m]
            # Singular series S_2(m) = 2 * C_2 * prod_{p | m, p >= 3} (p-1)/(p-2)
            sing = 2.0 * c2
            t = m
            while t % 2 == 0:
                t //= 2
            d = 3
            while d * d <= t:
                if t % d == 0:
                    sing *= (d - 1.0) / (d - 2.0)
                    while t % d == 0:
                        t //= d
                d += 2
            if t > 1:
                sing *= (t - 1.0) / (t - 2.0)
            hl_sum += sing * m / (math.log(m) ** 2)
        assert ev_in_win >= 6
        ratio = emp_sum / hl_sum
        hl_window_ratios[n0] = ratio
        # Finite-scale R(2n) / (S_2(2n) * 2n / log^2(2n)) is slightly > 1 (since li_2(x) > x/log^2 x)
        assert 1.05 < ratio < 1.40, f"Unexpected short-interval HL ratio at N={n0}: {ratio}"

    # Verify every prime_set lookup sanity for large endpoint 20,000
    assert any((20000 - p) in prime_set for p in odd_primes if p <= 10000)

    print(
        f"[PASS 7] Perelli-Pintz (1993): exact short-interval Goldbach ladder 3/5 > 7/12 > 1/2 > 1/3 "
        f"> 7/36 > 7/48 > 7/108 > 0 verified (1/3 saves 1/4 over 7/12 and 1/6 past 1/2); "
        f"0/{evens_checked} Goldbach exceptions on [4, 20000]; short-interval [N, N+N^(1/3)] "
        f"empirical/HL ratios={ {k: round(v, 3) for k, v in hl_window_ratios.items()} }."
    )


def verify_8_friedlander_iwaniec_1998(
    primes: list[int], prime_set: set[int], omega_big: list[int], lam: list[float]
) -> None:
    """Friedlander-Iwaniec (1998): X^2 + Y^4 prime count, exact constant (4/pi)*kappa, & parity balance."""
    # 1. High-precision computation of kappa = int_0^1 (1 - t^4)^{1/2} dt via smooth substitution t = 1 - u^2
    #    kappa = int_0^1 2 * u^2 * sqrt((2 - u^2) * (1 + (1 - u^2)^2)) du
    def smooth_integrand(u: float) -> float:
        t = 1.0 - u * u
        return 2.0 * u * u * math.sqrt((2.0 - u * u) * (1.0 + t * t))

    kappa_num = simpson_integrate(smooth_integrand, 0.0, 1.0, 1000)
    kappa_gamma = (math.gamma(0.25) ** 2) / (6.0 * math.sqrt(2.0 * math.pi))
    assert abs(kappa_num - kappa_gamma) < 1e-13, f"kappa mismatch: {kappa_num} vs {kappa_gamma}"
    assert 0.874019 < kappa_num < 0.874020

    # Local Euler product prod_{p >= 3} (1 - chi_4(p)/p) == 1 / L(1, chi_4) == 4 / pi
    local_prod = 1.0
    for p in primes:
        if p == 2:
            continue
        chi4 = 1.0 if p % 4 == 1 else -1.0
        local_prod *= 1.0 - chi4 / p
    four_over_pi = 4.0 / math.pi
    assert abs(local_prod - four_over_pi) < 5e-3
    fi_const = four_over_pi * kappa_num
    assert 1.112835 < fi_const < 1.112836

    # 2. Enumerate ALL (a, b) with a >= 1, b >= 1 and a^2 + b^4 <= X = 100,000
    x_lim = 100000
    total_pairs = 0
    prime_pairs = 0
    lam_sum = 0.0
    odd_omega_cnt = 0
    even_omega_cnt = 0

    b = 1
    while b ** 4 < x_lim:
        b4 = b ** 4
        a_max = math.isqrt(x_lim - b4)
        for a in range(1, a_max + 1):
            val = a * a + b4
            total_pairs += 1
            lam_sum += lam[val]
            if val in prime_set:
                prime_pairs += 1
            if omega_big[val] % 2 == 1:
                odd_omega_cnt += 1
            else:
                even_omega_cnt += 1
        b += 1

    x_34 = x_lim ** 0.75
    pair_ratio = total_pairs / (kappa_num * x_34)
    lam_main = fi_const * x_34
    lam_ratio = lam_sum / lam_main
    prime_main = lam_main / math.log(x_lim)
    prime_ratio = prime_pairs / prime_main
    odd_frac = odd_omega_cnt / total_pairs

    # Verify asymptotic match at X = 100,000 and ~50/50 Omega-parity balance
    assert 0.94 < pair_ratio < 1.02, f"Lattice count ratio unexpected: {pair_ratio}"
    assert 0.90 < lam_ratio < 1.06, f"FI Lambda sum ratio unexpected: {lam_ratio}"
    assert 0.98 < prime_ratio < 1.18, f"FI prime count ratio unexpected: {prime_ratio}"
    assert 0.45 < odd_frac < 0.55, f"Parity balance unexpected: {odd_frac}"
    assert odd_omega_cnt + even_omega_cnt == total_pairs

    print(
        f"[PASS 8] Friedlander-Iwaniec (1998): kappa={kappa_num:.12f} matches Gamma(1/4)^2/(6*sqrt(2*pi)) "
        f"to {abs(kappa_num - kappa_gamma):.1e}; (4/pi)*kappa={fi_const:.6f}; on a^2+b^4<=1e5: "
        f"{total_pairs} pairs ({pair_ratio:.4f}*kappa*X^(3/4)), sum Lambda={lam_sum:.1f} vs main {lam_main:.1f} "
        f"(ratio={lam_ratio:.4f}), #primes={prime_pairs} vs (4/pi)*kappa*X^(3/4)/log X={prime_main:.1f} "
        f"(ratio={prime_ratio:.4f}); Omega-odd frac={odd_frac:.4f} (parity balance)."
    )


def verify_9_baker_harman_pintz_2001(pi_pref: list[int]) -> None:
    """Baker-Harman-Pintz (2001): exact short-interval exponent ladder & exhaustive check on [100, 100,000]."""
    # 1. Exact rational prime-gap / short-interval exponent ladder
    bhp_ladder = [
        Fraction(5, 8),      # Ingham (1937)
        Fraction(3, 5),      # Montgomery (1969)
        Fraction(7, 12),     # Huxley (1972, asymptotic PNT)
        Fraction(17, 30),    # Guth-Maynard (2024, asymptotic PNT)
        Fraction(11, 20),    # Heath-Brown-Iwaniec (1979)
        Fraction(17, 31),    # Pintz (1984)
        Fraction(23, 42),    # Iwaniec-Pintz (1984)
        Fraction(6, 11),     # Lou-Yao (1992)
        Fraction(107, 200),  # Baker-Harman (1996, Part I): 0.535
        Fraction(21, 40),    # Baker-Harman-Pintz (2001, Part II): 0.525 <-- THIS PAPER
        Fraction(1, 2),      # RH / Legendre benchmark
    ]
    for i in range(len(bhp_ladder) - 1):
        assert bhp_ladder[i] > bhp_ladder[i + 1]

    e_bhp = Fraction(21, 40)
    assert e_bhp - Fraction(1, 2) == Fraction(1, 40)
    assert Fraction(7, 12) - e_bhp == Fraction(7, 120)
    assert Fraction(17, 30) - e_bhp == Fraction(1, 24)

    # 2. Exhaustive verification on [2, 100,000]:
    #    Remarkable small-x boundary witness: x = 126 (inside the prime gap 113..127 of length 14 > 126^0.525 ~ 12.66)
    #    is the UNIQUE integer in [2, 100,000] where (x - x^{0.525}, x] is empty!
    #    For EVERY x in [127, 100,000] (99,874 integers), (x - x^{0.525}, x] contains at least one prime.
    empty_xs: list[int] = []
    for x in range(2, 127):
        lo = int(math.floor(x - (x ** 0.525)))
        if pi_pref[x] - pi_pref[lo] == 0:
            empty_xs.append(x)
    assert empty_xs == [126], f"Unexpected small-x empty intervals in [2,126]: {empty_xs}"
    assert 113 < 126.0 - (126.0 ** 0.525) < 114.0

    x_start, x_end = 127, 100000
    min_cnt_all = 10 ** 9
    min_cnt_x = 0
    min_density_1k = float("inf")
    min_density_x = 0

    for x in range(x_start, x_end + 1):
        h_val = x ** 0.525
        lo = int(math.floor(x - h_val))
        cnt = pi_pref[x] - pi_pref[lo]
        assert cnt >= 1, f"Empty BHP interval at x={x} (lo={lo})"
        if cnt < min_cnt_all:
            min_cnt_all = cnt
            min_cnt_x = x
        if x >= 1000:
            dens = cnt / (h_val / math.log(x))
            if dens < min_density_1k:
                min_density_1k = dens
                min_density_x = x

    # Verify empirical minimum normalized density comfortably clears BHP's 9/100 = 0.09 asymptotic lower bound
    assert min_cnt_all >= 1
    assert min_density_1k > 0.09, f"Density dipped below BHP 9/100 at x={min_density_x}: {min_density_1k}"

    print(
        f"[PASS 9] Baker-Harman-Pintz (2001): exact exponent ladder 5/8 > 3/5 > 7/12 > 17/30 > 11/20 "
        f"> 17/31 > 23/42 > 6/11 > 0.535 > 21/40 (=0.525) > 1/2 verified (excess 1/40 past RH 1/2); "
        f"unique empty interval in [2,1e5] is x=126 (gap 127-113=14 > 126^0.525=12.66); "
        f"0/{x_end - x_start + 1} empty intervals (x-x^0.525, x] on [127, 100000] "
        f"(min prime count={min_cnt_all} at x={min_cnt_x}, min norm density on [1000,1e5]={min_density_1k:.3f} > 9/100)."
    )


def verify_10_bettin_chandee_2018(mu: list[int]) -> None:
    """Bettin-Chandee (2018): exact trilinear Kloosterman-fraction exponent comparison & direct box cancellation."""
    # 1. Exact rational exponent comparison for M = N = X, A = X^alpha (0 <= alpha <= 2),
    #    comparing effective factors multiplying ||alpha||_2 * ||beta||_2 * ||nu||_2:
    #      Trivial:  (AMN)^{1/2}                      -> 1 + alpha/2
    #      DFI 1997: (AMN)^{1/2} * (MN)^{-1/48}       -> 23/24 + alpha/2
    #      CS+Weil:  (MN)^{1/2} + A^{1/2} N^{3/4}     -> max(1, 3/4 + alpha/2)
    #      BC 2018:  (AMN)^{7/20} M^{1/4} + (AMN)^{3/8} (AM)^{1/8}
    #                                                 -> max(19/20 + 7*alpha/20, 7/8 + alpha/2)
    def exp_triv(a: Fraction) -> Fraction:
        return Fraction(1, 1) + a / 2

    def exp_dfi(a: Fraction) -> Fraction:
        return Fraction(23, 24) + a / 2

    def exp_cs_weil(a: Fraction) -> Fraction:
        return max(Fraction(1, 1), Fraction(3, 4) + a / 2)

    def exp_bc(a: Fraction) -> Fraction:
        t1 = Fraction(19, 20) + Fraction(7, 20) * a
        t2 = Fraction(7, 8) + a / 2
        return max(t1, t2)

    # At bilinear endpoint alpha = 0 (A = 1): BC strictly beats DFI (19/20 < 23/24, margin 1/120) and CS+Weil (1)
    assert exp_bc(Fraction(0, 1)) == Fraction(19, 20)
    assert exp_dfi(Fraction(0, 1)) == Fraction(23, 24)
    assert exp_dfi(Fraction(0, 1)) - exp_bc(Fraction(0, 1)) == Fraction(1, 120)
    assert exp_bc(Fraction(0, 1)) < exp_dfi(Fraction(0, 1)) < exp_cs_weil(Fraction(0, 1)) == exp_triv(Fraction(0, 1))

    # For ALL alpha in [0, 1], BC strictly beats DFI and trivial
    for a in (Fraction(0, 1), Fraction(1, 20), Fraction(1, 14), Fraction(1, 10), Fraction(1, 8),
              Fraction(1, 7), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1)):
        assert exp_bc(a) < exp_dfi(a) < exp_triv(a)

    # Exact crossover with CS+Weil on small-to-moderate A: BC strictly beats CS+Weil for all 0 <= alpha < 1/7
    for a in (Fraction(0, 1), Fraction(1, 20), Fraction(1, 14), Fraction(1, 10), Fraction(1, 8)):
        assert exp_bc(a) < exp_cs_weil(a)
    assert exp_bc(Fraction(1, 7)) == exp_cs_weil(Fraction(1, 7)) == Fraction(1, 1)
    # Term 1 vs Term 2 crossover: 19/20 + 7a/20 == 7/8 + a/2 <=> 3/40 == 3a/20 <=> a == 1/2
    assert Fraction(19, 20) + Fraction(7, 20) * Fraction(1, 2) == Fraction(7, 8) + Fraction(1, 4) == Fraction(9, 8)

    # 2. Exact Kloosterman reciprocity identity: inv(m, n)/n + inv(n, m)/m == 1/(m*n) (mod 1) for all coprime (m, n) <= 30
    recip_checked = 0
    for m in range(1, 31):
        for n in range(1, 31):
            if math.gcd(m, n) == 1:
                inv_m = pow(m, -1, n)
                inv_n = pow(n, -1, m)
                diff = (inv_m / n + inv_n / m - 1.0 / (m * n))
                assert abs(diff - round(diff)) < 1e-12, f"Reciprocity failed at ({m},{n}): {diff}"
                recip_checked += 1
    assert recip_checked > 500

    # 3. Direct numerical evaluation of B(M, N, A) = sum_{a, m, n: (m,n)=1} alpha_m beta_n nu_a e(a * inv(m,n) / n)
    #    on box (A=10, M=25, N=25) with 3 distinct weight profiles (unit, Mobius, oscillatory)
    a_len, m_len, n_len = 10, 25, 25
    coprime_pairs = [
        (m, n, pow(m, -1, n) / n)
        for m in range(1, m_len + 1)
        for n in range(1, n_len + 1)
        if math.gcd(m, n) == 1
    ]
    profiles = [
        ("unit", [1.0 + 0j] * m_len, [1.0 + 0j] * n_len, [1.0 + 0j] * a_len),
        (
            "mobius",
            [complex(mu[m], 0.0) for m in range(1, m_len + 1)],
            [complex(mu[n], 0.0) for n in range(1, n_len + 1)],
            [complex(mu[a], 0.0) for a in range(1, a_len + 1)],
        ),
        (
            "oscillatory",
            [complex((-1) ** m, 0.0) for m in range(1, m_len + 1)],
            [cmath.exp(2j * math.pi * n / 7.0) for n in range(1, n_len + 1)],
            [complex((-1) ** a, 0.0) for a in range(1, a_len + 1)],
        ),
    ]
    cancel_ratios: dict[str, float] = {}
    for label, al, be, nu in profiles:
        b_sum = 0j
        triv_mass = 0.0
        for m, n, frac_mn in coprime_pairs:
            am_bn = al[m - 1] * be[n - 1]
            if am_bn == 0j:
                continue
            inner_a = 0j
            for a in range(1, a_len + 1):
                nv = nu[a - 1]
                if nv != 0j:
                    inner_a += nv * cmath.exp(2j * math.pi * a * frac_mn)
                    triv_mass += abs(am_bn) * abs(nv)
            b_sum += am_bn * inner_a
        ratio = abs(b_sum) / triv_mass
        cancel_ratios[label] = ratio
        # Genuine strong cancellation relative to trivial coprime sum (all well below 0.15)
        assert ratio < 0.15, f"Insufficient cancellation on {label}: {ratio}"

    print(
        f"[PASS 10] Bettin-Chandee (2018): exact Theorem 1 exponents verified (at A=1: 19/20 < DFI 23/24 "
        f"by 1/120; beats DFI for all alpha>=0 and beats CS+Weil on [0, 1/7)); Kloosterman reciprocity "
        f"verified on {recip_checked} coprime pairs <=30; direct trilinear B(25,25,10) |B|/triv="
        f"{ {k: round(v, 4) for k, v in cancel_ratios.items()} }."
    )


def main() -> None:
    """Run all Wave 11A independent mathematical and numerical verifications."""
    primes, spf = sieve_primes_and_spf(100000)
    prime_set = set(primes)
    omega_big, mu, lam, phi = compute_arith_tables(100000, spf)

    # Precompute prefix prime-counting table pi_pref[0..100000]
    pi_pref = [0] * 100001
    cnt = 0
    for n in range(1, 100001):
        if spf[n] == n and n >= 2:
            cnt += 1
        pi_pref[n] = cnt
    assert pi_pref[100000] == len(primes) == 9592

    verify_1_hadamard_1896(primes, lam)
    verify_2_selberg_1943(primes, pi_pref)
    verify_3_jutila_1977()
    verify_4_iwaniec_1978(primes)
    verify_5_bombieri_iwaniec_1986()
    verify_6_heath_brown_1992(primes, phi)
    verify_7_perelli_pintz_1993(primes, prime_set)
    verify_8_friedlander_iwaniec_1998(primes, prime_set, omega_big, lam)
    verify_9_baker_harman_pintz_2001(pi_pref)
    verify_10_bettin_chandee_2018(mu)
    print("ALL WAVE 11A CHECKS PASSED (10 classic pillars, pure stdlib).")


if __name__ == "__main__":
    main()
