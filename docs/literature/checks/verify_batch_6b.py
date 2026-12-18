#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 6B Literature Audit.

Pure Python 3.10+ standard library only (no file I/O, no network, no subprocess).

Covers all 11 Wave 6B entries (10 accepted + 1 quarantined):
1. Salmensuu (2022, Q. J. Math. 73): AP Goldbach modulus exponent ladder (1/3 -> 1/2,
   5/48 -> 5/24 -> 1/4, 5/24 -> 5/12) + empirical AP Goldbach check on r in {3,4,5,8}, N <= 10,000.
2. Lichtman (2023, arXiv:2309.08522) & Maynard III (2025, Mem. AMS 306): exact rational
   level-of-distribution ladder (1/2 < 4/7 < 153/256 < 3/5 < 66/107 < 5/8), Kim-Sarnak
   theta = 7/32 substitution, Goldbach upper-bound gain over Wu (2004), and Maynard III
   factor-range exponent algebra.
3. Lee & Nosal (2026, JNT 283, arXiv:2312.05628v4): full continuum-rigorous jump-point scan
   of |psi(x) - x| (101 <= x <= 200,000) and |theta(x) - x| (2657 <= x <= 200,000),
   sharpness below threshold, strict improvement over Schoenfeld (1976), and Thm 1.1/1.2 crossover.
4. Perelli-Pintz (2026, arXiv:2610.29470v1) & Althoefer-Chen-Perelli-Pintz (2026, arXiv:2611.09386v1):
   dimensional check exposing abstract X^(19/24) vs Theorem 1 N^(19/24) = X^(19/48), exact ACPP
   Holder optimization alpha_2=1/2 < alpha_3=5/8 < alpha_4=3/4 < alpha_5=5/6 < alpha_6=6/7,
   Borel-Cantelli exponents, and empirical zero-exception check on 2m^2 (2<=m<=200) & 2m^3 (2<=m<=35).
5. Luo-Song (2026, arXiv:2611.38910v1): exact integer parameterized binary bridge to H_18,
   L_N >= 76 and first-moment error eps_N at H_18 + 2, and sin^2(pi*x/N) moment integrals.
6. Li-Shen (2026, arXiv:2612.02559v1): log(4*10^18) > 42.83 overlap, e^4600 scale, exact
   Lemma 2.1 triple-factor sieve identity, 3c + a > 1 four-factor elimination, and subrange union.
7. Qazaqzeh-Rawashdeh (2026, arXiv:2611.09007v2, QUARANTINED): explicit counterexample
   demonstrating that r_2(2n) = O(n / log^2 n) is satisfied by the zero function and never implies r_2 >= 1.
8. smmercuri/zeta & TauCeti (2026): Riemann-von Mangoldt zero-count consistency at all 5 certified
   heights up to T = 100,000,300, batch-size scaling, and CPU-ms/zero table audit.
"""
from __future__ import annotations

from fractions import Fraction
import math


def sieve_primes(limit: int) -> tuple[bytearray, list[int]]:
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    if limit >= 1:
        is_prime[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_prime[i]:
            start = i * i
            is_prime[start : limit + 1 : i] = bytearray((limit - start) // i + 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    return is_prime, primes


def check_salmensuu_2022() -> None:
    print("=== 1. Salmensuu (2022): AP Goldbach Exponent Ladder & Empirical Check ===")
    # Theorem 1.1: almost all moduli r <= N^(1/2) / log^A N vs Bauer (2017) 1/3
    old_main = Fraction(1, 3)
    new_main = Fraction(1, 2)
    assert new_main - old_main == Fraction(1, 6)

    # Theorem 1.2: O(log^D N) bad primes, fixed b1, b2: 5/48 -> 5/24 (GRH: 1/4)
    old_t12 = Fraction(5, 48)
    new_t12 = Fraction(5, 24)
    grh_t12 = Fraction(1, 4)
    assert new_t12 - old_t12 == Fraction(5, 48)
    assert grh_t12 - new_t12 == Fraction(1, 24)

    # Theorem 1.3: O(log^D N) bad primes, fixed b1, almost all b2: 5/24 -> 5/12
    old_t13 = Fraction(5, 24)
    new_t13 = Fraction(5, 12)
    assert new_t13 - old_t13 == Fraction(5, 24)
    assert new_t12 < Fraction(7, 30) < new_t13 < new_main

    # Empirical AP Goldbach check on r in {3, 4, 5, 8} up to N = 10,000
    N_MAX = 10_000
    is_prime, primes = sieve_primes(N_MAX)
    expected_max_exc = {3: 8, 4: 62, 5: 152, 8: 458}
    for r in (3, 4, 5, 8):
        units = [b for b in range(1, r) if math.gcd(b, r) == 1]
        primes_by_class = {b: [p for p in primes if p % r == b] for b in units}
        max_exc_overall = 0
        total_pairs = 0
        for b1 in units:
            p1_list = primes_by_class[b1]
            for b2 in units:
                total_pairs += 1
                target_res = (b1 + b2) % r
                # Check all compatible even 2n <= N_MAX
                exc_list = []
                for even_n in range(2, N_MAX + 1, 2):
                    if even_n % r != target_res:
                        continue
                    found = False
                    for p1 in p1_list:
                        if p1 >= even_n:
                            break
                        q = even_n - p1
                        if is_prime[q] and q % r == b2:
                            found = True
                            break
                    if not found:
                        exc_list.append(even_n)
                if exc_list:
                    max_exc = max(exc_list)
                    if max_exc > max_exc_overall:
                        max_exc_overall = max_exc
        assert total_pairs == len(units) ** 2
        assert max_exc_overall == expected_max_exc[r], (
            f"Unexpected max AP Goldbach exception for r={r}: {max_exc_overall}"
        )
        print(f"  r={r} (phi(r)={len(units)}, {total_pairs} coprime pairs): 0 exceptions on ({max_exc_overall}, {N_MAX}]")
    print(f"  Exponents verified: 1/3 -> 1/2 (+1/6), 5/48 -> 5/24 -> 1/4, 5/24 -> 5/12")


def check_lichtman_2023_and_maynard_iii() -> None:
    print("\n=== 2. Lichtman (2023) & Maynard III (2025): Level Ladder & Factor Budgets ===")
    theta_ks = Fraction(7, 32)  # Kim-Sarnak bound for Gamma_0(q) exceptional eigenvalues
    theta_selberg = Fraction(0, 1)

    bv = Fraction(1, 2)
    bfi = Fraction(4, 7)
    maynard = Fraction(3, 5)
    lichtman_triply = (5 - 4 * theta_ks) / (8 - 6 * theta_ks)
    lichtman_goldbach = (5 - theta_ks) / 8
    selberg_triply = (5 - 4 * theta_selberg) / (8 - 6 * theta_selberg)
    selberg_goldbach = (5 - theta_selberg) / 8

    assert lichtman_triply == Fraction(66, 107)
    assert lichtman_goldbach == Fraction(153, 256)
    assert selberg_triply == Fraction(5, 8)
    assert selberg_goldbach == Fraction(5, 8)

    assert bv < bfi < lichtman_goldbach < maynard < lichtman_triply < selberg_triply
    assert lichtman_triply - maynard == Fraction(9, 535)
    assert selberg_triply - lichtman_triply == Fraction(7, 856)
    assert lichtman_goldbach - bv == Fraction(25, 256)

    # Goldbach upper bound gain over Wu (2004): 3.9104 -> 3.3907 (in Pi_a(a) = 2*S_a*a/log^2 a units)
    wu_gb = Fraction(39104, 10000)
    lichtman_gb = Fraction(33907, 10000)
    rel_gain = (wu_gb - lichtman_gb) / wu_gb
    assert lichtman_gb * 2 == Fraction(67814, 10000)
    assert float(rel_gain) > 0.1325
    assert abs(float(rel_gain) - 0.1329020) < 1e-6

    # Maynard III (2025) Theorem 1.1, 1.2, 1.3 factor exponent budgets
    # Thm 1.1: Q1 <= x^(1/10 - 3*delta), Q2 <= x^(4/10 + 4*delta) -> product x^(1/2 + delta)
    for d_num in (1, 10):
        delta = Fraction(1, d_num * 1000)
        e1 = Fraction(1, 10) - 3 * delta
        e2 = Fraction(4, 10) + 4 * delta
        assert e1 + e2 == Fraction(1, 2) + delta

    # Thm 1.2: 40*delta < e2 < 1/20 - 7*delta requires 47*delta < 1/20 <=> delta < 1/940
    # and Q3 lower < upper iff (1/10 + 12*delta - e2) < (1/10 - 4*delta - 3/5 * e2)
    # <=> 16*delta < (2/5)*e2 <=> e2 > 40*delta (exact match to Maynard's lower bound!)
    max_delta_t12 = Fraction(1, 20) / 47
    assert max_delta_t12 == Fraction(1, 940)
    assert Fraction(1, 1000) < max_delta_t12
    # Test concrete valid choice inside Maynard III Thm 1.2 at delta = 1/2000
    d_test = Fraction(1, 2000)
    e2_test = Fraction(1, 40)  # lies strictly in (40/2000 = 1/50, 1/20 - 7/2000 = 93/2000)
    assert 40 * d_test < e2_test < Fraction(1, 20) - 7 * d_test
    q3_lo = Fraction(1, 10) + 12 * d_test - e2_test
    q3_hi = Fraction(1, 10) - 4 * d_test - Fraction(3, 5) * e2_test
    assert q3_lo < q3_hi
    # Thm 1.3: [2/5 + 5*delta, 3/7] nonempty iff delta < (3/7 - 2/5)/5 = 1/175
    assert (Fraction(3, 7) - Fraction(2, 5)) / 5 == Fraction(1, 175)

    print(
        f"  Level ladder: 1/2 < 4/7 ({float(bfi):.6f}) < 153/256 ({float(lichtman_goldbach):.6f}) "
        f"< 3/5 (0.6) < 66/107 ({float(lichtman_triply):.6f}) < 5/8 (0.625)"
    )
    print(f"  Lichtman Goldbach upper bound: 3.3907 Pi_a(a) (= 6.7814 Theta(a)), gain vs Wu(2004) = {float(rel_gain)*100:.4f}%")
    print(f"  Maynard III Thm 1.2 consistency: 47*delta < 1/20 <=> delta < 1/940 (covers 0 < delta < 1/1000)")


def check_lee_nosal_2026() -> None:
    print("\n=== 3. Lee & Nosal (2026): Full Continuum Jump-Point Scan for psi(x) & theta(x) ===")
    LIMIT = 200_000
    is_prime, primes = sieve_primes(LIMIT)

    # Exact von Mangoldt Lambda(n) for n <= LIMIT
    lam = [0.0] * (LIMIT + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= LIMIT:
            lam[pk] = lp
            pk *= p

    def ln_bound(x: float) -> float:
        lx = math.log(x)
        return math.sqrt(x) * lx * (lx - math.log(lx)) / (8.0 * math.pi)

    def ln_bound_deriv(x: float) -> float:
        # Exact derivative of B(x) = sqrt(x) * L * (L - log L) / (8*pi), L = log x
        lx = math.log(x)
        llx = math.log(lx)
        # d/dx [sqrt(x) * (L^2 - L*log L)] = (1/(2*sqrt(x))) * [L^2 - L*log L + 2*(2L - log L - 1)]
        return (lx * lx - lx * llx + 4.0 * lx - 2.0 * llx - 2.0) / (16.0 * math.pi * math.sqrt(x))

    def schoenfeld_bound(x: float) -> float:
        lx = math.log(x)
        return math.sqrt(x) * lx * lx / (8.0 * math.pi)

    # Verify 0 < B'(x) < 1 on [101, LIMIT]:
    # Because B'(x) in (0, 1), on every unit step [n-1, n) where f(x) = f(n-1) is constant:
    #   f(x) - x - B(x) is strictly decreasing (max at x = n-1)
    #   x - f(x) - B(x) is strictly increasing (sup at x -> n^-)
    # Thus checking both f(n) at x=n and f(n-1) at x=n rigorously certifies the ENTIRE real interval!
    max_b_deriv = max(ln_bound_deriv(float(n)) for n in range(101, LIMIT + 1))
    min_b_deriv = min(ln_bound_deriv(float(n)) for n in range(101, LIMIT + 1))
    assert 0.0 < min_b_deriv < max_b_deriv < 0.20, f"Unexpected B'(x) range: [{min_b_deriv}, {max_b_deriv}]"

    psi = 0.0
    theta = 0.0
    psi_violations = 0
    theta_violations = 0
    max_psi_ratio = (0.0, 0, "")
    max_theta_ratio = (0.0, 0, "")
    psi_below_101_fail = None
    theta_below_2657_fail = None

    for n in range(2, LIMIT + 1):
        psi_prev = psi
        theta_prev = theta
        psi += lam[n]
        if is_prime[n]:
            theta += lam[n]

        if n >= 101:
            bn = ln_bound(float(n))
            sb = schoenfeld_bound(float(n))
            assert bn < sb, f"Expected strict improvement over Schoenfeld at n={n}"
            # Right limit at x = n
            err_r = abs(psi - n)
            if err_r > bn:
                psi_violations += 1
            if err_r / bn > max_psi_ratio[0]:
                max_psi_ratio = (err_r / bn, n, "n+")
            # Left limit at x -> n^- (for n >= 102, interval [n-1, n) lies in [101, LIMIT])
            if n >= 102:
                err_l = abs(psi_prev - n)
                if err_l > bn:
                    psi_violations += 1
                if err_l / bn > max_psi_ratio[0]:
                    max_psi_ratio = (err_l / bn, n, "n-")
        elif n >= 10:
            bn = ln_bound(float(n))
            if abs(psi_prev - n) > bn:
                psi_below_101_fail = (n, "n-", abs(psi_prev - n) / bn)
            if abs(psi - n) > bn:
                psi_below_101_fail = (n, "n+", abs(psi - n) / bn)

        if n >= 2657:
            bn = ln_bound(float(n))
            err_r = abs(theta - n)
            if err_r > bn:
                theta_violations += 1
            if err_r / bn > max_theta_ratio[0]:
                max_theta_ratio = (err_r / bn, n, "n+")
            if n >= 2658:
                err_l = abs(theta_prev - n)
                if err_l > bn:
                    theta_violations += 1
                if err_l / bn > max_theta_ratio[0]:
                    max_theta_ratio = (err_l / bn, n, "n-")
        elif n >= 10:
            bn = ln_bound(float(n))
            if abs(theta_prev - n) > bn:
                theta_below_2657_fail = (n, "n-", abs(theta_prev - n) / bn)
            if abs(theta - n) > bn:
                theta_below_2657_fail = (n, "n+", abs(theta - n) / bn)

    assert psi_violations == 0, f"Lee-Nosal psi violations on [101, {LIMIT}]: {psi_violations}"
    assert theta_violations == 0, f"Lee-Nosal theta violations on [2657, {LIMIT}]: {theta_violations}"
    assert max_psi_ratio[1] == 223 and max_psi_ratio[2] == "n-" and 0.9625 < max_psi_ratio[0] < 0.9626
    assert max_theta_ratio[1] == 3299 and max_theta_ratio[2] == "n-" and 0.9796 < max_theta_ratio[0] < 0.9797
    assert psi_below_101_fail is not None and psi_below_101_fail[0] <= 100
    assert theta_below_2657_fail is not None and theta_below_2657_fail[0] <= 2656

    # Check exact sharpness right at 101^- (psi) and 2657^- (theta)
    # Recompute psi(100) and theta(2656) directly
    psi_100 = sum(lam[k] for k in range(2, 101))
    theta_2656 = sum(lam[k] for k in range(2, 2657) if is_prime[k])
    ratio_psi_101_minus = abs(psi_100 - 101.0) / ln_bound(101.0)
    ratio_theta_2657_minus = abs(theta_2656 - 2657.0) / ln_bound(2657.0)
    assert 1.2212 < ratio_psi_101_minus < 1.2213, f"Unexpected psi(101^-) ratio={ratio_psi_101_minus}"
    assert 1.0385 < ratio_theta_2657_minus < 1.0386, f"Unexpected theta(2657^-) ratio={ratio_theta_2657_minus}"

    # Verify Theorem 1.1 vs Theorem 1.2 crossover at log(x) = 30369.581...
    def thm11_minus_thm12_bracket(L: float) -> float:
        ll = math.log(L)
        thm11 = L / (8.0 * math.pi) - (1.0 / (2.0 * math.pi) + 1.465 / L) * ll + 1.2325
        thm12 = (L - ll) / (8.0 * math.pi)
        return thm11 - thm12

    d_lo = thm11_minus_thm12_bracket(30369.58)
    d_hi = thm11_minus_thm12_bracket(30369.59)
    assert d_lo > 0.0 and d_hi < 0.0, f"Unexpected Thm 1.1/1.2 crossover signs: {d_lo}, {d_hi}"

    # Verify Corollary 1.3 Mertens bounds at x = 200,000
    # E = -1.33258227573322088..., B = 0.26149721284764278..., C = 0.57721566490153286...
    m1_sum = sum(math.log(p) / p for p in primes)
    m2_sum = sum(1.0 / p for p in primes)
    m3_prod = 1.0
    for p in primes:
        m3_prod *= 1.0 - 1.0 / p
    E_const = -1.33258227573322088
    B_const = 0.26149721284764278
    C_euler = 0.57721566490153286
    lx_lim = math.log(LIMIT)
    m1_rhs = 3.0 * lx_lim * lx_lim / (8.0 * math.pi * math.sqrt(LIMIT))
    m2_rhs = 3.0 * lx_lim / (8.0 * math.pi * math.sqrt(LIMIT))
    assert abs(m1_sum - lx_lim - E_const) <= m1_rhs
    assert abs(m2_sum - math.log(lx_lim) - B_const) <= m2_rhs
    assert abs(math.exp(C_euler) * lx_lim * m3_prod - 1.0) <= m2_rhs
    assert abs((math.exp(-C_euler) / lx_lim) / m3_prod - 1.0) <= m2_rhs

    print(f"  0 violations on ALL real x in [101, {LIMIT}] for psi (max ratio={max_psi_ratio[0]:.6f} at {max_psi_ratio[1]}{max_psi_ratio[2]})")
    print(f"  0 violations on ALL real x in [2657, {LIMIT}] for theta (max ratio={max_theta_ratio[0]:.6f} at {max_theta_ratio[1]}{max_theta_ratio[2]})")
    print(f"  Exact threshold sharpness confirmed: psi(101^-) ratio={ratio_psi_101_minus:.6f} > 1, theta(2657^-) ratio={ratio_theta_2657_minus:.6f} > 1")
    print(f"  Thm 1.1 / 1.2 crossover verified strictly in log(x) in (30369.58, 30369.59)")
    print(f"  Corollary 1.3 all 4 Mertens bounds verified at x = {LIMIT}")


def check_perelli_pintz_and_acpp_2026() -> None:
    print("\n=== 4. Perelli-Pintz (2026) & ACPP (2026): Dimensional Audit, Exponents & Empirical Check ===")
    # Perelli-Pintz (2026, arXiv:2610.29470v1) dimensional audit:
    pp_index_exp = Fraction(19, 24)
    trivial_value_exp = Fraction(1, 2)  # #{m : 2m^2 <= X} = floor(sqrt(X/2)) ~ X^(1/2)
    assert pp_index_exp < 1
    assert pp_index_exp > trivial_value_exp  # Proves abstract wording "below X ... X^(19/24)" is dimensionally vacuous!
    pp_value_exp = pp_index_exp * Fraction(1, 2)
    assert pp_value_exp == Fraction(19, 48)
    assert pp_value_exp < trivial_value_exp
    # Check Perelli-Pintz eq. (3.10) Holder exponent in X: (19/24)*(1/2) + 3/4 + 1/4 = 1 + 19/48
    assert pp_index_exp * Fraction(1, 2) + Fraction(3, 4) + Fraction(1, 4) == 1 + pp_value_exp

    # ACPP (2026, arXiv:2611.09386v1) Theorem 1 Holder identity & exponent table
    def acpp_holder_check(k: int, q: int, b: int) -> Fraction:
        # Holder exponents: p1 = q, p2 = q/(q-2), p3 = q
        assert Fraction(1, q) + Fraction(q - 2, q) + Fraction(1, q) == 1
        # |S_w|^2 = (|S_w|^4)^(1/q) * (|S_w|^2)^(1 - 2/q)
        assert Fraction(4, q) + Fraction(2 * (q - 2), q) == 2
        # X-exponent: (5/2)/q + 1*(1 - 2/q) = 1 + 1/(2q)
        x_exp = Fraction(5, 2 * q) + Fraction(q - 2, q)
        assert x_exp == 1 + Fraction(1, 2 * q)
        # After dividing by X * Z^(1/2) and squaring, using X ~ N^k:
        # Z <= N^(2 * (k/(2q) + b/q)) = N^((k + 2b)/q)
        return Fraction(k + 2 * b, q)

    alpha = {
        2: acpp_holder_check(2, 4, 0),
        3: acpp_holder_check(3, 8, 1),
        4: acpp_holder_check(4, 8, 1),
    }
    for k in (5, 6, 7, 10):
        q_nec = k * (k + 1)
        b_nec = k * (k - 1) // 2
        alpha[k] = acpp_holder_check(k, q_nec, b_nec)
        assert alpha[k] == 1 - Fraction(1, k + 1)

    assert alpha[2] == Fraction(1, 2)
    assert alpha[3] == Fraction(5, 8)
    assert alpha[4] == Fraction(3, 4)
    assert alpha[5] == Fraction(5, 6)
    assert alpha[6] == Fraction(6, 7)
    assert alpha[2] < alpha[3] < alpha[4] < alpha[5] < alpha[6] < 1
    assert pp_index_exp - alpha[2] == Fraction(7, 24)  # ACPP beats PP on squares by 7/24

    # Crossover between Hughes-Wooley (q=8, b=1) and Wooley NEC (q=k(k+1), b=k(k-1)/2)
    hw_k4 = acpp_holder_check(4, 8, 1)
    nec_k4 = acpp_holder_check(4, 20, 6)
    hw_k5 = acpp_holder_check(5, 8, 1)
    nec_k5 = acpp_holder_check(5, 30, 10)
    assert hw_k4 == Fraction(3, 4) < nec_k4 == Fraction(4, 5)
    assert nec_k5 == Fraction(5, 6) < hw_k5 == Fraction(7, 8)

    # Section 5 Borel-Cantelli thresholds r > 1/(1 - alpha_k)
    assert Fraction(1, 1 - alpha[2]) == Fraction(2, 1)
    assert Fraction(1, 1 - alpha[3]) == Fraction(8, 3)
    assert Fraction(1, 1 - alpha[4]) == Fraction(4, 1)
    assert Fraction(1, 1 - alpha[5]) == Fraction(6, 1)

    # Empirical verification: EVERY 2m^2 (2 <= m <= 200, up to 80,000) and 2m^3 (2 <= m <= 35, up to 85,750)
    MAX_VAL = max(2 * 200 * 200, 2 * 35 * 35 * 35)
    is_prime, primes = sieve_primes(MAX_VAL)

    def is_goldbach(val: int) -> bool:
        for p in primes:
            if p > val // 2:
                return False
            if is_prime[val - p]:
                return True
        return False

    sq_excs = [m for m in range(2, 201) if not is_goldbach(2 * m * m)]
    cu_excs = [m for m in range(2, 36) if not is_goldbach(2 * m * m * m)]
    assert not is_goldbach(2)  # trivial m=1 edge case: 2*1^2 = 2 is not a sum of two primes
    assert len(sq_excs) == 0, f"Unexpected 2m^2 exceptions: {sq_excs}"
    assert len(cu_excs) == 0, f"Unexpected 2m^3 exceptions: {cu_excs}"

    print(f"  Perelli-Pintz dimensional audit: index N^(19/24) <=> value X^(19/48) < X^(1/2) < X^(19/24)")
    print(f"  ACPP exponents: alpha_2=1/2 < alpha_3=5/8 < alpha_4=3/4 < alpha_5=5/6 < alpha_6=6/7 (saves 7/24 over PP)")
    print(f"  Empirical check: 0 exceptions for 2m^2 (2<=m<=200, <=80,000) and 2m^3 (2<=m<=35, <=85,750)")


def check_luo_song_2026() -> None:
    print("\n=== 5. Luo-Song (2026): 18-Power Binary Bridge H_18 & sin^2(pi*x/N) Moments ===")
    B = 4 * 10**18
    E = 61
    r = 18
    assert 1 <= r <= E
    assert 2**E == 2305843009213693952
    assert 2**E <= B - 4
    assert 2 ** (E + 1) > B - 4  # E = 61 is maximal valid exponent for B = 4e18

    H_18 = B + (2 ** (r + 1) - 2) * (2**E)
    assert H_18 == 1208925207928610747318272
    assert 2 * r + 4 == 40
    assert E - (r - 1) == 44  # minimum exponent after <= 17 splittings

    # Verify L_N = floor(log_2(N / 8)) >= 76 for N = H_18 + 2
    N0 = H_18 + 2
    assert (N0 // 8).bit_length() - 1 == 76
    L0 = 76
    assert 2**L0 <= N0 // 8 < 2 ** (L0 + 1)

    # First-moment error eps_N (eq. 1.9) at N0 = H_18 + 2, L = 76
    log_N0 = math.log(N0)
    eps_N0 = (2.0 * math.pi**2 / 3.0) * (3.0 / (16.0 * L0) + 9.0 / (2.0 * L0 * L0)) + (
        2.0 * log_N0 * log_N0 / (math.pi * math.sqrt(N0))
    )
    rhs_m9 = 2.0 * (1.0 - eps_N0) ** 2
    assert 0.0213 < eps_N0 < 0.0214
    assert 1.915 < rhs_m9 < 1.916

    # Verify sin^2(pi*x/N) nonnegativity, symmetry, and exact integrals int_0^N w = N/2, int_0^N w^2 = 3N/8
    # Trapezoidal rule on [0, N] with M >= 8 points is EXACT for trigonometric polynomials of degree <= 4!
    N_test = 100.0
    M = 64
    xs = [N_test * j / M for j in range(M)]
    ws = [math.sin(math.pi * x / N_test) ** 2 for x in xs]
    assert all(0.0 <= w <= 1.0 + 1e-15 for w in ws)
    for j in range(1, M):
        assert abs(ws[j] - ws[M - j]) < 1e-14
    int_w = (N_test / M) * sum(ws)
    int_w2 = (N_test / M) * sum(w * w for w in ws)
    assert abs(int_w - N_test / 2.0) < 1e-12
    assert abs(int_w2 - 3.0 * N_test / 8.0) < 1e-12

    print(f"  H_18 = {H_18} (exact match; E=61 maximal; min exponent after splitting = 44)")
    print(f"  At N = H_18 + 2: L_N = {L0}, eps_N = {eps_N0:.6f}, threshold 2*(1-eps_N)^2 = {rhs_m9:.6f}")
    print(f"  sin^2(pi*x/N) integrals verified: int w = {int_w:.6f} (N/2), int w^2 = {int_w2:.6f} (3N/8)")


def check_li_shen_2026() -> None:
    print("\n=== 6. Li-Shen (2026): Finite 1+2 Range Overlap & Lemma 2.1 Sieve Identity ===")
    B = 4 * 10**18
    log_B = math.log(B)
    assert log_B > 42.83
    assert 42.83282 < log_B < 42.83283
    # Verify paper's explicit 32-term series lower bound 2*0.69314 + 18*2.30258 = 42.83272 < log(B)
    series_lo = 2 * Fraction(69314, 10**5) + 18 * Fraction(230258, 10**5)
    assert series_lo == Fraction(4283272, 10**5)
    assert float(series_lo) < log_B

    log10_e4600 = 4600.0 / math.log(10.0)
    assert 1997.75 < log10_e4600 < 1997.76  # e^4600 > 10^1997.75

    # Verify Lemma 2.1 exact 3-factor algebraic identity over rational grid in [0, 1]^3
    grid = [Fraction(k, 4) for k in range(5)]
    perms = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
    for h0 in grid:
        for h1 in grid:
            for h2 in grid:
                hs = (h0, h1, h2)
                lhs = (
                    Fraction(1, 1)
                    - Fraction(1, 2) * sum(1 - hi for hi in hs)
                    - Fraction(1, 4) * sum((1 - hs[i] / 3) * hs[j] * hs[k] for i, j, k in perms)
                )
                rhs = -Fraction(1, 2) * (1 - h0) * (1 - h1) * (1 - h2)
                assert lhs == rhs
                assert rhs <= 0

    # Verify 4-factor elimination: a = 3/32, c = 31/96 -> 3c + a = 17/16 > 1
    a_exp = Fraction(3, 32)
    d_exp = Fraction(21, 80)
    c_exp = Fraction(31, 96)
    b_exp = Fraction(65, 192)
    theta_exp = Fraction(19, 40)
    assert a_exp < Fraction(19, 80) < d_exp < c_exp < b_exp < theta_exp
    assert 3 * c_exp + a_exp == Fraction(17, 16) > 1

    # Verify Theorem 2.3 subrange coverage and margins > 0.00030
    m_lo = Fraction(352165717, 10**12)
    m_mid = Fraction(412488, 10**6) - Fraction(412171, 10**6)
    m_hi = Fraction(31064, 10**8)
    assert m_mid == Fraction(317, 10**6)
    assert min(m_lo, m_mid, m_hi) > Fraction(30, 10**5)
    # Intervals [42.83, 90], [90, 285], [280, 4600] overlap cleanly and cover [42.83, 4600]
    assert 42.83 < 90.0 and 90.0 < 280.0 < 285.0 < 4600.0

    print(f"  log(4*10^18) = {log_B:.6f} > 42.83 (gapless overlap); e^4600 ~ 10^{log10_e4600:.2f}")
    print(f"  Lemma 2.1 exact 3-factor residual -prod(1-h_i)/2 <= 0 verified on 125 rational triples; 3c+a = 17/16 > 1")


def check_qazaqzeh_rawashdeh_quarantine() -> None:
    print("\n=== 7. Qazaqzeh-Rawashdeh (2026, QUARANTINED): Big-O Upper Bound Vacuity ===")
    # Demonstrate explicitly that f(2n) = 0 satisfies f(2n) <= C * n / (log n)^2 for every C > 0, n >= 3
    for C in (1e-6, 1e-3, 1.0, 100.0):
        for n in (3, 10, 100, 1000, 10_000):
            bound = C * n / (math.log(n) ** 2)
            assert 0.0 <= bound and bound > 0.0
    # Contrast with actual Goldbach count r2(2n) >= 1 on [6, 2000]
    is_prime, primes = sieve_primes(2000)
    min_r2 = min(
        sum(1 for p in primes if p < even_n and is_prime[even_n - p])
        for even_n in range(6, 2001, 2)
    )
    assert min_r2 >= 1
    print(f"  f(2n) = 0 satisfies 0 <= C*n/(log n)^2 for all C>0, n>=3 => O(n/log^2 n) NEVER implies r2(2n) >= 1 (actual min r2 on [6,2000] = {min_r2})")


def check_smmercuri_zeta_and_tauceti() -> None:
    print("\n=== 8. smmercuri/zeta & TauCeti: Riemann-von Mangoldt Zero-Count Consistency ===")
    # Certified Frontier rows verbatim from smmercuri/zeta README (commit 4704234df2d9)
    # (T, certified_zeros, kernel_cpu_hours, printed_cpu_ms_per_zero)
    frontier_rows = [
        (10_011, 10_156, 0.13, 46),
        (100_013, 138_090, 2.5, 65),
        (1_000_449, 1_748_002, 79.0, 164),
        (10_001_072, 21_138_563, 3161.0, 538),
        (100_000_300, 248_008_818, 139753.0, 2029),
    ]
    for T, cert_zeros, cpu_h, printed_ms in frontier_rows:
        # Riemann-von Mangoldt main term: N_RvM(T) = (T/(2*pi))*log(T/(2*pi*e)) + 7/8
        rvm = (T / (2.0 * math.pi)) * math.log(T / (2.0 * math.pi * math.e)) + 0.875
        abs_diff = abs(cert_zeros - rvm)
        rel_diff = abs_diff / cert_zeros
        # Note 1: cert_zeros counts zeros up to first Gram point g in [T, T+1), shifting N(T) by <= log(T/(2pi))/(2pi),
        # plus Brent-Platt-Trudgian |S(T)| <= 0.28*log(T)
        rigorous_envelope = 0.28 * math.log(T) + math.log(T / (2.0 * math.pi)) / (2.0 * math.pi) + 1.0
        assert rel_diff < 1e-3, f"Relative RvM mismatch at T={T}: {rel_diff}"
        assert abs_diff <= rigorous_envelope, f"Absolute RvM mismatch at T={T}: {abs_diff} > {rigorous_envelope}"

        # Cross-check CPU-ms / zero from README table (rounded cpu_h gives within ~2% of printed integer ms)
        calc_ms = cpu_h * 3_600_000.0 / cert_zeros
        assert abs(calc_ms - printed_ms) / printed_ms < 0.05, f"CPU-ms mismatch at T={T}: {calc_ms} vs {printed_ms}"
        print(
            f"  T={T:>11,d}: cert={cert_zeros:>11,d}, RvM={rvm:>13.2f}, "
            f"|diff|={abs_diff:5.2f} (<= {rigorous_envelope:5.2f}), rel={rel_diff:.2e}, calc_ms={calc_ms:.1f} (~{printed_ms})"
        )

    # Check batching rule at T = 100,000,300: nu = floor(sqrt(T/(2*pi))), batch = min(200, floor(2.75/(2.4e-5*nu)))
    nu_1e8 = math.isqrt(int(100_000_300 / (2.0 * math.pi)))
    batch_1e8 = min(200, int(2.75 / (2.4e-5 * nu_1e8)))
    assert nu_1e8 == 3989
    assert batch_1e8 == 28
    # Tree fan-in 125: 3 levels hold up to 125^4 = 244,140,625 batches (> 6,013,448 modules at 1e8)
    assert 125**3 == 1_953_125 < 6_013_448 < 125**4 == 244_140_625
    print(f"  v1-1e8 scaling verified: nu={nu_1e8}, batch_size={batch_1e8}, 125^3 < 6,013,448 < 125^4")


def main() -> None:
    check_salmensuu_2022()
    check_lichtman_2023_and_maynard_iii()
    check_lee_nosal_2026()
    check_perelli_pintz_and_acpp_2026()
    check_luo_song_2026()
    check_li_shen_2026()
    check_qazaqzeh_rawashdeh_quarantine()
    check_smmercuri_zeta_and_tauceti()
    print("\nALL WAVE 6B INDEPENDENT MATHEMATICAL & NUMERICAL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
