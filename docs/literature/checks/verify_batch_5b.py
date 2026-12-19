#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Wave 5B Literature Audit.

Covers all 11 assigned Wave 5B entries (pure Python 3.10+ stdlib, zero I/O, zero network):
1. Polymath8b (2014, arXiv:1407.4897): admissibility & minimal diameters for k=2, 3, 5, 6,
   constructive verification of an admissible 50-tuple of diameter 246, exhaustive proof that
   H(3) = 6 (GEH optimal H_1 <= 6), and exact rational exponent 4 - 24/181 = 700/181 < 4.
2. Davenport (2000, GTM 74 3rd ed.) & Nathanson (1996, GTM 164): exact Gauss sum magnitude
   |tau(chi)|^2 = q for all primitive Dirichlet characters mod q in {3, 5, 7, 8} (and vanishing
   of imprimitive mod 8 Gauss sum), exact Polya-Vinogradov bound for q in {5, 7, 11},
   Nathanson Ch. 8 ternary singular series S_3(n) (> 1 for odd n, = 0 for even n) with rigorous
   truncation tail bound, and Ch. 10 Chen p + P_2 empirical check.
3. Maynard I & II (2025, Memoirs AMS 306(1542)/(1543)): exact rational level-of-distribution
   ladder 1/2 < 11/21 < 4/7 < 3/5, exact gains 1/42 and 1/35, and B13 corner beta+2*beta'=1.
4. Fiori-Kadiri-Swidinsky (2022/2023, arXiv:2206.12557, Res. Number Theory 9:63): exact pi(x)
   vs high-precision Simpson quadrature Li(x) on x in {2, 10, 100, 1000, 10000, 100000},
   asserting |pi(x) - Li(x)| < 9.2211 * x * sqrt(log x) * exp(-0.8476 * sqrt(log x)) at all
   tested x, plus crossover L_0 where the global envelope drops below x / log x.
5. alpha-squared-labs/Lean-Goldbach (commit a6bda044bbd8): exact rational exceptional-set
   exponent ladder 343/1000 < 69/200 < 2/5 < 1/2 < 7/10 < 72/100 < 879/1000 < 914/1000,
   1 - 31/200 = 69/200, and empirical low-representation count E_{49/100}(10000).
6. gersh/ternary-goldbach-lean (commit 27df23af6a71): direct ternary Goldbach verification for
   every odd 7 <= n <= 5000 (and n = 5 boundary), plus audited trust-atom accounting
   (3 + 93 = 96, 3 + 93 + 9 = 105, 70 + 40 = 110, 10 + 25 + 75 = 110).
7. amellendijk/selberg-sieve4 (commit 64530a38a1e7): verification of the proved explicit
   Brun-Titchmarsh bound primesBetween_le <= 2y/log z + 6z(1 + log z)^3 on concrete grids.
8. jasondavies/iwaniec-linear-sieve (commit 84dfeff69393): independent proof of the published
   [I71, Lemma 5] erratum via Simpson quadrature of I(s) = int_1^{s-2} log(t)/(t+1) dt, exact
   sign-flip derivative check F'(s) = -f(s-1)/(s-1) on (3, 5), and [I78] Jacobsthal scaling.
9. WESSELL0/goldbach-lean4-contributions (commit 5fba23d54a64): small-scale empirical check of
   psi(x) - x <= 0.94 * sqrt(x) on [1000, 100000], rational exponent 1323/1000 > 1279/1000 for
   p | n^2 + 1, and empirical Chen-prime representations of 6t^2 + 4 for 1 <= t <= 100.
"""
from __future__ import annotations

import cmath
from fractions import Fraction
import math


def sieve_primes(limit: int) -> tuple[bytearray, list[int]]:
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    if limit >= 1:
        is_prime[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_prime[i]:
            start = i * i
            is_prime[start : limit + 1 : i] = bytearray((limit - start) // i + 1)
    primes = [i for i in range(2, limit + 1) if is_prime[i]]
    return is_prime, primes


def compute_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, int(limit**0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def is_p2(n: int, spf: list[int]) -> bool:
    if n < 2:
        return False
    p1 = spf[n]
    rem = n // p1
    if rem == 1:
        return True
    return spf[rem] == rem


def compute_von_mangoldt(limit: int, primes: list[int]) -> list[float]:
    lam = [0.0] * (limit + 1)
    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam[pk] = lp
            pk *= p
    return lam


def simpson_integrate(func, a: float, b: float, n_even: int) -> float:
    assert n_even > 0 and n_even % 2 == 0
    if a == b:
        return 0.0
    h = (b - a) / n_even
    s = func(a) + func(b)
    for i in range(1, n_even):
        x = a + i * h
        s += (4.0 if i % 2 == 1 else 2.0) * func(x)
    return s * h / 3.0


def compute_euler_gamma() -> float:
    """Euler-Mascheroni constant via Euler-Maclaurin at N=10000 (error < 1e-15)."""
    N = 10_000
    h_n = sum(1.0 / k for k in range(1, N + 1))
    return h_n - math.log(N) - 0.5 / N + 1.0 / (12.0 * N * N) - 1.0 / (120.0 * (N**4))


def check_polymath8b_2014() -> None:
    print("=== 1. Polymath8b (2014): Admissible Tuples, H(3)=6, Diam-246 50-Tuple, & 4 - 24/181 ===")
    _, primes_100 = sieve_primes(100)

    def is_admissible(tup: tuple[int, ...]) -> bool:
        k = len(tup)
        # Sufficient and necessary: check every prime p <= k (for p > k, <= k < p residues occupied)
        for p in primes_100:
            if p > k:
                break
            if len({x % p for x in tup}) == p:
                return False
        return True

    # Classic minimal admissible tuples and inadmissible counterexamples
    t2 = (0, 2)
    t3_a = (0, 2, 6)
    t3_b = (0, 4, 6)
    t5 = (0, 2, 6, 8, 12)
    t6 = (0, 4, 6, 10, 12, 16)
    assert is_admissible(t2) and t2[-1] - t2[0] == 2
    assert not is_admissible((0, 1))
    assert is_admissible(t3_a) and t3_a[-1] - t3_a[0] == 6
    assert is_admissible(t3_b) and t3_b[-1] - t3_b[0] == 6
    assert not is_admissible((0, 2, 4))
    assert is_admissible(t5) and t5[-1] - t5[0] == 12
    assert is_admissible(t6) and t6[-1] - t6[0] == 16

    # Exhaustive check that H(3) = 6 (minimum diameter of an admissible triple)
    min_diam_3 = min(
        h3
        for h3 in range(2, 10)
        for h2 in range(1, h3)
        if is_admissible((0, h2, h3))
    )
    assert min_diam_3 == 6, f"Expected H(3)=6, got {min_diam_3}"
    print(
        f"Classic admissible tuples verified: k=2 {t2} (diam 2), k=3 {t3_a}/{t3_b} (H(3)={min_diam_3}, "
        f"GEH limit), k=5 {t5} (diam 12), k=6 {t6} (diam 16) [ASSERTED]"
    )

    # Constructive verification of an admissible 50-tuple of diameter 246
    small_ps = [p for p in primes_100 if p <= 50]
    best_s: list[int] = []
    for o2 in (0, 1):
        for o3 in (0, 1, 2):
            if 0 % 2 == o2 or 246 % 2 == o2 or 0 % 3 == o3 or 246 % 3 == o3:
                continue
            cand = [x for x in range(247) if x % 2 != o2 and x % 3 != o3]
            for p in small_ps[2:]:
                counts = [(sum(1 for x in cand if x % p == r), r) for r in range(p) if 0 % p != r and 246 % p != r]
                _, rbest = min(counts)
                cand = [x for x in cand if x % p != rbest]
            if len(cand) > len(best_s):
                best_s = cand
    t50 = tuple(best_s)
    assert len(t50) == 50, f"Expected 50-tuple, got {len(t50)}"
    assert t50[0] == 0 and t50[-1] == 246, f"Expected endpoints (0, 246), got ({t50[0]}, {t50[-1]})"
    assert is_admissible(t50), "Constructed 50-tuple failed admissibility check"
    print(f"Constructed explicit admissible 50-tuple on [0, 246]: len={len(t50)}, diam={t50[-1] - t50[0]} [ASSERTED]")

    # Exact rational exponent for H_m << m * exp((4 - 24/181) * m)
    saving = Fraction(24, 181)
    exp_uncond = Fraction(4) - saving
    exp_maynard = Fraction(4)
    exp_eh = Fraction(2)
    assert exp_uncond == Fraction(700, 181)
    assert exp_eh < exp_uncond < exp_maynard
    print(
        f"Unconditional asymptotic exponent 4 - 24/181 = {exp_uncond} = {float(exp_uncond):.6f} "
        f"(saving {saving} = {float(saving):.6f} vs Maynard 4, above EH 2) [ASSERTED]"
    )


def check_davenport_and_nathanson() -> None:
    print("\n=== 2. Davenport (2000) & Nathanson (1996): Gauss Sums, Polya-Vinogradov, & S_3(n) ===")

    # Helper: build all Dirichlet characters mod prime p via primitive root g
    def primitive_chars_mod_prime(p: int, g: int) -> list[list[complex]]:
        dlog = {}
        cur = 1
        for k in range(p - 1):
            dlog[cur] = k
            cur = (cur * g) % p
        assert len(dlog) == p - 1
        chars = []
        for j in range(1, p - 1):  # j=0 is principal; all j=1..p-2 are primitive for prime p
            chi = [0j] * p
            for a, k in dlog.items():
                chi[a] = cmath.exp(2j * math.pi * j * k / (p - 1))
            chars.append(chi)
        return chars

    def gauss_sum(chi: list[complex], q: int) -> complex:
        return sum(chi[a] * cmath.exp(2j * math.pi * a / q) for a in range(q))

    # Build primitive characters mod 3, 5, 7 and mod 8
    prim_groups: dict[int, list[list[complex]]] = {
        3: primitive_chars_mod_prime(3, 2),
        5: primitive_chars_mod_prime(5, 2),
        7: primitive_chars_mod_prime(7, 3),
        8: [
            # chi_1(3) = -1, chi_1(5) = -1, chi_1(7) = 1 (Kronecker (-8/.), primitive)
            [0j, 1 + 0j, 0j, -1 + 0j, 0j, -1 + 0j, 0j, 1 + 0j],
            # chi_2(3) = -1, chi_2(5) = 1, chi_2(7) = -1 is induced by mod 4 (NOT primitive!)
            # chi_3(3) = 1, chi_3(5) = -1, chi_3(7) = -1 (Kronecker (8/.), primitive)
            [0j, 1 + 0j, 0j, 1 + 0j, 0j, -1 + 0j, 0j, -1 + 0j],
        ],
    }
    # Wait: verify chi_mod8_prim1/2 are multiplicative homomorphisms on (Z/8Z)* = {1,3,5,7}
    for q, chars in prim_groups.items():
        max_err = 0.0
        for chi in chars:
            for a in range(q):
                for b in range(q):
                    assert abs(chi[(a * b) % q] - chi[a] * chi[b]) < 1e-12
            tau = gauss_sum(chi, q)
            err = abs(abs(tau) ** 2 - q)
            if err > max_err:
                max_err = err
            assert err < 1e-12, f"Gauss sum |tau|^2 != q for q={q}: got {abs(tau)**2}"
        print(f"Davenport Gauss sums mod q={q}: {len(chars)} primitive chars checked, max ||tau(chi)|^2 - q| = {max_err:.3e} [ASSERTED]")

    # Verify imprimitive character mod 8 (induced from mod 4: chi(3)=-1, chi(5)=1, chi(7)=-1) has tau(chi) = 0
    chi_imprim_8 = [0j, 1 + 0j, 0j, -1 + 0j, 0j, 1 + 0j, 0j, -1 + 0j]
    tau_imprim_8 = gauss_sum(chi_imprim_8, 8)
    assert abs(tau_imprim_8) < 1e-12
    print(f"Imprimitive character mod 8 (induced from mod 4): |tau(chi)| = {abs(tau_imprim_8):.3e} == 0 [ASSERTED]")

    # Polya-Vinogradov bound |sum_{n=1}^N chi(n)| <= sqrt(q) * log(q) for q in {5, 7, 11}
    pv_primes = [(5, 2), (7, 3), (11, 2)]
    for q, g in pv_primes:
        chars = primitive_chars_mod_prime(q, g)
        pv_rhs = math.sqrt(q) * math.log(q)
        max_partial = 0.0
        for chi in chars:
            running = 0j
            for n in range(1, q + 1):
                running += chi[n % q]
                v = abs(running)
                if v > max_partial:
                    max_partial = v
            # Full period sum must vanish identically, so checking 1..q covers all N >= 1
            assert abs(running) < 1e-12
        assert max_partial < pv_rhs, f"Polya-Vinogradov violated for q={q}: {max_partial} >= {pv_rhs}"
        print(
            f"Polya-Vinogradov q={q}: max_{{chi,N}} |sum_{{n<=N}} chi(n)| = {max_partial:.6f} "
            f"< sqrt(q)*log(q) = {pv_rhs:.6f} [ASSERTED]"
        )

    # Nathanson Ch. 8: Ternary Goldbach singular series S_3(n)
    P_LIM = 100_000
    is_prime, primes = sieve_primes(P_LIM)
    # Rigorous multiplicative tail above P_LIM: prod_{p>P} (1 + 1/(p-1)^3) <= exp(sum_{m>=P} 1/m^3) <= exp(1/(2*(P-1)^2))
    tail_factor = math.exp(1.0 / (2.0 * ((P_LIM - 1) ** 2)))
    assert tail_factor - 1.0 < 1e-9

    def singular_series_3_bounds(n: int) -> tuple[float, float]:
        if n % 2 == 0:
            return 0.0, 0.0
        prod = 1.0
        for p in primes:
            if n % p == 0:
                prod *= 1.0 - 1.0 / ((p - 1) ** 2)
            else:
                prod *= 1.0 + 1.0 / ((p - 1) ** 3)
        # Since all primes > P_LIM do not divide n (for n <= P_LIM) and have factor > 1:
        assert n <= P_LIM
        return prod, prod * tail_factor

    for n_even in (6, 8, 100):
        lo, hi = singular_series_3_bounds(n_even)
        assert lo == 0.0 and hi == 0.0
    for n_odd in (7, 9, 15, 105):
        lo, hi = singular_series_3_bounds(n_odd)
        assert lo > 1.0 and hi - lo < 1e-9, f"Unexpected S_3({n_odd}) bounds: [{lo}, {hi}]"
        print(f"Nathanson Ch.8 ternary singular series S_3({n_odd:3d}) in [{lo:.8f}, {hi:.8f}] (> 1; even S_3 = 0) [ASSERTED]")

    # Nathanson Ch. 10: Chen's theorem empirical check 2N = p + P_2 on [4, 2000]
    spf = compute_spf(2000)
    chen_missing = []
    chen_counts = {}
    for two_n in range(4, 2001, 2):
        cnt = sum(1 for p in primes if p < two_n and is_p2(two_n - p, spf))
        if cnt == 0:
            chen_missing.append(two_n)
        if two_n in (1000, 2000):
            chen_counts[two_n] = cnt
    assert len(chen_missing) == 0 and chen_counts == {1000: 122, 2000: 207}
    print(
        f"Nathanson Ch.10 Chen (2N = p + P_2) on even [4, 2000]: 0 exceptions; "
        f"counts(1000)={chen_counts[1000]}, counts(2000)={chen_counts[2000]} [ASSERTED]"
    )


def check_maynard_2025_large_moduli() -> None:
    print("\n=== 3. Maynard I & II (2025): Fixed-Residue & Well-Factorable Level-of-Distribution Ladder ===")
    theta_bv = Fraction(1, 2)
    theta_m1 = Fraction(11, 21)
    theta_bfi = Fraction(4, 7)
    theta_m2 = Fraction(3, 5)

    assert theta_bv < theta_m1 < theta_bfi < theta_m2
    gain_m1_over_bv = theta_m1 - theta_bv
    gain_m2_over_bfi = theta_m2 - theta_bfi
    gain_m2_over_bv = theta_m2 - theta_bv
    assert gain_m1_over_bv == Fraction(1, 42)
    assert gain_m2_over_bfi == Fraction(1, 35)
    assert gain_m2_over_bv == Fraction(1, 10)
    print(
        f"Level ladder: BV={theta_bv} ({float(theta_bv):.6f}) < Maynard-I={theta_m1} ({float(theta_m1):.6f}, "
        f"+{gain_m1_over_bv}) < BFI={theta_bfi} ({float(theta_bfi):.6f}) < Maynard-II={theta_m2} "
        f"({float(theta_m2):.6f}, +{gain_m2_over_bfi} over BFI, +{gain_m2_over_bv} over BV) [ASSERTED]"
    )

    # B13 symmetric Goldbach corner: Kloosterman square-root condition beta + 2*beta' > 1 fails at (1/3, 1/3)
    beta = Fraction(1, 3)
    b13_sum = beta + 2 * beta
    assert b13_sum == Fraction(1, 1)
    print(f"B13 Goldbach growing-residue boundary at beta=beta'=1/3: beta + 2*beta' = {b13_sum} (not > 1) [ASSERTED]")


def check_fks_2022_2023_pnt_error() -> None:
    print("\n=== 4. Fiori-Kadiri-Swidinsky (2022/2023, arXiv:2206.12557): |pi(x) - Li(x)| Explicit Bound ===")
    X_MAX = 100_000
    _, primes = sieve_primes(X_MAX)

    def li_exact(x: float, n_per_seg: int = 2000) -> float:
        """Compute Li(x) = int_2^x dt / log(t) via piecewise Simpson quadrature (error < 1e-12)."""
        if x <= 2.0:
            return 0.0
        knots = [2.0]
        for k in (4.0, 10.0, 30.0, 100.0, 300.0, 1000.0, 10_000.0, 100_000.0):
            if k < x:
                knots.append(k)
        knots.append(x)
        inv_log = lambda t: 1.0 / math.log(t)
        total = 0.0
        for a, b in zip(knots[:-1], knots[1:]):
            total += simpson_integrate(inv_log, a, b, n_per_seg)
        return total

    def fks_pi_bound(x: float) -> float:
        lx = math.log(x)
        return 9.2211 * x * math.sqrt(lx) * math.exp(-0.8476 * math.sqrt(lx))

    # Cross-check Li(10) against known reference ~ 5.120435724669805 and verify Simpson refinement stability
    li_10_coarse = li_exact(10.0, n_per_seg=2000)
    li_10_fine = li_exact(10.0, n_per_seg=4000)
    assert abs(li_10_coarse - li_10_fine) < 1e-11
    assert 5.120435 < li_10_fine < 5.120436

    # Check exact pi(x) and FKS bound at x in {2, 10, 100, 1000, 10000, 100000}
    test_xs = [2, 10, 100, 1000, 10_000, 100_000]
    expected_pi = {2: 1, 10: 4, 100: 25, 1000: 168, 10_000: 1229, 100_000: 9592}
    idx = 0
    for x in test_xs:
        while idx < len(primes) and primes[idx] <= x:
            idx += 1
        pi_x = idx
        assert pi_x == expected_pi[x], f"pi({x}) mismatch: {pi_x}"
        li_x = li_exact(float(x))
        err = abs(pi_x - li_x)
        bnd = fks_pi_bound(float(x))
        assert err < bnd, f"FKS bound violated at x={x}: {err} >= {bnd}"
        print(
            f"  x={x:6d}: pi(x)={pi_x:4d}, Li(x)={li_x:10.4f}, |pi-Li|={err:8.4f} "
            f"< FKS_bound={bnd:11.4f} (ratio={err/bnd:.6e}) [ASSERTED]"
        )

    # Find nontriviality threshold L_0 = log(x_0) where 9.2211 * sqrt(L) * exp(-0.8476 * sqrt(L)) = 1/L
    # (i.e., where the global bound drops below the main-term scale x / log(x))
    def ratio_to_main(L: float) -> float:
        return 9.2211 * (L ** 1.5) * math.exp(-0.8476 * math.sqrt(L))

    lo, hi = 50.0, 200.0
    assert ratio_to_main(lo) > 1.0 > ratio_to_main(hi)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if ratio_to_main(mid) > 1.0:
            lo = mid
        else:
            hi = mid
    L0 = 0.5 * (lo + hi)
    log10_x0 = L0 / math.log(10.0)
    assert abs(ratio_to_main(L0) - 1.0) < 1e-12
    assert 124.0 < L0 < 125.0
    print(
        f"FKS global envelope crossover (bound == x/log x): L_0 = log(x_0) = {L0:.6f} "
        f"(x_0 ~ 10^{log10_x0:.2f}; use piecewise numerical tables below x_0!) [ASSERTED]"
    )


def check_alpha_squared_lean_goldbach() -> None:
    print("\n=== 5. alpha-squared-labs/Lean-Goldbach: Exponent Ladder & E_{49/100}(10000) ===")
    e_paper = Fraction(343, 1000)
    e_lean_69 = Fraction(69, 200)
    saving_31 = Fraction(31, 200)
    e_two_fifths = Fraction(2, 5)
    e_hl_grh = Fraction(1, 2)
    e_zhao = Fraction(7, 10)
    e_pintz = Fraction(72, 100)
    e_lu = Fraction(879, 1000)
    e_li = Fraction(914, 1000)

    assert e_hl_grh - saving_31 == e_lean_69
    assert e_hl_grh - Fraction(1, 10) == e_two_fifths
    assert e_paper < e_lean_69 < e_two_fifths < e_hl_grh < e_zhao < e_pintz < e_lu < e_li
    thresh_69 = Fraction(49, 100)
    thresh_25 = Fraction(4, 25)
    assert Fraction(0) < thresh_25 < thresh_69 < Fraction(1)
    print(
        f"Exponent ladder: {e_paper} < {e_lean_69} (= 1/2 - {saving_31}) < {e_two_fifths} (= 1/2 - 1/10) < {e_hl_grh} "
        f"< {e_zhao} < {e_pintz} < {e_lu} < {e_li} [ASSERTED]"
    )

    # Empirical check of E_{49/100}(10000): count even 4 <= n <= 10000 with G(n) < (49/100) * n * S_2(n)
    C2_LIM = 200_000
    _, primes_big = sieve_primes(C2_LIM)
    c2_upper = 1.0
    for p in primes_big:
        if p > 2:
            c2_upper *= 1.0 - 1.0 / ((p - 1) ** 2)
    # Rigorous tail: every prime p > P is odd (p-1 = 2k, k >= P/2), so
    # prod_{p>P} (1 - 1/(p-1)^2) >= exp(-1.001 * sum_{k>=P/2} 1/(4k^2)) >= exp(-1.001 / (2*(P-2))).
    c2_lower = c2_upper * math.exp(-1.001 / (2.0 * (C2_LIM - 2)))
    assert 0.66016 < c2_lower < c2_upper < 0.66017

    N_MAX = 10_000
    primes_N = [p for p in primes_big if p <= N_MAX]
    spf = compute_spf(N_MAX)
    G = [0.0] * (N_MAX + 1)
    p_logs = [(p, math.log(p)) for p in primes_N]
    for p, lp in p_logs:
        for q, lq in p_logs:
            s = p + q
            if s > N_MAX:
                break
            G[s] += lp * lq

    low_rep_49 = []
    low_rep_16 = []
    zero_rep = []
    for n in range(4, N_MAX + 1, 2):
        # Compute S_2(n) using exact factor product * 2*C_2
        s2_factor = 2.0
        m = n
        while m % 2 == 0:
            m //= 2
        while m > 1:
            p = spf[m]
            s2_factor *= (p - 1) / (p - 2)
            while m % p == 0:
                m //= p
        main_lo = n * s2_factor * c2_lower
        main_hi = n * s2_factor * c2_upper
        # Ensure our classification is insensitive to the C_2 tail error (< 1e-5)
        assert not (0.49 * main_lo <= G[n] <= 0.49 * main_hi), f"Ambiguous threshold at n={n}"
        assert not (0.16 * main_lo <= G[n] <= 0.16 * main_hi), f"Ambiguous 4/25 threshold at n={n}"
        if G[n] == 0.0:
            zero_rep.append(n)
        if G[n] < 0.49 * main_lo:
            low_rep_49.append(n)
        if G[n] < 0.16 * main_lo:
            low_rep_16.append(n)

    total_even = (N_MAX - 4) // 2 + 1
    assert total_even == 4999
    assert len(zero_rep) == 0
    assert low_rep_16 == [4, 6]
    assert low_rep_49 == [4, 6, 8, 10, 12, 14, 18, 20, 30, 38, 42, 68]
    print(
        f"On even [4, {N_MAX}] ({total_even} centres): E(10000)={len(zero_rep)}, "
        f"E_{{4/25}}(10000)={len(low_rep_16)} {low_rep_16}, "
        f"E_{{49/100}}(10000)={len(low_rep_49)} {low_rep_49} [ASSERTED]"
    )


def check_gersh_ternary_goldbach() -> None:
    print("\n=== 6. gersh/ternary-goldbach-lean: Ternary Goldbach [7, 5000] & Trust-Boundary Audit ===")
    LIMIT = 5000
    is_prime, primes = sieve_primes(LIMIT)

    # Precompute all sums of two primes up to LIMIT
    sum_two = bytearray(LIMIT + 1)
    for i, p in enumerate(primes):
        for q in primes[i:]:
            s = p + q
            if s > LIMIT:
                break
            sum_two[s] = 1

    # Verify n = 5 is NOT a sum of three primes (min sum of 3 primes is 2+2+2=6, min odd is 2+2+3=7)
    assert not any(5 - p >= 4 and sum_two[5 - p] for p in primes if p < 5)
    assert any(7 - p >= 4 and sum_two[7 - p] for p in primes if p < 7)

    # Verify every odd 7 <= n <= 5000 is a sum of three primes
    missing_odd = []
    odd_checked = 0
    for n in range(7, LIMIT + 1, 2):
        odd_checked += 1
        if not any(n - p >= 4 and sum_two[n - p] for p in primes if p <= n - 4):
            missing_odd.append(n)
    assert odd_checked == 2497
    assert len(missing_odd) == 0, f"Missing ternary Goldbach odd n: {missing_odd}"
    print(f"Ternary Goldbach verified for all {odd_checked} odd integers in [7, {LIMIT}] (n=5 excluded, 0 failures) [ASSERTED]")

    # Audited trust-atom accounting from gersh/ternary-goldbach-lean@27df23af6a71 README
    lean_foundations = 3
    named_external_atoms = 93
    fast_heavy_stubs = 9
    full_capstone_atoms = lean_foundations + named_external_atoms
    fast_capstone_atoms = full_capstone_atoms + fast_heavy_stubs
    assert full_capstone_atoms == 96
    assert fast_capstone_atoms == 105

    phala_empirical = 70
    finite_certs = 40
    total_evidence_fields = phala_empirical + finite_certs
    lean_proved_fields, receipt_ready_fields, proof_incomplete_fields = 10, 25, 75
    assert total_evidence_fields == 110
    assert lean_proved_fields + receipt_ready_fields + proof_incomplete_fields == total_evidence_fields
    print(
        f"Trust-boundary accounting: full={full_capstone_atoms} (3+{named_external_atoms}), "
        f"fast={fast_capstone_atoms} (+{fast_heavy_stubs} stubs); "
        f"Phala ledger={total_evidence_fields} ({lean_proved_fields} Lean + {receipt_ready_fields} receipt-ready + "
        f"{proof_incomplete_fields} proof-incomplete) [ASSERTED]"
    )


def check_amellendijk_selberg_sieve4() -> None:
    print("\n=== 7. amellendijk/selberg-sieve4: Explicit Brun-Titchmarsh primesBetween_le Check ===")
    is_prime, primes = sieve_primes(70_000)

    def primes_between(x: int, y: int) -> int:
        return sum(1 for n in range(x, x + y + 1) if is_prime[n])

    def bt_rhs(y: float, z: float) -> float:
        lz = math.log(z)
        return 2.0 * y / lz + 6.0 * z * ((1.0 + lz) ** 3)

    test_cases = [
        (10_000, 50_000, 50.0),
        (10_000, 50_000, 100.0),
        (10_000, 50_000, 200.0),
        (1_000, 10_000, 10.0),
        (1_000, 10_000, 25.0),
        (1_000, 10_000, 50.0),
    ]
    for x, y, z in test_cases:
        lhs = primes_between(x, y)
        rhs = bt_rhs(float(y), z)
        assert lhs < rhs, f"Brun-Titchmarsh bound violated at x={x}, y={y}, z={z}: {lhs} >= {rhs}"
        print(
            f"  [x={x:5d}, x+y={x+y:5d}], z={z:5.1f}: primesBetween={lhs:4d} < "
            f"2y/log(z) + 6z(1+log z)^3 = {rhs:10.2f} [ASSERTED]"
        )

    # Also verify fundamental_theorem_simple denominator S = sum_{l|P, l<=sqrt(y)} g(l) on a concrete small sieve
    # For P = 2*3*5*7 = 210, nu(p) = 1/p, g(p) = 1/(p-1), y = 49 (sqrt(y) = 7), divisors <= 7 of 210 are {1,2,3,5,6,7}
    divs_le7 = [1, 2, 3, 5, 6, 7]
    g_vals = {1: Fraction(1, 1), 2: Fraction(1, 1), 3: Fraction(1, 2), 5: Fraction(1, 4), 6: Fraction(1, 2), 7: Fraction(1, 6)}
    S_val = sum(g_vals[d] for d in divs_le7)
    assert S_val == Fraction(41, 12)
    # Note: lower bound S >= sum_{1<=m<=7} 1/m = 363/140 (from README)
    harm_7 = sum(Fraction(1, m) for m in range(1, 8))
    assert S_val > harm_7
    print(f"Selberg bounding sum check (P=210, y=49): S = {S_val} ({float(S_val):.6f}) > H_7 = {harm_7} ({float(harm_7):.6f}) [ASSERTED]")


def check_jasondavies_iwaniec_linear_sieve() -> None:
    print("\n=== 8. jasondavies/iwaniec-linear-sieve: [I71, Lemma 5] Erratum Proof & [I78] Jacobsthal ===")
    gamma = compute_euler_gamma()
    assert abs(gamma - 0.5772156649015329) < 1e-14
    two_e_gamma = 2.0 * math.exp(gamma)

    def I_int(s: float) -> float:
        return simpson_integrate(lambda t: math.log(t) / (t + 1.0), 1.0, s - 2.0, 2000)

    def F_printed(s: float) -> float:
        return s - 6.0 + two_e_gamma * (1.0 - I_int(s))

    def F_correct(s: float) -> float:
        return two_e_gamma * (1.0 + I_int(s)) - s

    def f_sieve_2_4(u: float) -> float:
        # [I71, Theorem 1] / Challenge.lean:159: f(u) = u - 2*e^gamma * log(u - 1) on [2, 4]
        return u - two_e_gamma * math.log(u - 1.0)

    # Check exact agreement at s = 3: F(3) = 2*e^gamma - 3
    f3_exact = two_e_gamma - 3.0
    assert abs(F_printed(3.0) - f3_exact) < 1e-12
    assert abs(F_correct(3.0) - f3_exact) < 1e-12
    assert abs(f_sieve_2_4(2.0) - 2.0) < 1e-12

    grid = [3.0, 3.5, 4.0, 4.5, 5.0]
    vals_corr = [F_correct(s) for s in grid]
    vals_prnt = [F_printed(s) for s in grid]

    # Assert F_correct is strictly decreasing and positive on [3, 5], whereas F_printed is wrongly increasing!
    assert all(vals_corr[i] > vals_corr[i + 1] for i in range(len(grid) - 1))
    assert vals_corr[-1] > 0.0
    assert abs(vals_corr[0] - 0.56214484) < 1e-6
    assert abs(vals_corr[-1] - 0.00870205) < 1e-6
    assert abs(vals_prnt[-1] - 1.11558762) < 1e-6
    assert all(vals_prnt[i] < vals_prnt[i + 1] for i in range(len(grid) - 1))

    # Exact delay-differential equation check on (3, 5): F'(s) MUST equal -f(s-1)/(s-1) < 0!
    h = 1e-6
    for s in (3.5, 4.0, 4.5):
        target_deriv = -f_sieve_2_4(s - 1.0) / (s - 1.0)
        d_corr_num = (F_correct(s + h) - F_correct(s - h)) / (2.0 * h)
        d_prnt_num = (F_printed(s + h) - F_printed(s - h)) / (2.0 * h)
        assert target_deriv < 0.0
        assert abs(d_corr_num - target_deriv) < 1e-9, f"F_correct'({s}) mismatch: {d_corr_num} vs {target_deriv}"
        assert abs(d_prnt_num + target_deriv) < 1e-9, f"F_printed'({s}) expected opposite sign: {d_prnt_num} vs {-target_deriv}"
        assert d_prnt_num > 0.0

    print(f"Euler constant check: 2*e^gamma - 3 = {f3_exact:.8f} (both formulas agree at s=3) [ASSERTED]")
    for s, vc, vp in zip(grid, vals_corr, vals_prnt):
        print(f"  s={s:.1f}: F_correct(s) = {vc:.8f} (decreasing), F_printed(s) = {vp:.8f} (WRONG, increasing)")
    print("Delay-ODE derivative check on (3,5): F_correct'(s) == -f(s-1)/(s-1) < 0 while F_printed'(s) == +f(s-1)/(s-1) > 0 [ASSERTED]")

    # [I78] Jacobsthal function sanity check on first r primes (max consecutive run m divisible by one of p_1..p_r)
    first_primes = [2, 3, 5, 7, 11, 13]
    expected_max_m = {2: 3, 3: 5, 4: 9, 5: 13, 6: 21}  # j(P_r) - 1
    for r in (2, 3, 4, 5, 6):
        ps = first_primes[:r]
        primorial = 1
        for p in ps:
            primorial *= p
        # Scan one full period [1, primorial + 1] (since 1 and primorial + 1 are coprime to primorial)
        max_run = 0
        cur_run = 0
        for x in range(1, primorial + 2):
            if any(x % p == 0 for p in ps):
                cur_run += 1
                if cur_run > max_run:
                    max_run = cur_run
            else:
                cur_run = 0
        assert max_run == expected_max_m[r], f"Unexpected Jacobsthal max_run for r={r}: {max_run}"
        scale = (r * math.log(r)) ** 2
        print(f"  [I78] r={r} (P_r={primorial:5d}): max run m={max_run:2d} (j(P_r)={max_run+1:2d}), m/(r log r)^2 = {max_run/scale:.4f} [ASSERTED]")


def check_wessell0_contributions() -> None:
    print("\n=== 9. WESSELL0/goldbach-lean4-contributions: psi(x) Empirical Check, 1.323 Exponent, & 6t^2+4 ===")
    LIMIT = 100_000
    is_prime, primes = sieve_primes(LIMIT)
    lam = compute_von_mangoldt(LIMIT, primes)

    # Empirical check of psi(x) - x <= 0.94 * sqrt(x) on [1000, 100000] at every integer & left limit
    psi = 0.0
    max_ratio = (-1e9, 0)
    for n in range(1, LIMIT + 1):
        psi_left = psi
        psi += lam[n]
        if n >= 1000:
            r_right = (psi - n) / math.sqrt(n)
            r_left = (psi_left - n) / math.sqrt(n)
            for r in (r_right, r_left):
                if r > max_ratio[0]:
                    max_ratio = (r, n)
    assert max_ratio[0] <= 0.94, f"psi(x) - x > 0.94*sqrt(x) on [1000, 100000]: {max_ratio}"
    assert max_ratio[1] == 24137 and abs(max_ratio[0] - 0.710161) < 1e-6
    print(
        f"Empirical check on [1000, 100000] (full Lean theorem covers [10^6, 10^10]): "
        f"max (psi(x) - x)/sqrt(x) = {max_ratio[0]:.6f} at x={max_ratio[1]} <= 0.94 [ASSERTED]"
    )

    # Exact rational exponent comparison for p | n^2 + 1: 1323/1000 = 1.323 > 1279/1000 (Merikoski 2022)
    exp_red_a = Fraction(1323, 1000)
    exp_merikoski = Fraction(1279, 1000)
    diff_exp = exp_red_a - exp_merikoski
    assert exp_red_a > exp_merikoski > Fraction(1, 1)
    assert diff_exp == Fraction(11, 250)
    print(
        f"Quadratic primes large prime factor exponent: {exp_red_a} ({float(exp_red_a):.3f}) > "
        f"{exp_merikoski} ({float(exp_merikoski):.3f}), diff = {diff_exp} ({float(diff_exp):.3f}) [ASSERTED]"
    )

    # Empirical Chen-prime representation of 6*t^2 + 4 for 1 <= t <= 100
    # Need spf up to 6*100^2 + 6 = 60006
    M_CHEN = 60_010
    spf = compute_spf(M_CHEN)
    chen_primes_set = {p for p in primes if p <= M_CHEN - 2 and is_p2(p + 2, spf)}
    chen_primes_list = sorted(chen_primes_set)
    failed_t = []
    for t in range(1, 101):
        target = 6 * t * t + 4
        if not any((target - p) in chen_primes_set for p in chen_primes_list if p <= target // 2):
            failed_t.append(t)
    assert len(failed_t) == 0, f"Unexpected failure for 6t^2+4 = p+q (Chen primes) on t in [1,100]: {failed_t}"
    print(f"Empirical Chen-prime sums 6t^2 + 4 = p + q on t in [1, 100] (up to 60,004): 0 failures [ASSERTED]")


def main() -> None:
    check_polymath8b_2014()
    check_davenport_and_nathanson()
    check_maynard_2025_large_moduli()
    check_fks_2022_2023_pnt_error()
    check_alpha_squared_lean_goldbach()
    check_gersh_ternary_goldbach()
    check_amellendijk_selberg_sieve4()
    check_jasondavies_iwaniec_linear_sieve()
    check_wessell0_contributions()
    print("\nALL WAVE 5B INDEPENDENT MATHEMATICAL & NUMERICAL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
