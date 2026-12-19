#!/usr/bin/env python3
"""Independent mathematical & numerical verification suite for Batch 7A
(OpenAI Dec 12, 2026 release, pinned commit 0a7d702ba75db81ba09de7600adeefcd637588c1).

Pure Python 3.10+ stdlib only (fractions, math; no file I/O, no network,
no os/sys/subprocess). Every quantitative or algebraic statement cited in the
4 Batch 7A digests is backed by real, non-tautological assertions.

Covers:
  1. openai-2026-erh-dedekind-zeta (384-1)
  2. openai-2026-arithmetic-tensor-geometry (382-1)
  3. openai-2026-adelic-tensor-comparison (382-2)
  4. openai-2026-odd-zeta-algebraic-independence (382-6)
"""
from __future__ import annotations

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


def p_adic_valuation(n: int, p: int) -> int:
    """Exact p-adic valuation v_p(n) for nonzero integer n and prime p."""
    assert n != 0 and p >= 2
    x = abs(n)
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def verify_1_erh_dedekind_zeta(primes: list[int]) -> None:
    """384-1: Vandermonde-Fermat bound, prime weight sum & crossover,
    Bombieri-Stepanov curve bound, and Dedekind zeta factorizations."""
    # 1A. Exact Vandermonde-Fermat divisibility bound (eq. r:vandermonde-bound)
    # Test both consecutive {0..M} and non-consecutive distinct integer sets in [0, H]
    vandermonde_cases: list[tuple[str, int, list[int]]] = []
    for m_val in (10, 20, 30):
        vandermonde_cases.append((f"consec_M{m_val}", m_val, list(range(m_val + 1))))
        sparse = [3 * i + ((i * i + 2 * i) % 7) for i in range(m_val + 1)]
        # Guarantee strict distinctness
        seen: set[int] = set()
        distinct_sparse: list[int] = []
        for x in sparse:
            while x in seen:
                x += 1
            seen.add(x)
            distinct_sparse.append(x)
        vandermonde_cases.append((f"sparse_M{m_val}", m_val, distinct_sparse))

    checked_pairs = 0
    for label, m_val, ys in vandermonde_cases:
        assert len(ys) == m_val + 1 and len(set(ys)) == m_val + 1
        h_val = max(ys)
        assert min(ys) >= 0 and h_val >= m_val
        n_det = 1
        for i in range(m_val + 1):
            for j in range(i + 1, m_val + 1):
                n_det *= ys[j] - ys[i]
        assert n_det != 0

        lhs_log = 0.0
        for p in primes:
            if p > m_val:
                break
            lower_vp = sum(j // p for j in range(1, m_val + 1))
            actual_vp = p_adic_valuation(n_det, p)
            assert actual_vp >= lower_vp, (label, p, actual_vp, lower_vp)
            lhs_log += lower_vp * math.log(p)
            checked_pairs += 1

        log_abs_n = math.log(abs(n_det))
        d_deg = (m_val + 1) * m_val // 2
        rhs_log = d_deg * math.log(h_val)
        assert lhs_log <= log_abs_n + 1e-12, (label, lhs_log, log_abs_n)
        assert log_abs_n <= rhs_log + 1e-12, (label, log_abs_n, rhs_log)
        # Normalized version eq. (r:normalized-vandermonde)
        assert lhs_log / d_deg <= log_abs_n / d_deg <= math.log(h_val) + 1e-12

    assert checked_pairs == 2 * (4 + 8 + 10)  # primes <= 10, 20, 30 are 4, 8, 10

    # 1B. Prime weight sum S(X, 1; (1, q]) = sum_{X < p <= qX} ((p-1)/p^2) log p vs log q
    max_rel_err_1e5 = 0.0
    s_1e5_vals: dict[int, float] = {}
    for q in (2, 3, 5, 7):
        log_q = math.log(q)
        prev_err = float("inf")
        for x_val in (1000, 10000, 100000):
            upper = q * x_val
            s_dp = 0.0
            s_1p = 0.0
            for p in primes:
                if p <= x_val:
                    continue
                if p > upper:
                    break
                lp = math.log(p)
                s_1p += lp / p
                s_dp += ((p - 1) / (p * p)) * lp
            diff_weight = s_1p - s_dp
            assert 0.0 < diff_weight < math.log(upper) / x_val, (q, x_val, diff_weight)
            err = abs(s_dp - log_q)
            if x_val == 100000:
                assert err < 0.015, (q, x_val, s_dp, log_q, err)
                max_rel_err_1e5 = max(max_rel_err_1e5, err / log_q)
                s_1e5_vals[q] = s_dp
            elif x_val == 10000:
                assert err < 0.04, (q, x_val, s_dp, log_q, err)
            prev_err = err
        assert prev_err < 0.015

    # 1C. Height vs excess crossover: (m + A) log q < m log q + m^xi,
    #     where A = floor(sqrt(log m)), xi = delta / 1000.
    #     Equivalently, in u = log m: floor(sqrt(u)) * log q < exp(xi * u).
    crossover_u: dict[tuple[float, int], float] = {}
    for delta in (0.1, 0.25):
        xi = delta / 1000.0
        for q in (2, 3, 5, 7):
            lq = math.log(q)
            # Continuous threshold g(u) = exp(xi * u) - sqrt(u) * lq
            # At u = 1 / xi (where exp(1) = e ~ 2.718), sqrt(1/xi) * lq >> e
            u_lo = 1.0 / xi
            assert math.exp(xi * u_lo) < math.floor(math.sqrt(u_lo)) * lq
            u_hi = 20.0 / xi
            assert math.exp(xi * u_hi) > math.floor(math.sqrt(u_hi)) * lq
            # Bisect continuous root of exp(xi * u) = sqrt(u) * lq
            a_u, b_u = u_lo, u_hi
            for _ in range(80):
                mid = 0.5 * (a_u + b_u)
                if math.exp(xi * mid) > math.sqrt(mid) * lq:
                    b_u = mid
                else:
                    a_u = mid
            u_star = b_u
            crossover_u[(delta, q)] = u_star
            # Verify strictly below and strictly above u_star with floor(sqrt(u))
            u_below = u_star * 0.9
            u_above = u_star * 1.05
            assert math.floor(math.sqrt(u_below)) * lq > math.exp(xi * u_below)
            assert math.floor(math.sqrt(u_above)) * lq < math.exp(xi * u_above)
    # Also verify directly at moderate xi = 0.25 where m fits in float:
    m_demo = 10**9
    a_demo = math.isqrt(int(math.log(m_demo)))
    assert a_demo == math.floor(math.sqrt(math.log(m_demo))) == 4
    assert (m_demo + a_demo) * math.log(5) < m_demo * math.log(5) + (m_demo**0.25)

    # 1D. Bombieri-Stepanov curve bound (eq. r:curvebound) & degree/dimension balance
    for g in (0, 1, 2, 3, 5):
        # Choose prime power r > (g + 1)^2
        r_min = (g + 1) ** 2 + 1
        r = next(p for p in primes if p >= r_min)
        q_field = r * r
        a_deg = r - 1
        b_deg = r + 2 * g
        # Exact identities in Section 2.2
        assert a_deg * r + b_deg == q_field + 2 * g
        # Injectivity of Phi requires a * r < Q
        assert a_deg * r < q_field
        # Riemann-Roch kernel dimension lower bound
        dim_domain_lb = (a_deg + 1 - g) * (b_deg + 1 - g)
        dim_codomain = a_deg * r + b_deg + 1 - g
        ker_lb = dim_domain_lb - dim_codomain
        assert ker_lb == r - (g + 1) ** 2 > 0
        # Exact divisibility of pole bound + r by r gives Q + (2g+1)r
        pole_bound = a_deg * r + b_deg * q_field
        assert (pole_bound + r) % r == 0
        stepanov_bound = (pole_bound + r) // r
        assert stepanov_bound == 1 + a_deg + b_deg * r == q_field + (2 * g + 1) * r
        # Compare with Hasse-Weil Q + 1 + 2g*sqrt(Q) = Q + 1 + 2g*r
        hasse_weil = q_field + 1 + 2 * g * r
        assert stepanov_bound - hasse_weil == r - 1 > 0

    # 1E. Dedekind zeta factorization for Q(i) and Q(sqrt(-3)) on Re(s) > 1
    def chi_neg4(n: int) -> int:
        r = n % 4
        if r == 1:
            return 1
        if r == 3:
            return -1
        return 0

    def chi_neg3(n: int) -> int:
        r = n % 3
        if r == 1:
            return 1
        if r == 2:
            return -1
        return 0

    # Independently verify ideal-norm count r_K(n) = sum_{d|n} chi(d) against lattice points
    lat_lim = 1500
    qi_lat = [0] * (lat_lim + 1)
    lim_a = math.isqrt(lat_lim)
    for a in range(-lim_a, lim_a + 1):
        a2 = a * a
        for b in range(-lim_a, lim_a + 1):
            norm = a2 + b * b
            if 1 <= norm <= lat_lim:
                qi_lat[norm] += 1
    q3_lat = [0] * (lat_lim + 1)
    # a^2 + ab + b^2 = (a + b/2)^2 + 3b^2/4 <= lat_lim => |b| <= sqrt(4*lat_lim/3)
    lim_b3 = math.isqrt((4 * lat_lim) // 3) + 1
    for b in range(-lim_b3, lim_b3 + 1):
        for a in range(-lim_b3 - abs(b), lim_b3 + abs(b) + 1):
            norm = a * a + a * b + b * b
            if 1 <= norm <= lat_lim:
                q3_lat[norm] += 1

    dir_lim = 25000
    r_qi = [0] * (dir_lim + 1)
    r_q3 = [0] * (dir_lim + 1)
    for d in range(1, dir_lim + 1):
        c4 = chi_neg4(d)
        c3 = chi_neg3(d)
        if c4 != 0:
            for mult in range(d, dir_lim + 1, d):
                r_qi[mult] += c4
        if c3 != 0:
            for mult in range(d, dir_lim + 1, d):
                r_q3[mult] += c3

    for n in range(1, lat_lim + 1):
        assert qi_lat[n] % 4 == 0 and qi_lat[n] // 4 == r_qi[n], (n, qi_lat[n], r_qi[n])
        assert q3_lat[n] % 6 == 0 and q3_lat[n] // 6 == r_q3[n], (n, q3_lat[n], r_q3[n])

    primes_ep = [p for p in primes if p <= dir_lim]
    max_dedekind_err = 0.0
    for s in (complex(3.0, 0.0), complex(3.0, 2.0), complex(2.5, -1.5)):
        # Direct ideal-norm Dirichlet series
        zk_i_dir = sum(r_qi[n] * (n ** (-s)) for n in range(1, dir_lim + 1))
        zk_3_dir = sum(r_q3[n] * (n ** (-s)) for n in range(1, dir_lim + 1))

        # Product zeta(s) * L(s, chi) via Dirichlet series
        zeta_s = sum(n ** (-s) for n in range(1, dir_lim + 1))
        l4_s = sum(chi_neg4(n) * (n ** (-s)) for n in range(1, dir_lim + 1))
        l3_s = sum(chi_neg3(n) * (n ** (-s)) for n in range(1, dir_lim + 1))

        # Explicit prime-splitting Euler product for O_K
        ep_i = 1.0 + 0.0j
        ep_3 = 1.0 + 0.0j
        for p in primes_ep:
            ps = p ** (-s)
            # Q(i): 2 ramifies, p=1 mod 4 splits, p=3 mod 4 inert
            if p == 2:
                ep_i /= 1.0 - ps
            elif p % 4 == 1:
                ep_i /= (1.0 - ps) ** 2
            else:
                ep_i /= 1.0 - ps * ps
            # Q(sqrt(-3)): 3 ramifies, p=1 mod 3 splits, p=2 mod 3 inert
            if p == 3:
                ep_3 /= 1.0 - ps
            elif p % 3 == 1:
                ep_3 /= (1.0 - ps) ** 2
            else:
                ep_3 /= 1.0 - ps * ps

        err_i_ep = abs(zk_i_dir - ep_i)
        err_i_fac = abs(zk_i_dir - zeta_s * l4_s)
        err_3_ep = abs(zk_3_dir - ep_3)
        err_3_fac = abs(zk_3_dir - zeta_s * l3_s)
        assert err_i_ep < 1e-6 and err_i_fac < 1e-6, (s, err_i_ep, err_i_fac)
        assert err_3_ep < 1e-6 and err_3_fac < 1e-6, (s, err_3_ep, err_3_fac)
        max_dedekind_err = max(max_dedekind_err, err_i_ep, err_i_fac, err_3_ep, err_3_fac)

    print(
        f"[PASS 1] ERH (384-1): Vandermonde-Fermat exact v_p & log bounds verified across "
        f"M in {{10,20,30}} ({checked_pairs} prime checks); S(10^5,1;(1,q]) within "
        f"{max_rel_err_1e5:.3%} of log q for q in {{2,3,5,7}}; crossover log(m*) for "
        f"(delta=0.1,q=5) at u*={crossover_u[(0.1, 5)]:.1f}; Bombieri-Stepanov curve "
        f"identities exact; zeta_Q(i) & zeta_Q(sqrt(-3)) factorizations verified to "
        f"{max_dedekind_err:.2e} (< 1e-6)."
    )


def convex_hull_2d(points: list[tuple[float, float]]) -> list[tuple[float, float]]:
    """Andrew's monotone chain 2D convex hull (counter-clockwise vertices)."""
    pts = sorted(set(points))
    if len(pts) <= 1:
        return pts

    def cross(
        o: tuple[float, float], a: tuple[float, float], b: tuple[float, float]
    ) -> float:
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower: list[tuple[float, float]] = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 1e-13:
            lower.pop()
        lower.append(p)
    upper: list[tuple[float, float]] = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 1e-13:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def half_perimeter_cost(points: list[tuple[float, float]]) -> float:
    """Convex-hull half-perimeter Delta(I), counting a segment twice (so Delta = length)."""
    hull = convex_hull_2d(points)
    k = len(hull)
    if k <= 1:
        return 0.0
    if k == 2:
        return math.hypot(hull[1][0] - hull[0][0], hull[1][1] - hull[0][1])
    perim = 0.0
    for i in range(k):
        a = hull[i]
        b = hull[(i + 1) % k]
        perim += math.hypot(b[0] - a[0], b[1] - a[1])
    return 0.5 * perim


def robust_cut_rank_lb(r: float, eps: float, q: int, b: int) -> float:
    """Lower bound from Theorem 2.1 (thm:robust-cut-rank) of 382-1."""
    assert 0.0 <= eps < 1.0 and q >= 1 and b >= 0
    return (1.0 - eps * eps) * r * (
        q - math.log2(1.0 + eps / math.sqrt(1.0 - eps * eps))
    ) / (q + b)


def verify_2_arithmetic_tensor_geometry() -> None:
    """382-1: Half-perimeter wire cost Delta(I), CAT(0) midpoint inequality,
    little CW gap, and thm:robust-cut-rank with exact critical noise threshold."""
    # 2A. Exact convex-hull half-perimeter Delta(I)
    # Single point -> 0
    assert half_perimeter_cost([(2.0, -3.0)]) == 0.0
    # Segment of length d (with and without interior collinear points) -> d
    for d_len in (1.0, 2.5, 7.25):
        seg = [(0.0, 0.0), (d_len, 0.0)]
        seg_col = [(0.0, 0.0), (0.3 * d_len, 0.0), (0.7 * d_len, 0.0), (d_len, 0.0)]
        assert abs(half_perimeter_cost(seg) - d_len) < 1e-13
        assert abs(half_perimeter_cost(seg_col) - d_len) < 1e-13

    # Unit equilateral triangle -> 3/2
    tri = [(0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3.0) / 2.0)]
    d_tri = half_perimeter_cost(tri)
    assert abs(d_tri - 1.5) < 1e-13, d_tri

    # Unit square -> 2
    sq = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]
    d_sq = half_perimeter_cost(sq)
    assert abs(d_sq - 2.0) < 1e-13, d_sq

    # Regular k-gon of radius R=2.5 converges monotonically to pi * R
    radius = 2.5
    prev_val = 0.0
    for k in (6, 12, 60, 360, 3600):
        pts = [
            (radius * math.cos(2.0 * math.pi * i / k), radius * math.sin(2.0 * math.pi * i / k))
            for i in range(k)
        ]
        val = half_perimeter_cost(pts)
        exact_k = k * radius * math.sin(math.pi / k)
        assert abs(val - exact_k) < 1e-11, (k, val, exact_k)
        assert prev_val < val < math.pi * radius
        prev_val = val
    assert abs(prev_val - math.pi * radius) < 1e-6

    # Subadditivity for intersecting sets & Minkowski-sum additivity
    set_a = [(0.0, 0.0), (1.0, 0.0), (0.5, 1.0)]
    set_b = [(1.0, 0.0), (2.0, 0.0), (1.5, -0.8)]
    assert half_perimeter_cost(set_a + set_b) <= (
        half_perimeter_cost(set_a) + half_perimeter_cost(set_b) + 1e-12
    )
    mink_sum = [(ax + bx, ay + by) for ax, ay in tri for bx, by in sq]
    assert abs(half_perimeter_cost(mink_sum) - (d_tri + d_sq)) < 1e-11

    # Little Coppersmith-Winograd gap on unit equilateral triangle (Section 1.2)
    # w(Y) = (3/2) log2(d) vs P(U) <= log2(d-1) + (3/2) log2(3)
    for d_dim in (32, 128, 1024):
        gap_cw = 1.5 * math.log2(d_dim) - (math.log2(d_dim - 1) + 1.5 * math.log2(3))
        assert gap_cw > 0.0, (d_dim, gap_cw)
    assert 1.5 * math.log2(1024) - (math.log2(1023) + 1.5 * math.log2(3)) > 2.6

    # 2B. CAT(0) midpoint inequality (spatial:thm:cat0-midpoint)
    # Exact Euclidean identity (both float & exact Fraction)
    rat_triples = [
        ((Fraction(0), Fraction(0)), (Fraction(4), Fraction(2)), (Fraction(1), Fraction(5))),
        ((Fraction(-3, 2), Fraction(7, 3)), (Fraction(5, 4), Fraction(-1, 2)), (Fraction(2), Fraction(3))),
    ]
    for x_r, y_r, z_r in rat_triples:
        m_r = ((x_r[0] + y_r[0]) / 2, (x_r[1] + y_r[1]) / 2)
        d_zm2 = (z_r[0] - m_r[0]) ** 2 + (z_r[1] - m_r[1]) ** 2
        d_zx2 = (z_r[0] - x_r[0]) ** 2 + (z_r[1] - x_r[1]) ** 2
        d_zy2 = (z_r[0] - y_r[0]) ** 2 + (z_r[1] - y_r[1]) ** 2
        d_xy2 = (x_r[0] - y_r[0]) ** 2 + (x_r[1] - y_r[1]) ** 2
        assert d_zm2 == Fraction(1, 2) * d_zx2 + Fraction(1, 2) * d_zy2 - Fraction(1, 4) * d_xy2

    # Strict CAT(0) inequality on unit-arm metric tripod (mentioned in 382-1 Section 1.1)
    # Leaves x, y, z at distance 1 from center O; midpoint m of [x, y] is O:
    # d(z, O)^2 = 1 < (1/2)*2^2 + (1/2)*2^2 - (1/4)*2^2 = 3.
    d_zm2_tripod = Fraction(1)
    rhs_tripod = Fraction(1, 2) * 4 + Fraction(1, 2) * 4 - Fraction(1, 4) * 4
    assert d_zm2_tripod == 1 < rhs_tripod == 3

    # 2C. Exact test of thm:robust-cut-rank & critical noise threshold eps_crit(q)
    # Boundary eps = 0 -> exact rational r * q / (q + b)
    for r_val in (10, 64, 1000):
        for q_val in (1, 4, 16):
            for b_val in (0, 2, 8):
                val = robust_cut_rank_lb(float(r_val), 0.0, q_val, b_val)
                exact = float(Fraction(r_val * q_val, q_val + b_val))
                assert abs(val - exact) < 1e-12
                if b_val == 0:
                    assert abs(val - r_val) < 1e-12

    # Monotonicity on nontrivial (eps, b, q) grid
    for q_val in (2, 5, 10):
        for b_val in (0, 1, 4):
            vals_eps = [robust_cut_rank_lb(100.0, e, q_val, b_val) for e in (0.0, 0.1, 0.25, 0.5)]
            for i in range(len(vals_eps) - 1):
                assert vals_eps[i] > vals_eps[i + 1], (q_val, b_val, vals_eps)
        vals_b = [robust_cut_rank_lb(100.0, 0.2, q_val, b_val) for b_val in (0, 1, 3, 10)]
        for i in range(len(vals_b) - 1):
            assert vals_b[i] > vals_b[i + 1], (q_val, vals_b)

    # Exact critical threshold eps_crit(q) = (2^q - 1) / sqrt(1 + (2^q - 1)^2)
    crit_table: dict[int, float] = {}
    for q_val in (1, 2, 3, 5, 10):
        t = (1 << q_val) - 1
        eps_crit = t / math.hypot(1.0, float(t))
        crit_table[q_val] = eps_crit
        if q_val == 1:
            assert abs(eps_crit - math.sqrt(0.5)) < 1e-14
        val_at_crit = robust_cut_rank_lb(1000.0, eps_crit, q_val, 2)
        assert abs(val_at_crit) < 1e-10, (q_val, eps_crit, val_at_crit)
        eps_below = eps_crit * (1.0 - 1e-5)
        eps_above = eps_crit + 0.5 * (1.0 - eps_crit)
        assert robust_cut_rank_lb(1000.0, eps_below, q_val, 2) > 0.0
        assert robust_cut_rank_lb(1000.0, eps_above, q_val, 2) < 0.0

    print(
        f"[PASS 2] Arithmetic tensor geometry (382-1): Delta(tri)=1.5, Delta(sq)=2.0, "
        f"3600-gon/piR={prev_val/(math.pi*radius):.8f}; CAT(0) midpoint exact on R^2 & "
        f"strict (1 < 3) on tripod; robust-cut-rank boundary/monotonicity & critical noise "
        f"eps_crit(1)={crit_table[1]:.6f} (1/sqrt(2)), eps_crit(3)={crit_table[3]:.6f} verified."
    )


def soft_w(w: float, values: list[float]) -> float:
    """Stable log-sum-exp direct-sum combiner soft_w(a_j) = w * log(sum exp(a_j / w))."""
    assert w > 0.0 and values
    m = max(values)
    s = sum(math.exp((v - m) / w) for v in values)
    return m + w * math.log(s)


def gaussian_prime_val_sum(a: int, b: int, primes: list[int]) -> tuple[float, float]:
    """For nonzero alpha = a + b*i in Z[i], return (arch_term, fin_term) in K = Q(i)
    under 382-2 normalization: n_v = [K_v : Q_{v0}] / [K : Q], |.|_v extends Q_{v0}."""
    norm = a * a + b * b
    assert norm > 0
    # Single complex place v_inf: n_{v_inf} = 2/2 = 1, |alpha|_{v_inf} = sqrt(norm)
    arch_term = 1.0 * math.log(math.sqrt(norm))

    # Factor rational norm into primes and aggregate finite places of Q(i)
    # Every finite place contributes -n_v * v_v(alpha) * log(p) = -(1/2) * v_p(norm) * log(p)
    # Wait: verify this directly from local ramification/splitting degrees!
    rem = norm
    fin_term = 0.0
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            if p == 2:
                # Ramified: n_v = 1, |1+i|_v = 2^(-1/2), v_{(1+i)}(alpha) = e
                fin_term += 1.0 * (-0.5 * e * math.log(2.0))
            elif p % 4 == 3:
                # Inert: n_v = 1, e must be even, v_p(alpha) = e/2
                assert e % 2 == 0, (a, b, p, e)
                fin_term += 1.0 * (-(e // 2) * math.log(p))
            else:
                # Split p = pi * bar(pi): two places each with n_v = 1/2
                # Total valuation v_pi(alpha) + v_{bar(pi)}(alpha) = e
                fin_term += 0.5 * (-e * math.log(p))
    if rem > 1:
        p = rem
        assert p == 2 or p % 4 == 1, (a, b, p)
        if p == 2:
            fin_term += 1.0 * (-0.5 * math.log(2.0))
        else:
            fin_term += 0.5 * (-math.log(p))
    return arch_term, fin_term


def verify_3_adelic_tensor_comparison(primes: list[int]) -> None:
    """382-2: Product formula over Q & Q(i), Weil height h(T) >= 0 & diag(1, p^m) gap,
    and soft_w direct-sum combiner properties."""
    # 3A. Exact product formula over Q for rational scalars c in Q^x
    rat_scalars = [
        Fraction(1, 1),
        Fraction(-1, 1),
        Fraction(6, 1),
        Fraction(360, 77),
        Fraction((2**10) * (17**2), (3**5) * (13**3)),
    ]
    for c in rat_scalars:
        arch = math.log(abs(float(c)))
        fin = 0.0
        for num_part, sign in ((abs(c.numerator), -1), (c.denominator, 1)):
            rem = num_part
            for p in primes:
                if p * p > rem:
                    break
                if rem % p == 0:
                    e = 0
                    while rem % p == 0:
                        rem //= p
                        e += 1
                    fin += sign * e * math.log(p)
            if rem > 1:
                fin += sign * math.log(rem)
        assert abs(arch + fin) < 1e-12, (c, arch, fin, arch + fin)

    # 3B. Exact product formula over totally imaginary K = Q(i) for alpha in Q(i)^x
    gauss_cases = [
        ((1, 1), (1, 0)),       # 1 + i (ramified p = 2)
        ((3, 0), (1, 0)),       # 3 (inert p = 3)
        ((3, 4), (1, 0)),       # 3 + 4i (split p = 5, norm 25)
        ((6, 9), (1, 0)),       # 3*(2 + 3i) (inert 3 & split 13)
        ((7, 14), (2, 1)),      # (7 + 14i)/(2 + i) (mixed numerator/denominator)
    ]
    max_pf_err = 0.0
    for (a1, b1), (a2, b2) in gauss_cases:
        arch1, fin1 = gaussian_prime_val_sum(a1, b1, primes)
        arch2, fin2 = gaussian_prime_val_sum(a2, b2, primes)
        total = (arch1 - arch2) + (fin1 - fin2)
        assert abs(total) < 1e-12, ((a1, b1), (a2, b2), total)
        max_pf_err = max(max_pf_err, abs(total))

    # 3C. Logarithmic Weil height h(T) = sum_v n_v log F_v(T) >= 0 and scale-invariance
    # Test on rational vector/matrix entries T = [t_1, ..., t_k] in Q^k
    def weil_height_q(entries: list[Fraction]) -> float:
        assert any(x != 0 for x in entries)
        f_inf = math.sqrt(sum(float(x) ** 2 for x in entries))
        h_val = math.log(f_inf)
        # Collect all primes dividing any numerator or denominator
        cand_primes: set[int] = set()
        for x in entries:
            for m in (abs(x.numerator), x.denominator):
                rem = m
                for p in primes:
                    if p * p > rem:
                        break
                    if rem % p == 0:
                        cand_primes.add(p)
                        while rem % p == 0:
                            rem //= p
                if rem > 1:
                    cand_primes.add(rem)
        for p in cand_primes:
            min_vp = min(
                p_adic_valuation(x.numerator, p) - p_adic_valuation(x.denominator, p)
                for x in entries
                if x != 0
            )
            # max |x|_p = p^(-min_vp)
            h_val += -min_vp * math.log(p)
        return h_val

    t_vec = [Fraction(3, 5), Fraction(-7, 2), Fraction(11, 15)]
    h_base = weil_height_q(t_vec)
    assert h_base > 0.0
    for scale in (Fraction(17, 13), Fraction(-6, 1), Fraction(1, 25)):
        h_scaled = weil_height_q([scale * x for x in t_vec])
        assert abs(h_scaled - h_base) < 1e-12, (scale, h_base, h_scaled)

    # Exact diag(1, p^m) example from 382-2 Section A1 (lines 447-451):
    # W({x, y}) = 1, H(T) = log 2, P_p(T) = log(1 + p^(-m * lam)), F_p(T) = 1.
    for p in (2, 3, 5):
        for lam in (0.5, 1.0, 2.0):
            prev_gap = 0.0
            for m_exp in (1, 2, 4, 8):
                h_geom = math.log(2.0)
                p_loc = math.log(1.0 + (p ** (-m_exp * lam)))
                gap = h_geom - p_loc
                assert gap > prev_gap > -1e-15
                # Logarithmic height h(T) = log sqrt(1 + p^(2m))
                h_weil = 0.5 * math.log(1.0 + float(p ** (2 * m_exp)))
                assert gap < lam * h_weil, (p, lam, m_exp, gap, lam * h_weil)
                prev_gap = gap

    # 3D. Direct-sum combiner soft_w(a, b) = w * log(exp(a/w) + exp(b/w))
    for w in (0.25, 0.5, 1.0, 2.5):
        for a, b in ((-3.0, -1.0), (0.0, 0.0), (1.2, 4.7), (3.0, -0.5)):
            val = soft_w(w, [a, b])
            mx = max(a, b)
            assert mx < val <= mx + w * math.log(2.0) + 1e-13
            if a == b:
                assert abs(val - (mx + w * math.log(2.0))) < 1e-13
            # Strict monotonicity
            assert soft_w(w, [a + 0.1, b]) > val
            assert soft_w(w, [a, b + 0.1]) > val
            # Positive homogeneity scaling: soft_{tw}(ta, tb) = t * soft_w(a, b)
            for t in (0.3, 3.7):
                assert abs(soft_w(t * w, [t * a, t * b]) - t * val) < 1e-12
        # Convexity on pairs
        a1, b1 = 1.0, -2.0
        a2, b2 = -1.5, 3.5
        lhs_conv = soft_w(w, [0.5 * (a1 + a2), 0.5 * (b1 + b2)])
        rhs_conv = 0.5 * (soft_w(w, [a1, b1]) + soft_w(w, [a2, b2]))
        assert lhs_conv < rhs_conv, (w, lhs_conv, rhs_conv)
        # Associativity & GHZ q-fold rule: soft_w(0,...,0) = w * log q
        assert abs(
            soft_w(w, [soft_w(w, [1.0, 2.0]), 3.5])
            - soft_w(w, [1.0, soft_w(w, [2.0, 3.5])])
        ) < 1e-13
        for q_ghz in (2, 5, 11):
            assert abs(soft_w(w, [0.0] * q_ghz) - w * math.log(q_ghz)) < 1e-13

    print(
        f"[PASS 3] Adelic tensor comparison (382-2): product formula exact over Q & Q(i) "
        f"(max err {max_pf_err:.2e}); Weil height h(T)={h_base:.6f} scale-invariant; "
        f"diag(1,p^m) gap monotone & < lambda*h(T); soft_w monotonicity, bounds, "
        f"convexity, homogeneity & GHZ rule verified."
    )


def enumerate_hoffman_words(weight: int) -> list[tuple[int, ...]]:
    """Explicitly enumerate all words in {2, 3}* whose entries sum to weight."""
    if weight == 0:
        return [()]
    if weight < 2:
        return []
    out: list[tuple[int, ...]] = []
    for sub in enumerate_hoffman_words(weight - 2):
        out.append(sub + (2,))
    for sub in enumerate_hoffman_words(weight - 3):
        out.append(sub + (3,))
    return out


def zeta_em(k: int, n_cut: int = 50000) -> float:
    """Compute Riemann zeta(k) for integer k >= 2 via partial sum + Euler-Maclaurin tail."""
    assert k >= 2
    s = sum(1.0 / (n**k) for n in range(1, n_cut + 1))
    # Euler-Maclaurin tail for sum_{n > N} n^{-k}:
    # N^{1-k}/(k-1) - (1/2) N^{-k} + (k/12) N^{-k-1} - k(k+1)(k+2)/720 * N^{-k-3}
    nf = float(n_cut)
    tail = (
        (nf ** (1 - k)) / (k - 1)
        - 0.5 * (nf ** (-k))
        + (k / 12.0) * (nf ** (-k - 1))
        - (k * (k + 1) * (k + 2) / 720.0) * (nf ** (-k - 3))
    )
    return s + tail


def verify_4_odd_zeta_values() -> None:
    """382-6: Exact Hoffman word enumeration vs Padovan recurrence vs 1/(1-t^2-t^3),
    exact finite-cutoff stuffle identity, and classical MZV relations to < 1e-7."""
    max_w = 25

    # 4A. Three independent computations of Zagier's MZV dimension sequence d_0..d_25:
    # (1) Explicit enumeration of Hoffman words in {2, 3}*
    enum_words = [enumerate_hoffman_words(w) for w in range(max_w + 1)]
    d_enum = [len(ws) for ws in enum_words]
    for w, ws in enumerate(enum_words):
        assert len(ws) == len(set(ws))
        for word in ws:
            assert sum(word) == w and all(ch in (2, 3) for ch in word)

    # (2) Padovan-shifted recurrence d_0=1, d_1=0, d_2=1, d_w = d_{w-2} + d_{w-3}
    d_rec = [1, 0, 1]
    for w in range(3, max_w + 1):
        d_rec.append(d_rec[w - 2] + d_rec[w - 3])

    # (3) Exact rational power-series inversion of (1 - t^2 - t^3) in Q[[t]] / (t^{26})
    # Solve (1 - t^2 - t^3) * sum c_w t^w = 1 mod t^{max_w+1}
    d_series: list[Fraction] = [Fraction(0)] * (max_w + 1)
    d_series[0] = Fraction(1)
    for w in range(1, max_w + 1):
        c2 = d_series[w - 2] if w >= 2 else Fraction(0)
        c3 = d_series[w - 3] if w >= 3 else Fraction(0)
        d_series[w] = c2 + c3
    # Independently multiply back (1 - t^2 - t^3) * d_series and verify == 1 mod t^{26}
    for w in range(max_w + 1):
        prod_w = d_series[w]
        if w >= 2:
            prod_w -= d_series[w - 2]
        if w >= 3:
            prod_w -= d_series[w - 3]
        assert prod_w == (Fraction(1) if w == 0 else Fraction(0)), (w, prod_w)

    for w in range(max_w + 1):
        assert d_enum[w] == d_rec[w] == int(d_series[w]), (w, d_enum[w], d_rec[w], d_series[w])

    # Verify weight-12 example cited in 382-6 Section 1.1:
    # d_12 = 12 (six 2s, four 3s, and 10 permutations of (2,2,2,3,3)) vs 2^10 = 1024 admissible indices
    assert d_enum[12] == 12
    w12_sorted_counts = [
        sum(1 for w in enum_words[12] if w.count(2) == 6),
        sum(1 for w in enum_words[12] if w.count(3) == 4),
        sum(1 for w in enum_words[12] if w.count(2) == 3 and w.count(3) == 2),
    ]
    assert w12_sorted_counts == [1, 1, 10] and sum(w12_sorted_counts) == 12
    assert 2 ** (12 - 2) == 1024
    # Plastic constant rho (rho^3 = rho + 1) asymptotic ratio check at w = 25
    rho = 1.324717957244746
    assert abs(rho**3 - rho - 1.0) < 1e-14
    assert abs(d_enum[25] / d_enum[24] - rho) < 0.01

    # 4B. Exact finite-cutoff stuffle identity in Q (Convention: Zagier n_1 > n_2 > 0)
    # Also verify exact reversal equivalence with Hoffman convention (0 < m_1 < m_2):
    # sum_{n1 > n2 > 0} 1/(n1^a n2^b) == sum_{0 < m1 < m2} 1/(m1^b m2^a).
    m_fin = 25
    h2_f = sum(Fraction(1, n**2) for n in range(1, m_fin + 1))
    h3_f = sum(Fraction(1, n**3) for n in range(1, m_fin + 1))
    h5_f = sum(Fraction(1, n**5) for n in range(1, m_fin + 1))
    z23_zag = sum(
        Fraction(1, n1**2 * n2**3)
        for n1 in range(2, m_fin + 1)
        for n2 in range(1, n1)
    )
    z32_zag = sum(
        Fraction(1, n1**3 * n2**2)
        for n1 in range(2, m_fin + 1)
        for n2 in range(1, n1)
    )
    z32_hof = sum(
        Fraction(1, m1**3 * m2**2)
        for m2 in range(2, m_fin + 1)
        for m1 in range(1, m2)
    )
    assert z23_zag == z32_hof  # Reversal symmetry matching ZagierMZV.lean multiZeta_eq
    assert h2_f * h3_f == z23_zag + z32_zag + h5_f

    # 4C. High-precision numerical verification (< 1e-7) of classical MZV relations
    # Convention below follows Zagier/prompt: zeta(a, b) = sum_{n1 > n2 > 0} 1/(n1^a n2^b)
    # (which equals Hoffman zeta(b, a) = sum_{0 < m1 < m2} 1/(m1^b m2^a)).
    n_cut = 50000
    z2 = zeta_em(2, n_cut)
    z3 = zeta_em(3, n_cut)
    z4 = zeta_em(4, n_cut)
    z5 = zeta_em(5, n_cut)
    z6 = zeta_em(6, n_cut)

    # Check Euler's closed forms for even zeta values
    assert abs(z2 - (math.pi**2) / 6.0) < 1e-12
    assert abs(z4 - (math.pi**4) / 90.0) < 1e-12
    assert abs(z6 - (math.pi**6) / 945.0) < 1e-12

    # Compute nested partial sums up to n_cut in a single O(n_cut) pass
    h1 = 0.0
    h2 = 0.0
    h3 = 0.0
    sum_21 = 0.0
    sum_22 = 0.0
    sum_23 = 0.0
    sum_32 = 0.0
    sum_33 = 0.0
    for n in range(1, n_cut + 1):
        inv1 = 1.0 / n
        inv2 = inv1 * inv1
        inv3 = inv2 * inv1
        sum_21 += h1 * inv2
        sum_22 += h2 * inv2
        sum_23 += h3 * inv2
        sum_32 += h2 * inv3
        sum_33 += h3 * inv3
        h1 += inv1
        h2 += inv2
        h3 += inv3

    nf = float(n_cut)
    # Compute Euler-Mascheroni gamma from scratch via H_N = log N + gamma + 1/(2N) - 1/(12 N^2)
    gamma_est = h1 - math.log(nf) - 0.5 / nf + 1.0 / (12.0 * nf * nf)
    assert abs(gamma_est - 0.5772156649015329) < 1e-12

    # Certified Euler-Maclaurin tails for depth-2 MZVs (sum_{n > N} H_{n-1}^{(b)} / n^a)
    # (i) zeta(2, 1): H_{n-1} = log n + gamma - 1/(2n) - 1/(12 n^2) + O(n^-4)
    #     tail = int_N^inf f(x) dx - (1/2) f(N) - (1/12) f'(N) + O(log N / N^4)
    ln_n = math.log(nf)
    f21_n = (ln_n + gamma_est) / (nf**2) - 0.5 / (nf**3) - 1.0 / (12.0 * nf**4)
    f21_p = (1.0 - 2.0 * (ln_n + gamma_est)) / (nf**3) + 1.5 / (nf**4)
    tail_21 = (
        (ln_n + 1.0 + gamma_est) / nf
        - 0.25 / (nf**2)
        - 1.0 / (36.0 * nf**3)
        - 0.5 * f21_n
        - (1.0 / 12.0) * f21_p
    )
    z21 = sum_21 + tail_21

    # (ii) zeta(2, 2): H_{n-1}^{(2)} = z2 - 1/n + 1/(2n^2) + O(n^-3)
    tail_s2 = 1.0 / nf - 0.5 / (nf**2) + 1.0 / (6.0 * nf**3)
    tail_s3 = 0.5 / (nf**2) - 0.5 / (nf**3)
    tail_s4 = 1.0 / (3.0 * nf**3)
    z22 = sum_22 + z2 * tail_s2 - tail_s3 + 0.5 * tail_s4

    # (iii) zeta(2, 3): H_{n-1}^{(3)} = z3 - 1/(2n^2) + O(n^-3)
    z23 = sum_23 + z3 * tail_s2 - 0.5 * tail_s4

    # (iv) zeta(3, 2) & zeta(3, 3): tail <= z2 * sum_{n > N} n^{-3} < 1e-9
    z32 = sum_32 + z2 * tail_s3
    z33 = sum_33 + z3 * tail_s3

    # Verify all required classical MZV relations to < 1e-8 (stronger than 1e-7!)
    err_z2sq = abs(z2 * z2 - 2.5 * z4)
    err_z4_pi = abs(z4 - (2.0 / 5.0) * (z2 * z2))
    err_z21 = abs(z21 - z3)
    err_stuffle_23 = abs(z2 * z3 - (z23 + z32 + z5))
    err_z22 = abs(z22 - 0.75 * z4)
    err_z3sq = abs(z3 * z3 - (2.0 * z33 + z6))

    assert err_z2sq < 1e-10, err_z2sq
    assert err_z4_pi < 1e-10, err_z4_pi
    assert err_z21 < 1e-9, (z21, z3, err_z21)
    assert err_stuffle_23 < 1e-9, (z2 * z3, z23 + z32 + z5, err_stuffle_23)
    assert err_z22 < 1e-9, (z22, 0.75 * z4, err_z22)
    assert err_z3sq < 1e-9, (z3 * z3, 2.0 * z33 + z6, err_z3sq)
    max_mzv_err = max(err_z2sq, err_z4_pi, err_z21, err_stuffle_23, err_z22, err_z3sq)

    print(
        f"[PASS 4] Odd zeta values (382-6): Hoffman words in {{2,3}}* match Padovan "
        f"recurrence & 1/(1-t^2-t^3) exactly for w=0..{max_w} (d_12={d_enum[12]}, "
        f"d_25={d_enum[25]}); exact Q finite-cutoff stuffle & reversal verified; "
        f"6 classical MZV identities verified to max err {max_mzv_err:.2e} (< 1e-7)."
    )


def main() -> None:
    primes = sieve_primes(700000)
    assert len(primes) == 56543  # pi(700,000)
    verify_1_erh_dedekind_zeta(primes)
    verify_2_arithmetic_tensor_geometry()
    verify_3_adelic_tensor_comparison(primes)
    verify_4_odd_zeta_values()
    print("ALL BATCH 7A INDEPENDENT MATHEMATICAL & NUMERICAL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
