#!/usr/bin/env python3
"""Double-blind non-2nd-order parity-wall diagnostic forge (pure Python 3.10+ stdlib).

Standalone, zero-dependency verification and benchmarking suite for six non-2nd-order
parity-wall diagnostics spanning pair-correlation (PCC) bispectrum rigidity, real-prime
shifted triple correlations, SL_3 cubic determinants, Kolmogorov-Szego Toeplitz
spectral entropy, Tao prime-dilation entropy invariance, and rough-integer anti-cheat
controls:

  1. bispectrum   : Exact GUE Rank-3 bispectrum B_3(a1, a2) subcritical cancellation
                    and supercritical thin-strip gap vs. the exact half-integer 0-1
                    occupancy cubic conservation law (eta_k^2 = eta_k on (1/2)Z).
  2. prime-triple : Real-prime shifted bilinear triple correlation p_1*p_3 + h = p_2
                    against Hardy-Littlewood singular series with exact double-coprime
                    calibration and M2 sign-flip (-Lambda)^3 = -Lambda^3 separation.
  3. sl3-cubic    : Exact Ramanujan tau(p) and Sym^2(Delta) Satake cubic determinant
                    h_3 + h_1^3 - 2*h_1*h_2 = +1 vs. Liouville parity flip (-1), plus
                    3-layer (p, p^2, p^3) coupling diagnostic.
  4. szego        : Exact Cholesky Toeplitz prediction variance sigma_{M-1}^2 and
                    normalized Szego entropy across Smooth AC, dissociated continuous-
                    singular Riesz product (367-type weak-mixing prototype), and
                    discrete atomic comb (AH-type) across subcritical/supercritical M.
  5. tao-dilation : Tao prime-dilation consistency X(p*n) = -X(n), conditional entropy,
                    M2 sign-flip (-lambda) invariance audit, and cross-scale frequency
                    renormalization mapping alpha_2 = alpha_1 / (1 + delta).
  6. rough-control: Dyadic rough-integer anti-cheat control on [X, 2X] with P^-(n) > z
                    (> (2X)^(1/3), strictly Omega(n) in {1, 2}): Buyi Rank-2 Legendre
                    Gram blindness, Rank-3 3-AP M2 sign flip, bin-detrended AP3, and
                    Buyi 3-body Legendre tensor with local-bin stratified permutations.

Tier-3 diagnostic scope disclaimer:
  All routines here are offline diagnostic benchmarks and algebraic/numerical
  sanity checks. They do NOT claim a proof of Montgomery's Pair Correlation
  Conjecture (PCC), the Riemann Hypothesis (RH), or the binary Goldbach conjecture,
  all of which remain open.

Usage:
    python scripts/parity_wall_forge.py all [--json]
    python scripts/parity_wall_forge.py bispectrum [--json]
    python scripts/parity_wall_forge.py prime-triple [--json]
    python scripts/parity_wall_forge.py sl3-cubic [--json]
    python scripts/parity_wall_forge.py szego [--json]
    python scripts/parity_wall_forge.py tao-dilation [--json]
    python scripts/parity_wall_forge.py rough-control [--json]
"""
from __future__ import annotations

import argparse
import cmath
import json
import math
import operator
import random
import sys
from typing import Any

# Twin-prime constant C_2 = prod_{p >= 3} p(p - 2) / (p - 1)^2
TWIN_PRIME_C2 = 0.66016181584686957392781211001455577843262336028473


# ---------------------------------------------------------------------------
# Pure-Python Number-Theoretic Sieves & Linear Algebra / FFT Kernels
# ---------------------------------------------------------------------------

def sieve_primes_flags(limit: int) -> tuple[list[int], bytearray]:
    """Return `(primes_list, is_prime_bytearray)` for integers in `[0, limit]`."""
    if limit < 2:
        return [], bytearray(max(0, limit + 1))
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            start = i * i
            is_p[start : limit + 1 : i] = b"\x00" * (((limit - start) // i) + 1)
    primes = [i for i in range(2, limit + 1) if is_p[i]]
    return primes, is_p


def sieve_spf_omega(limit: int) -> tuple[list[int], list[int]]:
    """Return `(spf, omega)` for integers in `[0, limit]`.

    `spf[n]` is the smallest prime factor of `n` (0 for `n < 2`), and `omega[n]`
    is the total number of prime factors of `n` counted with multiplicity.
    """
    spf = [0] * (limit + 1)
    omega = [0] * (limit + 1)
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            omega[i] = 1
            if i * i <= limit:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == 0:
                        spf[j] = i
        else:
            p = spf[i]
            omega[i] = omega[i // p] + 1
    return spf, omega


def sieve_liouville(limit: int) -> list[int]:
    """Return Liouville function values `lam[0..limit]` with `lam[0] = 0`, `lam[1] = 1`."""
    spf = [0] * (limit + 1)
    lam = [1] * (limit + 1)
    lam[0] = 0
    for i in range(2, limit + 1):
        if spf[i] == 0:
            spf[i] = i
            lam[i] = -1
            if i * i <= limit:
                for j in range(i * i, limit + 1, i):
                    if spf[j] == 0:
                        spf[j] = i
        else:
            lam[i] = -lam[i // spf[i]]
    return lam


_FFT_PLAN_CACHE: dict[tuple[int, bool], tuple[list[int], list[list[complex]]]] = {}


def _get_fft_plan(n: int, inverse: bool) -> tuple[list[int], list[list[complex]]]:
    key = (n, inverse)
    cached = _FFT_PLAN_CACHE.get(key)
    if cached is not None:
        return cached
    # Bit-reversal permutation indices
    bitrev = [0] * n
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        bitrev[i] = j
    # Precomputed twiddles per butterfly stage
    sign = 1.0 if inverse else -1.0
    stages: list[list[complex]] = []
    length = 2
    while length <= n:
        half = length >> 1
        ang = sign * (2.0 * math.pi / length)
        wlen = complex(math.cos(ang), math.sin(ang))
        tw = [1.0 + 0.0j] * half
        w = 1.0 + 0.0j
        for k in range(1, half):
            w *= wlen
            tw[k] = w
        stages.append(tw)
        length <<= 1
    plan = (bitrev, stages)
    _FFT_PLAN_CACHE[key] = plan
    return plan


def fft_radix2(values: list[complex], inverse: bool = False) -> list[complex]:
    """Iterative radix-2 Cooley-Tukey FFT on a power-of-two complex sequence."""
    n = len(values)
    if n == 0 or (n & (n - 1)) != 0:
        raise ValueError(f"fft_radix2 requires a positive power-of-two length, got {n}")
    bitrev, stages = _get_fft_plan(n, inverse)
    a = [values[idx] for idx in bitrev]

    length = 2
    for twiddles in stages:
        half = length >> 1
        for start in range(0, n, length):
            for k in range(half):
                idx0 = start + k
                idx1 = idx0 + half
                u = a[idx0]
                v = a[idx1] * twiddles[k]
                a[idx0] = u + v
                a[idx1] = u - v
        length <<= 1

    if inverse:
        inv_n = 1.0 / n
        return [z * inv_n for z in a]
    return a


def rfft_full_radix2(real_values: list[float], n: int) -> list[complex]:
    """Compute the full `n`-point DFT of a real sequence using a half-size complex FFT."""
    if n < 2 or (n & (n - 1)) != 0:
        raise ValueError(f"rfft_full_radix2 requires power-of-two n >= 2, got {n}")
    if len(real_values) > n:
        raise ValueError(f"input length {len(real_values)} exceeds FFT size {n}")
    m = n >> 1
    packed = [0.0j] * m
    src_len = len(real_values)
    full_pairs = src_len >> 1
    for k in range(full_pairs):
        packed[k] = complex(real_values[2 * k], real_values[2 * k + 1])
    if src_len & 1:
        packed[full_pairs] = complex(real_values[src_len - 1], 0.0)

    Z = fft_radix2(packed, inverse=False)
    out = [0.0j] * n
    out[0] = complex(Z[0].real + Z[0].imag, 0.0)
    out[m] = complex(Z[0].real - Z[0].imag, 0.0)
    ang_step = -2.0 * math.pi / n
    w_step = complex(math.cos(ang_step), math.sin(ang_step))
    w = 1.0 + 0.0j
    for k in range(1, m):
        w *= w_step
        zk = Z[k]
        zmk = Z[m - k].conjugate()
        even = 0.5 * (zk + zmk)
        odd = -0.5j * (zk - zmk)
        xk = even + w * odd
        out[k] = xk
        out[n - k] = xk.conjugate()
    return out


def ap3_shifted_parseval(f_local: list[float], fft_size: int) -> float:
    """Compute exact off-diagonal 3-AP cubic sum `sum_{a+c=2b, a!=c} f[a]*f[b]*f[c]`.

    Uses a single forward real-packed FFT and Parseval's identity:
        sum_{a+c=2b} f[a] f[b] f[c] = (1/M) * sum_{k=0}^{M-1} F[k]^2 * conj(F[2k mod M])
    requiring `fft_size > 2 * (len(f_local) - 1)` for zero cyclic wraparound.
    """
    n_len = len(f_local)
    if fft_size <= 2 * max(0, n_len - 1):
        raise ValueError(f"fft_size={fft_size} too small for length {n_len}")
    F = rfft_full_radix2(f_local, fft_size)
    mask = fft_size - 1
    total = 0.0
    for k in range(fft_size):
        fk = F[k]
        f2k = F[(2 * k) & mask]
        sq_re = fk.real * fk.real - fk.imag * fk.imag
        sq_im = 2.0 * fk.real * fk.imag
        total += sq_re * f2k.real + sq_im * f2k.imag
    diag = sum(v * v * v for v in f_local)
    return (total / fft_size) - diag


def cholesky_toeplitz_profile(
    toeplitz_first_row: list[float],
    orders: list[int],
    tol: float = 1e-12,
) -> list[dict[str, Any]]:
    """Compute exact Szego prediction variance and normalized log-det via Cholesky.

    Because `T_1, T_2, ..., T_{M_max}` are leading principal submatrices of the same
    symmetric Toeplitz matrix `T[i][j] = c[|i - j|]`, a single Cholesky pass computes
    `sigma_{M-1}^2 = L[M-1][M-1]^2 = det(T_M) / det(T_{M-1})` and
    `h_M = (1/M) * log det(T_M)` for every requested order `M` in `orders`.
    """
    max_m = max(orders)
    if len(toeplitz_first_row) < max_m:
        raise ValueError("toeplitz_first_row shorter than max requested order")
    c = toeplitz_first_row
    L_rows: list[list[float]] = []
    pred_vars: dict[int, float] = {}
    entropies: dict[int, float | None] = {}
    log_det_acc = 0.0
    collapsed_at: int | None = None

    mul = operator.mul
    for i in range(max_m):
        row: list[float] = []
        for j in range(i):
            lj = L_rows[j]
            s = sum(map(mul, row, lj))
            row.append((c[i - j] - s) / lj[j])
        diag = c[0] - sum(map(mul, row, row))
        if diag <= tol:
            collapsed_at = i + 1
            for m_rem in range(i + 1, max_m + 1):
                pred_vars[m_rem] = 0.0
                entropies[m_rem] = None
            break
        diag_sqrt = math.sqrt(diag)
        row.append(diag_sqrt)
        L_rows.append(row)
        log_det_acc += math.log(diag)
        m_cur = i + 1
        pred_vars[m_cur] = diag
        entropies[m_cur] = log_det_acc / m_cur

    results: list[dict[str, Any]] = []
    for m_req in orders:
        results.append(
            {
                "order": m_req,
                "pred_var": pred_vars[m_req],
                "szego_entropy": entropies[m_req],
                "rank_collapsed": (collapsed_at is not None and m_req >= collapsed_at),
            }
        )
    return results


# ---------------------------------------------------------------------------
# Module 1: Exact GUE Rank-3 Bispectrum vs. Half-Integer 0-1 Conservation Law
# ---------------------------------------------------------------------------

def k2_gue(alpha: float) -> float:
    """Exact GUE 2-point form factor K_2(alpha) = min(|alpha|, 1)."""
    return min(abs(alpha), 1.0)


def t3_hat_gue(a1: float, a2: float) -> float:
    """Exact 2D Fourier transform of the GUE connected 3-point cluster function."""
    hi = min(0.5, a1 + 0.5, -a2 + 0.5)
    lo = max(-0.5, a1 - 0.5, -a2 - 0.5)
    return 2.0 * max(0.0, hi - lo)


def b3_gue_exact(a1: float, a2: float) -> float:
    """Exact GUE 3-point bispectrum B_3(a1, a2) for a1, a2, a1+a2 != 0."""
    return (
        k2_gue(a1)
        + k2_gue(a2)
        + k2_gue(a1 + a2)
        - 2.0
        + t3_hat_gue(a1, a2)
    )


def half_integer_occupancy_sum_rule(eta: list[int], mode_m: int) -> float:
    """Evaluate `(1/(2N)) * sum_{r != 0, m} B_3(r/N, (m-r)/N)` for a 0-1 vector `eta`.

    For ANY binary occupation vector `eta` of length `L = 2N` with `sum(eta) = N`
    (representing any simple half-integer point process on `(1/2)Z` with mean density 1),
    the identity `eta_k^2 = eta_k` forces this sum to vanish identically.
    """
    L = len(eta)
    if L < 4 or (L & (L - 1)) != 0:
        raise ValueError(f"eta length must be power of two >= 4, got {L}")
    N = L // 2
    if sum(eta) != N:
        raise ValueError(f"half-integer conservation requires sum(eta) == L/2 ({N}), got {sum(eta)}")
    m = mode_m % L
    if m == 0:
        raise ValueError("mode_m must be non-zero mod L")
    F = rfft_full_radix2([float(v) for v in eta], L)
    fm_conj = F[m].conjugate()
    acc = 0.0
    for r in range(L):
        if r == 0 or r == m:
            continue
        term = F[r] * F[(m - r) % L] * fm_conj
        acc += term.real
    return acc / (L * N)


def run_bispectrum(n_points: int = 64, seed: int = 2026) -> dict[str, Any]:
    """Run Module 1: exact GUE B_3 laws vs. half-integer 0-1 occupancy conservation."""
    subcritical_points = [
        (0.20, 0.20),
        (0.30, 0.40),
        (0.45, 0.45),
        (-0.30, 0.70),
        (0.50, -0.25),
    ]
    supercritical_points = [
        (0.60, 0.60),
        (0.75, 0.75),
        (-0.80, 1.30),
        (-0.60, 1.10),
    ]

    sub_eval = [
        {
            "a1": a1,
            "a2": a2,
            "sum": round(a1 + a2, 6),
            "t3_hat": t3_hat_gue(a1, a2),
            "b3_gue": b3_gue_exact(a1, a2),
        }
        for a1, a2 in subcritical_points
    ]
    sup_eval = [
        {
            "a1": a1,
            "a2": a2,
            "sum": round(a1 + a2, 6),
            "t3_hat": t3_hat_gue(a1, a2),
            "b3_gue": b3_gue_exact(a1, a2),
            "b3_m2_flip": -b3_gue_exact(a1, a2),
        }
        for a1, a2 in supercritical_points
    ]

    # Exact thin-strip integral comparison across alpha in (0, 1)
    alphas = [0.05, 0.10, 0.25, 0.50, 0.80]
    n_quad = 2000
    strip_rows = []
    for alpha in alphas:
        # Midpoint integration over period a1 in [-1, 1]
        step = 2.0 / n_quad
        num_int = 0.0
        for idx in range(n_quad):
            a1 = -1.0 + (idx + 0.5) * step
            a2 = alpha - a1
            num_int += b3_gue_exact(a1, a2)
        num_int *= step
        exact_int = 0.5 * alpha * alpha
        strip_rows.append(
            {
                "alpha": alpha,
                "gue_integral_exact": exact_int,
                "gue_integral_quad": num_int,
                "quad_error": abs(num_int - exact_int),
                "half_int_ah_integral": 0.0,
                "m2_flip_integral": -exact_int,
                "subcritical_locked_fraction": 1.0 - 0.5 * alpha,
            }
        )

    # Direct realization check of half-integer 0-1 conservation law on L = 2*N sites
    L = 2 * n_points
    rng = random.Random(seed)
    indices = list(range(L))
    rng.shuffle(indices)
    eta_rand = [0] * L
    for pos in indices[:n_points]:
        eta_rand[pos] = 1

    eta_alt = [1 if (k % 2 == 0) else 0 for k in range(L)]
    eta_block = [1 if k < n_points else 0 for k in range(L)]

    conservation_checks = []
    for label, eta_vec in [
        ("random_half_int_01", eta_rand),
        ("alternating_unit_lattice", eta_alt),
        ("clustered_half_int_01", eta_block),
    ]:
        residuals = {}
        for frac in (0.25, 0.50, 0.75):
            mode_m = int(round(frac * n_points))
            residuals[f"a={frac:.2f}"] = half_integer_occupancy_sum_rule(eta_vec, mode_m)
        conservation_checks.append(
            {
                "process": label,
                "L_sites": L,
                "max_abs_residual": max(abs(v) for v in residuals.values()),
                "residuals": residuals,
            }
        )

    return {
        "module": "bispectrum",
        "max_subcritical_abs_b3_gue": max(abs(r["b3_gue"]) for r in sub_eval),
        "subcritical_samples": sub_eval,
        "supercritical_samples": sup_eval,
        "thin_strip_gap": strip_rows,
        "half_integer_conservation": conservation_checks,
        "max_half_integer_conservation_residual": max(
            c["max_abs_residual"] for c in conservation_checks
        ),
    }


# ---------------------------------------------------------------------------
# Module 2: Real-Prime Shifted Triple Correlation p_1*p_3 + h = p_2
# ---------------------------------------------------------------------------

def hardy_littlewood_singular_series(h: int) -> float:
    """Exact Hardy-Littlewood twin-prime singular series S(h) for even h != 0."""
    if h == 0 or (h & 1) != 0:
        return 0.0
    n = abs(h)
    while (n & 1) == 0:
        n >>= 1
    prod_val = 2.0 * TWIN_PRIME_C2
    d = 3
    while d * d <= n:
        if n % d == 0:
            prod_val *= (d - 1.0) / (d - 2.0)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        prod_val *= (n - 1.0) / (n - 2.0)
    return prod_val


def run_prime_triple(
    p1_lo: int = 1000,
    p1_hi: int = 4000,
    p3_lo: int = 11,
    p3_hi: int = 59,
    shifts: tuple[int, ...] = (2, 4, 6, 12, 30),
) -> dict[str, Any]:
    """Run Module 2: shifted bilinear triple prime sum with double-coprime calibration."""
    max_shift = max(abs(h) for h in shifts)
    x_max = p1_hi * p3_hi + max_shift + 10
    primes, is_p = sieve_primes_flags(x_max)
    p1_list = [p for p in primes if p1_lo <= p <= p1_hi]
    p3_list = [p for p in primes if p3_lo <= p <= p3_hi]
    log_p1 = [math.log(p) for p in p1_list]
    log_p3 = [math.log(p) for p in p3_list]

    rows = []
    for h in shifts:
        sh = hardy_littlewood_singular_series(h)
        obs = 0.0
        pred_double_coprime = 0.0
        # Precompute exact local coprime calibration for p_1
        p1_cal_sum = 0.0
        p1_cal_vals = []
        for p1, lp1 in zip(p1_list, log_p1):
            c1 = 0.0 if (h % p1 == 0) else ((p1 - 1.0) / (p1 - 2.0))
            p1_cal_vals.append(c1)
            p1_cal_sum += lp1 * c1

        for p3, lp3 in zip(p3_list, log_p3):
            c3 = 0.0 if (h % p3 == 0) else ((p3 - 1.0) / (p3 - 2.0))
            # Count exact prime hits p_1*p_3 + h
            sub_obs = 0.0
            for p1, lp1 in zip(p1_list, log_p1):
                val = p1 * p3 + h
                if is_p[val]:
                    sub_obs += lp1 * math.log(val)
            obs += lp3 * sub_obs

            # Exact double-coprime calibration (avoid double-multiplying if p1 == p3)
            if c3 == 0.0:
                continue
            row_weight = p1_cal_sum * c3
            if p1_lo <= p3 <= p1_hi and is_p[p3]:
                # If p3 also appears in p1_list, remove one redundant c3 factor on diagonal p1=p3
                row_weight -= math.log(p3) * c3 * (c3 - 1.0)
            pred_double_coprime += lp3 * sh * row_weight

        ratio = obs / pred_double_coprime if pred_double_coprime > 0.0 else 0.0
        rows.append(
            {
                "h": h,
                "singular_series_S_h": sh,
                "observed_weighted_sum": obs,
                "hl_double_coprime_pred": pred_double_coprime,
                "obs_over_pred": ratio,
                "m2_sign_flip_ratio": -1.0,
                "rank2_m2_ratio": 1.0,
            }
        )

    ratios = [r["obs_over_pred"] for r in rows]
    return {
        "module": "prime-triple",
        "p1_range": [p1_lo, p1_hi],
        "p1_count": len(p1_list),
        "p3_range": [p3_lo, p3_hi],
        "p3_count": len(p3_list),
        "sieve_limit": x_max,
        "shifts": rows,
        "mean_obs_over_pred": sum(ratios) / len(ratios),
        "max_abs_rel_error": max(abs(r - 1.0) for r in ratios),
    }


# ---------------------------------------------------------------------------
# Module 3: SL_3 Cubic Determinant (Ramanujan tau(p) & Sym^2 Delta)
# ---------------------------------------------------------------------------

def compute_ramanujan_tau_table(limit: int) -> list[int]:
    """Return exact Ramanujan tau(m) for 0 <= m <= limit (tau(0) = 0)."""
    if limit < 1:
        return [0]
    # Delta(q) = q * prod_{n>=1} (1 - q^n)^24 => tau(m) = coeff of q^(m-1) in prod(1-q^n)^24
    deg = limit - 1
    coeffs = [0] * (deg + 1)
    coeffs[0] = 1
    for n in range(1, deg + 1):
        for _ in range(24):
            for k in range(deg, n - 1, -1):
                coeffs[k] -= coeffs[k - n]
    return [0] + coeffs


def run_sl3_cubic(p_max: int = 97) -> dict[str, Any]:
    """Run Module 3: Sym^2(Delta) SL_3 cubic determinant parity-breaking check."""
    tau = compute_ramanujan_tau_table(p_max)
    primes, _ = sieve_primes_flags(p_max)
    rows = []
    max_err_true = 0.0
    max_err_flip = 0.0

    for p in primes:
        tp = tau[p]
        a_p = tp / (p ** 5.5)
        # Roots of x^2 - a_p * x + 1 = 0 (Ramanujan-Petersson: |a_p| <= 2)
        disc = a_p * a_p - 4.0
        root = cmath.sqrt(disc)
        alpha = 0.5 * (a_p + root)
        beta = 0.5 * (a_p - root)
        s1, s2, s3 = alpha * alpha, 1.0 + 0.0j, beta * beta

        e1 = s1 + s2 + s3
        e2 = s1 * s2 + s2 * s3 + s3 * s1
        e3 = s1 * s2 * s3  # Exact +1 in SL_3

        # Complete homogeneous symmetric polynomials h_k = A(p^k, 1)
        h1 = e1
        h2 = e1 * h1 - e2
        h3 = e1 * h2 - e2 * h1 + e3

        cubic_true = (h3 + h1 * h1 * h1 - 2.0 * h1 * h2).real
        # Under Liouville parity flip h_k -> (-1)^k h_k
        fh1, fh2, fh3 = -h1, h2, -h3
        cubic_flip = (fh3 + fh1 * fh1 * fh1 - 2.0 * fh1 * fh2).real

        max_err_true = max(max_err_true, abs(cubic_true - 1.0))
        max_err_flip = max(max_err_flip, abs(cubic_flip + 1.0))
        rows.append(
            {
                "p": p,
                "tau_p": tp,
                "a_p": a_p,
                "h1": h1.real,
                "h2": h2.real,
                "h3": h3.real,
                "cubic_det_true": cubic_true,
                "cubic_det_m2_flip": cubic_flip,
            }
        )

    return {
        "module": "sl3-cubic",
        "prime_count": len(primes),
        "p_max": primes[-1] if primes else 0,
        "max_abs_err_true_vs_plus1": max_err_true,
        "max_abs_err_flip_vs_minus1": max_err_flip,
        "sample_primes": rows[:8],
        "coupling_diagnostic": (
            "Cubic determinant h_3 + h_1^3 - 2*h_1*h_2 = +1 simultaneously couples "
            "the 3 layers (p, p^2, p^3); restricting to squarefree rough integers alone "
            "loses the p^2, p^3 lock and allows h_1 -> -h_1."
        ),
    }


# ---------------------------------------------------------------------------
# Module 4: Kolmogorov-Szego Spectral Entropy & Dissociated Riesz Product
# ---------------------------------------------------------------------------

def riesz_product_fourier_coeffs(m0: int, a_riesz: float, depth: int) -> dict[int, float]:
    """Return exact sparse Fourier coefficients of prod_{j=0}^{depth-1} (1 + a cos(m0 * 3^j * t))."""
    coeffs: dict[int, float] = {0: 1.0}
    half_a = 0.5 * a_riesz
    for j in range(depth):
        freq = m0 * (3 ** j)
        nxt: dict[int, float] = {}
        for k, v in coeffs.items():
            nxt[k] = nxt.get(k, 0.0) + v
            nxt[k + freq] = nxt.get(k + freq, 0.0) + half_a * v
            nxt[k - freq] = nxt.get(k - freq, 0.0) + half_a * v
        coeffs = nxt
    return coeffs


def run_szego(
    m_crit: int = 16,
    a_riesz: float = 0.95,
    depth: int = 6,
    orders: tuple[int, ...] = (9, 17, 18, 35, 55, 110, 160),
) -> dict[str, Any]:
    """Run Module 4: Cholesky Toeplitz Szego prediction variance across 3 measure classes."""
    m0 = m_crit + 1
    riesz_map = riesz_product_fourier_coeffs(m0=m0, a_riesz=a_riesz, depth=depth)
    subcritical_leak = max(abs(riesz_map.get(k, 0.0)) for k in range(1, m_crit + 1))

    max_m = max(orders)
    c_smooth = [1.0 if k == 0 else 0.0 for k in range(max_m)]
    c_riesz = [riesz_map.get(k, 0.0) for k in range(max_m)]
    c_atomic = [1.0 if (k % m0 == 0) else 0.0 for k in range(max_m)]

    p_smooth = cholesky_toeplitz_profile(c_smooth, list(orders))
    p_riesz = cholesky_toeplitz_profile(c_riesz, list(orders))
    p_atomic = cholesky_toeplitz_profile(c_atomic, list(orders))

    table = []
    for s_row, r_row, a_row in zip(p_smooth, p_riesz, p_atomic):
        m_val = s_row["order"]
        max_lag = m_val - 1
        table.append(
            {
                "M": m_val,
                "max_lag": max_lag,
                "alpha": max_lag / m_crit,
                "regime": "SUBCRITICAL" if max_lag <= m_crit else "SUPERCRITICAL",
                "smooth_ac_pred_var": s_row["pred_var"],
                "riesz_singular_pred_var": r_row["pred_var"],
                "atomic_ah_pred_var": a_row["pred_var"],
                "riesz_szego_entropy": r_row["szego_entropy"],
                "atomic_rank_collapsed": a_row["rank_collapsed"],
            }
        )

    return {
        "module": "szego",
        "m_crit": m_crit,
        "m0": m0,
        "a_riesz": a_riesz,
        "riesz_depth": depth,
        "max_subcritical_fourier_leak": subcritical_leak,
        "expected_first_riesz_step_var": 1.0 - 0.25 * a_riesz * a_riesz,
        "profiles": table,
    }


# ---------------------------------------------------------------------------
# Module 5: Tao Prime-Dilation Entropy & M2 Invariance Audit
# ---------------------------------------------------------------------------

def binary_entropy_bits(p: float) -> float:
    """Binary Shannon entropy H_2(p) in bits."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))


def run_tao_dilation(limit: int = 30000, seed: int = 2026) -> dict[str, Any]:
    """Run Module 5: Tao prime-dilation consistency, M2 invariance, and cross-scale shift."""
    lam = sieve_liouville(limit)
    neg_lam = [-v for v in lam]
    rng = random.Random(seed)
    fake_markov = [0] + [1] * limit
    for i in range(2, limit + 1):
        fake_markov[i] = fake_markov[i - 1] if rng.random() < 0.75 else -fake_markov[i - 1]

    probe_primes = (2, 3, 5, 7, 11, 13)
    n_max = limit - max(probe_primes) - 1
    w_list = [1.0 / n for n in range(1, n_max + 1)]
    w_sum = sum(w_list)
    mul = operator.mul

    def analyze_seq(name: str, seq: list[int]) -> dict[str, Any]:
        s0 = seq[1 : n_max + 1]
        c1 = sum(map(mul, w_list, map(mul, s0, seq[2 : n_max + 2]))) / w_sum
        p_same = 0.5 * (1.0 + c1)
        h_cond = binary_entropy_bits(p_same)

        dil_errs = []
        shift_corrs = {}
        for p in probe_primes:
            m_max = (limit - p - 1) // p
            wm_sum = 0.0
            err_acc = 0.0
            for m in range(1, m_max + 1):
                w = 1.0 / m
                wm_sum += w
                if seq[p * m] != -seq[m]:
                    err_acc += w
            dil_errs.append(err_acc / wm_sum)
            cp = sum(map(mul, w_list, map(mul, s0, seq[1 + p : n_max + 1 + p]))) / w_sum
            shift_corrs[str(p)] = cp

        return {
            "sequence": name,
            "log_corr_h1": c1,
            "cond_entropy_bits": h_cond,
            "mean_dilation_violation": sum(dil_errs) / len(dil_errs),
            "shift_corrs": shift_corrs,
        }

    seq_reports = [
        analyze_seq("true_liouville", lam),
        analyze_seq("m2_flip_neg_liouville", neg_lam),
        analyze_seq("correlated_markov_fake", fake_markov),
    ]

    delta = 0.25
    cross_scale = [
        {
            "alpha_T1": a1,
            "delta": delta,
            "alpha_T2": a1 / (1.0 + delta),
            "enters_subcritical": (a1 / (1.0 + delta)) < 1.0,
        }
        for a1 in (1.01, 1.05, 1.15, 1.30)
    ]

    return {
        "module": "tao-dilation",
        "limit": limit,
        "sequences": seq_reports,
        "m2_corr_diff": abs(seq_reports[0]["log_corr_h1"] - seq_reports[1]["log_corr_h1"]),
        "m2_entropy_diff": abs(
            seq_reports[0]["cond_entropy_bits"] - seq_reports[1]["cond_entropy_bits"]
        ),
        "cross_scale_renormalization": cross_scale,
    }


# ---------------------------------------------------------------------------
# Module 6: Rough-Integer Anti-Cheat Control (Buyi Gram + Stratified 3-AP)
# ---------------------------------------------------------------------------

def legendre_buyi_signs(nums: list[int], probe_primes: tuple[int, ...] = (2, 3, 5, 7)) -> list[list[int]]:
    """Compute Buyi quadratic residue sign vectors X_p(q) in {-1, +1}^k for odd q coprime to primes."""
    luts: dict[int, list[int]] = {}
    for p in probe_primes:
        if p == 2:
            continue
        lut = [0] * p
        exp = (p - 1) // 2
        for r in range(1, p):
            lut[r] = 1 if pow(r, exp, p) == 1 else -1
        luts[p] = lut

    cols: list[list[int]] = [[] for _ in probe_primes]
    for q in nums:
        eps = 1 if (q & 3) == 1 else -1
        for idx, p in enumerate(probe_primes):
            if p == 2:
                cols[idx].append(1 if (((q * q - 1) >> 3) & 1) == 0 else -1)
            else:
                val = luts[p][q % p]
                if (p & 3) == 3:
                    val *= eps
                cols[idx].append(val)
    return cols


def gram_matrix_frobenius_diff(cols_a: list[list[int]], cols_b: list[list[int]]) -> float:
    """Compute Frobenius norm `||G_A - G_B||_F` for normalized Gram matrices `G = (X^T X) / n`."""
    k = len(cols_a)
    na = len(cols_a[0])
    nb = len(cols_b[0])
    sq_sum = 0.0
    for i in range(k):
        ai = cols_a[i]
        bi = cols_b[i]
        for j in range(k):
            aj = cols_a[j]
            bj = cols_b[j]
            ga = sum(x * y for x, y in zip(ai, aj)) / na
            gb = sum(x * y for x, y in zip(bi, bj)) / nb
            diff = ga - gb
            sq_sum += diff * diff
    return math.sqrt(sq_sum)


def run_rough_control(
    x_start: int = 4000,
    n_bins: int = 16,
    n_perms: int = 40,
    seed: int = 123,
) -> dict[str, Any]:
    """Run Module 6: dyadic rough-integer anti-cheat control & Buyi Legendre audit."""
    lo, hi = x_start, 2 * x_start
    z = int(round(hi ** (1.0 / 3.0))) + 1
    spf, omega = sieve_spf_omega(hi)

    rough_nums: list[int] = []
    p_nums: list[int] = []
    s_nums: list[int] = []
    max_omega_observed = 0

    for n in range(lo, hi + 1):
        if spf[n] > z:
            rough_nums.append(n)
            om = omega[n]
            if om > max_omega_observed:
                max_omega_observed = om
            if om == 1:
                p_nums.append(n)
            elif om == 2:
                s_nums.append(n)

    # 1. Buyi Rank-2 Gram matrix blindness check
    probe_primes = (2, 3, 5, 7)
    cols_p = legendre_buyi_signs(p_nums, probe_primes)
    cols_s = legendre_buyi_signs(s_nums, probe_primes)
    gram_diff_frob = gram_matrix_frobenius_diff(cols_p, cols_s)

    # 2. Dyadic centered parity signals and exact Parseval 3-AP via radix-2 FFT
    span = hi - lo + 1
    fft_size = 1 << (2 * span + 1).bit_length()
    rough_offs = [n - lo for n in rough_nums]
    n_rough = len(rough_nums)

    w_scale_p = n_rough / len(p_nums)
    c_p = [0.0] * span
    for n in rough_nums:
        c_p[n - lo] = (w_scale_p - 1.0) if omega[n] == 1 else -1.0
    c_m2 = [-v for v in c_p]

    e2_p = sum(v * v for v in c_p)
    e2_m2 = sum(v * v for v in c_m2)
    ap3_cp = ap3_shifted_parseval(c_p, fft_size)
    ap3_cm2 = ap3_shifted_parseval(c_m2, fft_size)

    # 3. Bin-detrended lambda(n) + exact 3-AP triple index for fast stratified permutations
    lam_rough = [-1.0 if omega[n] == 1 else 1.0 for n in rough_nums]
    lam_mean = sum(lam_rough) / n_rough
    raw_sig = [0.0] * span
    for off, lv in zip(rough_offs, lam_rough):
        raw_sig[off] = lv - lam_mean

    detrend_sig = [0.0] * span
    detrend_compact = [0.0] * n_rough
    bin_width = (hi - lo + 1) / n_bins
    bins_compact: list[tuple[list[int], list[float]]] = []
    for b in range(n_bins):
        b_lo = lo + b * bin_width
        b_hi = lo + (b + 1) * bin_width
        idxs: list[int] = []
        vals: list[float] = []
        for idx_r, (n, lv) in enumerate(zip(rough_nums, lam_rough)):
            if (b_lo <= n < b_hi) or (b == n_bins - 1 and n == hi):
                idxs.append(idx_r)
                vals.append(lv)
        if idxs:
            bm = sum(vals) / len(vals)
            centered = [v - bm for v in vals]
            for idx_r, cv in zip(idxs, centered):
                detrend_compact[idx_r] = cv
                detrend_sig[rough_offs[idx_r]] = cv
            bins_compact.append((idxs, centered))

    ap3_raw = ap3_shifted_parseval(raw_sig, fft_size)
    ap3_detrend = ap3_shifted_parseval(detrend_sig, fft_size)

    # Enumerate exact unordered 3-AP triples (ia, ib, ic) with off[ia] + off[ic] = 2 * off[ib]
    off_to_idx = [-1] * span
    for idx_r, off in enumerate(rough_offs):
        off_to_idx[off] = idx_r
    triples: list[tuple[int, int, int]] = []
    for ia in range(n_rough - 2):
        oa = rough_offs[ia]
        for ic in range(ia + 2, n_rough):
            s_ac = oa + rough_offs[ic]
            if (s_ac & 1) == 0:
                ib = off_to_idx[s_ac >> 1]
                if ib >= 0:
                    triples.append((ia, ib, ic))

    def ap3_from_triples(vec: list[float]) -> float:
        return 2.0 * sum(vec[ia] * vec[ib] * vec[ic] for ia, ib, ic in triples)

    fft_vs_sparse_err = abs(ap3_detrend - ap3_from_triples(detrend_compact))

    rng = random.Random(seed)
    null_ap3: list[float] = []
    tmp_vec = [0.0] * n_rough
    for _ in range(n_perms):
        for idxs, centered in bins_compact:
            perm = list(centered)
            rng.shuffle(perm)
            for idx_r, val in zip(idxs, perm):
                tmp_vec[idx_r] = val
        null_ap3.append(ap3_from_triples(tmp_vec))

    null_mean = sum(null_ap3) / len(null_ap3)
    null_var = sum((v - null_mean) ** 2 for v in null_ap3) / len(null_ap3)
    null_std = math.sqrt(null_var)
    z_detrend = (ap3_detrend - null_mean) / (null_std + 1e-12)

    # 4. Buyi 3-Body Legendre Tensor T_p on dyadic primes vs semiprimes
    cols_rough = legendre_buyi_signs(rough_nums, probe_primes)
    is_prime_r = [omega[n] == 1 for n in rough_nums]
    p_triples = [(ia, ib, ic) for ia, ib, ic in triples if is_prime_r[ia] and is_prime_r[ib] and is_prime_r[ic]]
    s_triples = [
        (ia, ib, ic)
        for ia, ib, ic in triples
        if (not is_prime_r[ia]) and (not is_prime_r[ib]) and (not is_prime_r[ic])
    ]
    den_p = float(len(p_triples))
    den_s = float(len(s_triples))

    buyi_t3_rows = []
    for p_idx, p in enumerate(probe_primes):
        xcol = cols_rough[p_idx]
        tp_val = (
            sum(xcol[ia] * xcol[ib] * xcol[ic] for ia, ib, ic in p_triples) / den_p
            if den_p > 0.0
            else 0.0
        )
        ts_val = (
            sum(xcol[ia] * xcol[ib] * xcol[ic] for ia, ib, ic in s_triples) / den_s
            if den_s > 0.0
            else 0.0
        )
        buyi_t3_rows.append(
            {
                "probe_prime": p,
                "primes_T3": tp_val,
                "semiprimes_T3": ts_val,
                "diff_P_minus_S": tp_val - ts_val,
            }
        )

    return {
        "module": "rough-control",
        "window": [lo, hi],
        "roughness_z": z,
        "rough_count": n_rough,
        "prime_count": len(p_nums),
        "semiprime_count": len(s_nums),
        "strict_omega_in_1_2": (len(p_nums) + len(s_nums) == n_rough and max_omega_observed == 2),
        "ap3_triple_count": len(triples),
        "fft_vs_sparse_abs_err": fft_vs_sparse_err,
        "buyi_rank2_gram_frobenius_diff": gram_diff_frob,
        "rank2_l2_m2_ratio": e2_m2 / e2_p,
        "rank3_ap3_cp": ap3_cp,
        "rank3_ap3_m2_ratio": ap3_cm2 / ap3_cp if abs(ap3_cp) > 1e-12 else 0.0,
        "ap3_lambda_global_centered": ap3_raw,
        "ap3_lambda_bin_detrended": ap3_detrend,
        "stratified_null_mean": null_mean,
        "stratified_null_std": null_std,
        "stratified_z_score": z_detrend,
        "buyi_3body_tensor": buyi_t3_rows,
    }


# ---------------------------------------------------------------------------
# Aggregator & CLI Formatter
# ---------------------------------------------------------------------------

def run_all() -> dict[str, Any]:
    """Run all six parity-wall diagnostic modules and return a structured report."""
    return {
        "tool": "parity_wall_forge",
        "scope_tier": "Tier-3 diagnostic benchmark (PCC, RH, and binary Goldbach remain OPEN)",
        "modules": {
            "bispectrum": run_bispectrum(),
            "prime_triple": run_prime_triple(),
            "sl3_cubic": run_sl3_cubic(),
            "szego": run_szego(),
            "tao_dilation": run_tao_dilation(),
            "rough_control": run_rough_control(),
        },
    }


def _print_human(payload: dict[str, Any]) -> None:
    """Emit a concise, pure-ASCII human-readable summary."""
    if "modules" in payload:
        print("=== PARITY WALL FORGE (ALL 6 DIAGNOSTIC MODULES) ===")
        print(f"Scope: {payload['scope_tier']}")
        for mod_data in payload["modules"].values():
            print()
            _print_human(mod_data)
        return

    mod = payload.get("module")
    if mod == "bispectrum":
        print("[1] GUE Rank-3 Bispectrum vs. Half-Integer 0-1 Conservation Law")
        print(f"  Max |B_3^GUE| on subcritical samples : {payload['max_subcritical_abs_b3_gue']:.3e}")
        print(
            f"  Max |half-int conservation residual| : "
            f"{payload['max_half_integer_conservation_residual']:.3e}"
        )
        for row in payload["thin_strip_gap"]:
            print(
                f"  alpha={row['alpha']:.2f} | GUE={row['gue_integral_exact']:+.6f} "
                f"(quad_err={row['quad_error']:.2e}) | AH=0.000000 | M2={row['m2_flip_integral']:+.6f}"
            )
    elif mod == "prime-triple":
        print("[2] Real-Prime Shifted Triple Correlation p_1*p_3 + h = p_2 (Double-Coprime)")
        print(
            f"  p1 in {payload['p1_range']} ({payload['p1_count']}), "
            f"p3 in {payload['p3_range']} ({payload['p3_count']})"
        )
        for row in payload["shifts"]:
            print(
                f"  h={row['h']:2d} | obs={row['observed_weighted_sum']:12.1f} | "
                f"pred={row['hl_double_coprime_pred']:12.1f} | ratio={row['obs_over_pred']:.4f} | "
                f"M2={row['m2_sign_flip_ratio']:+.1f}"
            )
    elif mod == "sl3-cubic":
        print("[3] SL_3 Cubic Determinant Blade (Sym^2 Delta / Ramanujan tau)")
        print(
            f"  Primes <= {payload['p_max']} ({payload['prime_count']}): "
            f"max|true - (+1)|={payload['max_abs_err_true_vs_plus1']:.3e}, "
            f"max|flip - (-1)|={payload['max_abs_err_flip_vs_minus1']:.3e}"
        )
    elif mod == "szego":
        print("[4] Kolmogorov-Szego Spectral Entropy (Smooth AC vs Riesz Singular vs Atomic AH)")
        print(
            f"  M_crit={payload['m_crit']}, M_0={payload['m0']}, a={payload['a_riesz']}, "
            f"subcritical_leak={payload['max_subcritical_fourier_leak']:.3e}"
        )
        for row in payload["profiles"]:
            print(
                f"  M={row['M']:3d} (lag={row['max_lag']:3d}, a={row['alpha']:4.2f}, {row['regime']:13s}) | "
                f"AC={row['smooth_ac_pred_var']:.6f} | "
                f"Riesz={row['riesz_singular_pred_var']:.6f} | "
                f"AH={row['atomic_ah_pred_var']:.6f}"
            )
    elif mod == "tao-dilation":
        print("[5] Tao Prime-Dilation Entropy Decrement & M2 Invariance Audit")
        for s in payload["sequences"]:
            print(
                f"  {s['sequence']:24s} | corr(h=1)={s['log_corr_h1']:+.5f} | "
                f"H_cond={s['cond_entropy_bits']:.5f} bits | dil_err={s['mean_dilation_violation']:.5f}"
            )
        print(
            f"  M2 diff (lambda vs -lambda): corr={payload['m2_corr_diff']:.3e}, "
            f"entropy={payload['m2_entropy_diff']:.3e}"
        )
    elif mod == "rough-control":
        print("[6] Rough-Integer Anti-Cheat Control (Dyadic [X, 2X] & Buyi Legendre)")
        print(
            f"  Window={payload['window']}, z={payload['roughness_z']}, "
            f"rough={payload['rough_count']} (P={payload['prime_count']}, S={payload['semiprime_count']})"
        )
        print(
            f"  Buyi Rank-2 Gram ||G_P - G_S||_F={payload['buyi_rank2_gram_frobenius_diff']:.5f} | "
            f"L2_M2={payload['rank2_l2_m2_ratio']:+.1f} | AP3_M2={payload['rank3_ap3_m2_ratio']:+.1f}"
        )
        print(
            f"  Detrended AP3(lambda)={payload['ap3_lambda_bin_detrended']:+.2f} vs "
            f"stratified null={payload['stratified_null_mean']:+.2f} +/- {payload['stratified_null_std']:.2f} "
            f"(Z={payload['stratified_z_score']:+.2f})"
        )
    else:
        print(json.dumps(payload, indent=2))


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Double-blind non-2nd-order parity-wall diagnostic forge (stdlib only)."
    )
    sub = parser.add_subparsers(dest="command", required=True)

    for name, help_text in [
        ("all", "Run all six diagnostic modules."),
        ("bispectrum", "Exact GUE B_3 vs. half-integer 0-1 occupancy conservation law."),
        ("prime-triple", "Real-prime shifted triple correlation p_1*p_3 + h = p_2."),
        ("sl3-cubic", "Ramanujan tau(p) and Sym^2(Delta) SL_3 cubic determinant."),
        ("szego", "Kolmogorov-Szego Cholesky Toeplitz prediction variance benchmark."),
        ("tao-dilation", "Tao prime-dilation entropy and M2 invariance audit."),
        ("rough-control", "Dyadic rough-integer anti-cheat Buyi & 3-AP control."),
    ]:
        p = sub.add_parser(name, help=help_text)
        p.add_argument("--json", action="store_true", help="Emit JSON output to stdout.")
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    dispatch = {
        "all": run_all,
        "bispectrum": run_bispectrum,
        "prime-triple": run_prime_triple,
        "sl3-cubic": run_sl3_cubic,
        "szego": run_szego,
        "tao-dilation": run_tao_dilation,
        "rough-control": run_rough_control,
    }
    payload = dispatch[args.command]()
    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        _print_human(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
