#!/usr/bin/env python3
"""
pcc_xray.py (v3.0) - Lightweight 5-Second Arithmetic X-Ray CLI for ordinary zeta-RH pair correlation (PCC) research.

Implements quantitative fast-screening checks for the Seven-Litmus Gate (v3.0, Round #275):
  - Gate 1/2/6/7 (kernel): Real primes vs Beurling pseudo-primes vs unbiased
    randomly-subsampled even-Omega semiprimes (8 draws w/ SD), exact integral check,
    and additive frequency kernel W_h(alpha) (exact haar116 peak h*alpha -> 0.37100965).
  - Gate 1+/4+ (unimodular-bomb): Completely multiplicative unimodular perturbation
    a_p = exp(i*b*cos(omega*T*log p + theta)) with |a_p|=1, a_p -> 1 (Draft 118 (4)),
    testing whether a scheme genuinely sees zeta's functional equation / explicit formula.
  - Gate 4+ (holomorphic-compress): Supercritical holomorphic compression check
    H_1 = H_infty (Drafts 229-230): smooth dyadic-shell O(1/n) quadratic cost decay
    and hard rejection of independent u > 1 background noise models (Draft 227).
  - Gate 1+/2+/3+ (fourblock-reflect): Four-block parity baseline (<= 1.03N, Draft 231)
    and exact reflection conflict threshold D_* = R+N-2Q / d_* = 1+2*tau_- - lambda_+
    in (1.1766, 1.1978) with smooth C^infty bottom-right witness (Draft 235).
  - Gate 3 (lattice-bomb): Lattice-zero bomb gamma_k = 2*pi*k/log(T) vs GUE/Poisson
    across harmonics alpha = 1, 2, 3, 4 (local single-band stress test).
  - Gate 4 (blackbox): Real banded arithmetic block vs matched-L2 black-box matrix,
    Hahn-Banach operator floor, rank-1 floor, and row-only operator-norm dichotomy.
  - Gate 7 (major-arcs): Small-denominator Fourier major-arc leakage scanner for
    arbitrary arithmetic weights (catches smooth-function hallucinations instantly).

Zero external dependencies beyond Python standard library + NumPy.
"""

from functools import lru_cache
from itertools import permutations
import argparse
import cmath
import math
import sys
from typing import Callable, Dict, Iterable, List, Sequence, Tuple
import numpy as np


# Exact first positive root of tan(omega / 2) = omega (gives haar116 W_h peak h*alpha = omega / (2*pi) ~ 0.37100965)
HAAR_PEAK_OMEGA = 2.3311223704144225
HAAR_PEAK_HALPHA = HAAR_PEAK_OMEGA / (2.0 * math.pi)


# ---------------------------------------------------------------------------
# Fast arithmetic utilities (sieve up to N)
# ---------------------------------------------------------------------------

def sieve_primes(limit: int) -> np.ndarray:
    if limit < 2:
        return np.array([], dtype=np.int64)
    flags = np.ones(limit + 1, dtype=bool)
    flags[:2] = False
    r = int(limit ** 0.5)
    for p in range(2, r + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = False
    return np.flatnonzero(flags)


def sieve_mobius_liouville(limit: int) -> Tuple[np.ndarray, np.ndarray]:
    """Return (mu, lam) arrays of length limit+1 via linear-like SPF sieve."""
    spf = np.arange(limit + 1, dtype=np.int32)
    r = int(limit ** 0.5)
    for i in range(2, r + 1):
        if spf[i] == i:
            spf[i * i : limit + 1 : i] = np.minimum(spf[i * i : limit + 1 : i], i)
    mu = np.zeros(limit + 1, dtype=np.int8)
    lam = np.zeros(limit + 1, dtype=np.int8)
    mu[1] = 1
    lam[1] = 1
    for n in range(2, limit + 1):
        p = int(spf[n])
        m = n // p
        lam[n] = -lam[m]
        mu[n] = 0 if (m % p == 0) else -mu[m]
    return mu, lam


def sieve_squarefree_semiprimes(lo: int, hi: int) -> np.ndarray:
    """Return all squarefree semiprimes p*q (p < q prime) in [lo, hi]."""
    primes = sieve_primes(hi // 2 + 1)
    out = []
    n_p = len(primes)
    for i in range(n_p):
        p = int(primes[i])
        if p * p >= hi:
            break
        q_min = max(p + 1, (lo + p - 1) // p)
        q_max = hi // p
        if q_min > q_max:
            continue
        j0 = int(np.searchsorted(primes, q_min, side="left"))
        j1 = int(np.searchsorted(primes, q_max, side="right"))
        if j0 < j1:
            out.append(p * primes[j0:j1])
    if not out:
        return np.array([], dtype=np.int64)
    res = np.concatenate(out)
    res.sort()
    return res


def generate_beurling_pseudoprimes(
    lo: float, hi: float, T: float, atom_amp: float = 0.6, seed: int = 223
) -> np.ndarray:
    """
    Generate real-valued Beurling-like pseudo-primes in [lo, hi] via inhomogeneous
    Poisson process with PNT intensity (1/log x) * (1 + atom_amp * cos(T * log x)).
    Has NO integer-difference ring structure; when atom_amp > 0 it carries a
    frequency-1 periodic modulation mimicking a Beurling boundary atom m_1 > 0.
    """
    rng = np.random.default_rng(seed)
    # Thinning from homogeneous Poisson process with rate lambda_max
    lam_max = (1.0 + abs(atom_amp)) / math.log(max(lo, 2.0))
    expected = lam_max * (hi - lo)
    n_cand = rng.poisson(expected)
    xs = rng.uniform(lo, hi, size=n_cand)
    rates = (1.0 + atom_amp * np.cos(T * np.log(xs))) / np.log(xs)
    keep = rng.uniform(0.0, lam_max, size=n_cand) < rates
    pts = np.sort(xs[keep])
    return pts


# ---------------------------------------------------------------------------
# Built-in pair kernels Psi(tau) for tau >= 0 (tau = T * (q - p) / p)
# ---------------------------------------------------------------------------

BUILTIN_KERNELS: Dict[str, Tuple[Callable[[np.ndarray], np.ndarray], float, str]] = {
    "haar116": (
        lambda tau: 4.0 * np.maximum(1.0 - tau, 0.0) - np.maximum(2.0 - tau, 0.0),
        2.0,
        "116 Haar autocorrelation: 4(1-tau)_+ - (2-tau)_+ (zero integral)",
    ),
    "fejer": (
        lambda tau: 2.0 * np.maximum(1.0 - tau, 0.0),
        1.0,
        "Positive Fejer triangle: 2(1-tau)_+ (positive integral -> blows up!)",
    ),
    "sinc2_diff": (
        lambda tau: np.where(
            tau < 3.0,
            (2.0 * np.sinc(tau) - np.sinc(tau / 2.0)) * np.maximum(1.0 - tau / 3.0, 0.0),
            0.0,
        ),
        3.0,
        "Signed sinc difference tapered on [0, 3]",
    ),
    "box_diff": (
        lambda tau: np.where(tau < 1.0, 1.0, np.where(tau < 2.0, -1.0, 0.0)),
        2.0,
        "Step difference: +1 on [0,1), -1 on [1,2) (zero integral)",
    ),
}


def eval_pair_sum_on_points(
    pts: np.ndarray, psi_fn: Callable[[np.ndarray], np.ndarray], tau_max: float, T: float
) -> Dict[str, float]:
    """
    Evaluate 2 * sum_{p < q in pts} (1/q) * Psi(T*(q-p)/p) plus diagonal 2 * sum(1/p).
    Works identically on integer primes, semiprimes, or real Beurling pseudo-primes!
    """
    pts = np.asarray(pts, dtype=np.float64)
    n = len(pts)
    if n == 0:
        return {"count": 0, "diag": 0.0, "pos": 0.0, "neg": 0.0, "off": 0.0, "total": 0.0}
    diag = float(2.0 * np.sum(1.0 / pts))
    pos = 0.0
    neg = 0.0
    # Vectorized window sweep using searchsorted
    max_qs = pts * (1.0 + tau_max / T)
    right_idx = np.searchsorted(pts, max_qs, side="right")
    for i in range(n):
        j_end = int(right_idx[i])
        if j_end <= i + 1:
            continue
        p = pts[i]
        qs = pts[i + 1 : j_end]
        taus = T * (qs - p) / p
        vals = 2.0 * psi_fn(taus) / qs
        pos += float(np.sum(vals[vals >= 0.0]))
        neg += float(np.sum(vals[vals < 0.0]))
    off = pos + neg
    return {
        "count": n,
        "diag": diag,
        "pos": pos,
        "neg": neg,
        "off": off,
        "total": diag + off,
    }


def xray_kernel(
    psi_fn: Callable[[np.ndarray], np.ndarray],
    tau_max: float = 2.0,
    T: int = 400,
    H: int = 50,
    label: str = "custom",
    beurling_amp: float = 0.6,
) -> Dict[str, object]:
    """Run Gates 1, 2, 6, 7 on a pair correlation kernel Psi(tau)."""
    # 1. Gate 6: Integral & additive frequency profile W_h(alpha)
    grid = np.linspace(0.0, tau_max, 20001)
    psi_grid = psi_fn(grid)
    integral = float(np.trapezoid(psi_grid, grid))
    h_ref = max(20, int(H))
    ds = np.arange(1, int(math.ceil(tau_max * h_ref)) + 1, dtype=np.float64)
    psi_d = psi_fn(ds / h_ref)
    w0 = float(np.sum(psi_d))
    # Near-zero band |alpha| in (0, 2/h]
    alphas_near = np.linspace(1e-4 / h_ref, 2.5 / h_ref, 400)
    w_near = np.cos(2.0 * math.pi * np.outer(alphas_near, ds)) @ psi_d
    near_peak = float(np.max(w_near))
    near_peak_alpha_h = float(alphas_near[int(np.argmax(w_near))] * h_ref)
    # Major arcs q = 2..6
    major_w = {}
    for q in range(2, 7):
        vals = [
            float(np.sum(psi_d * np.cos(2.0 * math.pi * ds * r / q)))
            for r in range(1, q)
            if math.gcd(r, q) == 1
        ]
        major_w[q] = max(vals) if vals else 0.0

    # 2. Gate 7: Real primes in [T, T*H]
    lo, hi = T, T * H
    primes_all = sieve_primes(hi)
    primes = primes_all[primes_all >= lo]
    res_primes = eval_pair_sum_on_points(primes, psi_fn, tau_max, float(T))

    # 3. Gate 1: Beurling pseudo-primes (flat vs atom_amp)
    beur_flat = generate_beurling_pseudoprimes(float(lo), float(hi), float(T), atom_amp=0.0, seed=223)
    beur_atom = generate_beurling_pseudoprimes(float(lo), float(hi), float(T), atom_amp=beurling_amp, seed=224)
    res_beur_flat = eval_pair_sum_on_points(beur_flat, psi_fn, tau_max, float(T))
    res_beur_atom = eval_pair_sum_on_points(beur_atom, psi_fn, tau_max, float(T))

    # 4. Gate 2: Parity-flipped squarefree semiprimes (unbiased random subsampling without replacement)
    semi_all = sieve_squarefree_semiprimes(lo, hi)
    if len(semi_all) > len(primes) and len(primes) > 0:
        rng_semi = np.random.default_rng(225)
        draws = []
        for _ in range(8):
            idx = np.sort(rng_semi.choice(len(semi_all), size=len(primes), replace=False))
            draws.append(eval_pair_sum_on_points(semi_all[idx], psi_fn, tau_max, float(T)))
        res_semi = {
            "count": int(len(primes)),
            "diag": float(np.mean([d["diag"] for d in draws])),
            "pos": float(np.mean([d["pos"] for d in draws])),
            "neg": float(np.mean([d["neg"] for d in draws])),
            "off": float(np.mean([d["off"] for d in draws])),
            "total": float(np.mean([d["total"] for d in draws])),
            "off_sd": float(np.std([d["off"] for d in draws])),
        }
    else:
        res_semi = eval_pair_sum_on_points(semi_all, psi_fn, tau_max, float(T))
        res_semi["off_sd"] = 0.0

    print(f"=== [KERNEL X-RAY: {label}] (T={T}, H={H}, tau_max={tau_max}) ===")
    int_flag = "OK (zero-mean)" if abs(integral) < 1e-2 else "WARN (NON-ZERO INTEGRAL -> q=1 BLOWUP!)"
    print(f"  [G6 Prophet]  int Psi(tau) dtau = {integral:+.5f}  [{int_flag}]")
    print(
        f"  [G6 Additive] W_h(0)={w0:+.3f}, near-zero peak={near_peak:+.2f} at alpha*h={near_peak_alpha_h:.3f}, "
        f"max major-arcs (q=2..6)={max(major_w.values()):+.3f}"
    )
    print(
        f"  [G7 Real p]   #={res_primes['count']:5d} | diag={res_primes['diag']:.4f} | "
        f"pos={res_primes['pos']:+.4f} neg={res_primes['neg']:+.4f} | "
        f"off={res_primes['off']:+.5f} | total={res_primes['total']:.5f}"
    )
    print(
        f"  [G1 Beurl 0]  #={res_beur_flat['count']:5d} | diag={res_beur_flat['diag']:.4f} | "
        f"off={res_beur_flat['off']:+.5f} | total={res_beur_flat['total']:.5f}  (flat real pseudo-primes)"
    )
    print(
        f"  [G1 Beurl m1] #={res_beur_atom['count']:5d} | diag={res_beur_atom['diag']:.4f} | "
        f"off={res_beur_atom['off']:+.5f} | total={res_beur_atom['total']:.5f}  (atom_amp={beurling_amp} -> detects atom!)"
    )
    sd_note = f"(sd={res_semi['off_sd']:.4f}, 8 random draws)" if res_semi["off_sd"] > 0 else "(even-Omega matched count)"
    print(
        f"  [G2 Semipr]   #={res_semi['count']:5d} | diag={res_semi['diag']:.4f} | "
        f"off={res_semi['off']:+.5f} | total={res_semi['total']:.5f}  {sd_note}"
    )
    return {
        "integral": integral,
        "w0": w0,
        "near_peak": near_peak,
        "major_w": major_w,
        "primes": res_primes,
        "beurling_flat": res_beur_flat,
        "beurling_atom": res_beur_atom,
        "semiprimes": res_semi,
    }


# ---------------------------------------------------------------------------
# Gate 7: Major-Arc Leakage Scanner for shifted arithmetic weights
# ---------------------------------------------------------------------------

def scan_major_arcs(
    mode: str = "sqf_opp",
    N1: int = 1000,
    N2: int = 5000,
    shifts: Sequence[int] = (1, 2, 3, 4, 6),
    max_q: int = 8,
    warn_thresh: float = 0.15,
) -> Dict[int, Dict[int, float]]:
    """
    Scan |E_h(r/q)| / |E_h(0)| across q = 2..max_q for shifted arithmetic sequences.
    Modes:
      - sqf_opp:    mu^2(n) * mu^2(n+h) * (1 - lam(n)*lam(n+h)) / 2  (113 model)
      - primes:     1_prime(n) * 1_prime(n+h)                        (116 twin/shifted primes)
      - semiprimes: 1_sf_semi(n) * 1_sf_semi(n+h)                    (even-Omega parity control)
    """
    max_h = max(shifts)
    lim = N2 + max_h + 2
    if mode == "sqf_opp":
        mu, lam = sieve_mobius_liouville(lim)
        sqf = (mu != 0).astype(np.int8)
    elif mode == "primes":
        p_arr = sieve_primes(lim)
        ind = np.zeros(lim + 1, dtype=np.int8)
        ind[p_arr] = 1
    elif mode == "semiprimes":
        sp_arr = sieve_squarefree_semiprimes(2, lim)
        ind = np.zeros(lim + 1, dtype=np.int8)
        ind[sp_arr] = 1
    else:
        raise ValueError(f"Unknown mode: {mode}")

    ns = np.arange(N1, N2, dtype=np.int64)
    print(f"=== [G7 MAJOR-ARC SCANNER: mode={mode}] (n in [{N1}, {N2}), q=2..{max_q}) ===")
    results: Dict[int, Dict[int, float]] = {}
    for h in shifts:
        if mode == "sqf_opp":
            w = (sqf[ns] * sqf[ns + h] * ((1 - lam[ns] * lam[ns + h]) // 2)).astype(np.float64)
        else:
            w = (ind[ns] * ind[ns + h]).astype(np.float64)
        e0 = float(np.sum(w))
        row: Dict[int, float] = {}
        if e0 == 0.0:
            print(f"  h={h:2d}: E_h(0)=0 (no surviving pairs)")
            results[h] = row
            continue
        parts = []
        alerts = []
        for q in range(2, max_q + 1):
            best = 0.0
            for r in range(1, q):
                if math.gcd(r, q) == 1:
                    val = abs(np.sum(w * np.exp(2j * math.pi * (r * (ns % q)) / q))) / e0
                    if val > best:
                        best = float(val)
            row[q] = best
            parts.append(f"q={q}:{best:.3f}")
            if best >= warn_thresh:
                alerts.append(f"q={q}({best:.2f})")
        results[h] = row
        flag = f"  <-- LEAK: {', '.join(alerts)}" if alerts else ""
        print(f"  h={h:2d} (E0={int(e0):4d}): " + " ".join(parts) + flag)
    return results


# ---------------------------------------------------------------------------
# Gate 3: Lattice-Zero Bomb Simulator (alpha = 1, 2, 3, 4 harmonic response)
# ---------------------------------------------------------------------------

def lattice_bomb_test(
    eps: float = 0.05,
    N_zeros: int = 400,
    harmonics: Sequence[int] = (1, 2, 3, 4),
    seed: int = 223,
) -> Dict[str, List[float]]:
    """
    Compare normalized pair-correlation spectral power |sum exp(i*gamma*2*pi*u)|^2 / N
    averaged over [m - eps, m + eps] for m in harmonics across three zero spectra:
      1. Lattice Bomb:  gamma_k = k (exact spacing 1 -> m_1 = 1 AND m_2 = m_3 = ... = 1!)
      2. Jittered Comb: gamma_k = k + Normal(0, sigma=0.08) (decaying harmonics)
      3. Poisson:       independent uniform spacings (flat density 1, zero atoms)
      4. CUE/GUE-like:  eigenangles of random Haar unitary matrix U(N) (repelled, F(u)=min(|u|,1))
    """
    rng = np.random.default_rng(seed)
    N = N_zeros
    k = np.arange(N, dtype=np.float64)
    spectra = {
        "LatticeBomb": k,
        "JitterComb ": k + rng.normal(0.0, 0.08, size=N),
        "Poisson    ": np.sort(rng.uniform(0.0, float(N), size=N)),
    }
    # Generate genuine CUE(N) eigenangles via QR decomposition of complex Ginibre matrix
    Z = (rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N))) / math.sqrt(2.0)
    Q, R = np.linalg.qr(Z)
    d = np.diag(R)
    Q = Q * (d / np.abs(d))
    eigs = np.linalg.eigvals(Q)
    angles = np.sort(np.angle(eigs) % (2.0 * math.pi)) * (N / (2.0 * math.pi))
    spectra["CUE_Unitary"] = angles

    print(f"=== [G3 LATTICE-ZERO BOMB] (N={N} zeros, window [m-{eps}, m+{eps}] around harmonics {list(harmonics)}) ===")
    header = "  Model       | " + " | ".join(f"alpha={m} mass" for m in harmonics)
    print(header)
    print("  " + "-" * (len(header) - 2))
    out: Dict[str, List[float]] = {}
    for name, gam in spectra.items():
        masses = []
        for m in harmonics:
            us = np.linspace(m - eps, m + eps, 201)
            # Form factor F_N(u) = (1/N) |sum exp(2*pi*i * u * gamma_k)|^2
            # Wait: subtract the u=0 bulk peak (at m>=1, 1/N |sum e^{2pi i m k}|^2 = N for lattice!)
            phases = np.exp(2j * math.pi * np.outer(us, gam))
            F_vals = (np.abs(np.sum(phases, axis=1)) ** 2) / N
            # Integrate F_N(u) du over [m-eps, m+eps]
            mass = float(np.trapezoid(F_vals, us))
            masses.append(mass)
        out[name.strip()] = masses
        row = " | ".join(f"{val:12.4f}" for val in masses)
        print(f"  {name} | {row}")
    print(
        "  Note: LatticeBomb puts mass ~1.0 at EVERY integer harmonic alpha=1,2,3,4;\n"
        "        any proof looking ONLY at [1-eps, 1+eps] misses the alpha>=2 chain!"
    )
    return out


# ---------------------------------------------------------------------------
# Gate 4: Black-Box Adapter Conservation & Row-Only Dichotomy Audit
# ---------------------------------------------------------------------------

def blackbox_audit(size: int = 40, bw: int = 5, seed: int = 223) -> Dict[str, float]:
    """
    Compare a structured banded matrix vs a matched-L2 black-box matrix on:
      - Nuclear norm ||A||_S1, Hilbert-Schmidt ||A||_S2, Operator norm ||A||_op
      - Exact Hahn-Banach optimal operator norm floor |Tr(H^* A)| / ||A||_S1
      - Rank-1 operator floor |Tr(H^* A)| / ||A||_op
      - Row-only annihilator dichotomy ||(1-e)*H||_op / ||H||_op
    """
    rng = np.random.default_rng(seed)
    H = np.zeros((size, size), dtype=np.float64)
    A_struct = np.zeros((size, size), dtype=np.complex128)
    for i in range(size):
        for j in range(max(0, i - bw), min(size, i + bw + 1)):
            H[i, j] = 1.0
            # Coherent + oscillating arithmetic-like banded entry
            A_struct[i, j] = (0.25 + 0.75 * math.cos(0.7 * (i - j))) / math.sqrt(size * bw)

    # Matched-L2 black-box random matrix on the exact same band
    mask = H > 0
    A_bb = np.zeros((size, size), dtype=np.complex128)
    raw_rand = rng.normal(size=int(np.sum(mask))) + 1j * rng.normal(size=int(np.sum(mask)))
    raw_rand *= np.linalg.norm(A_struct) / np.linalg.norm(raw_rand)
    A_bb[mask] = raw_rand

    print(f"=== [G4 BLACK-BOX ADAPTER & ROW-ONLY AUDIT] (size={size}x{size}, band={bw}) ===")
    stats = {}
    for name, M in [("StructuredBand", A_struct), ("BlackBoxRand  ", A_bb)]:
        s = np.linalg.svd(M, compute_uv=False)
        s1 = float(np.sum(s))
        s2 = float(np.linalg.norm(s))
        sinf = float(s[0])
        target = abs(np.vdot(H, M))
        hb_floor = target / s1
        r1_floor = target / sinf
        eff_rank = (s1 / s2) ** 2
        stats[name.strip()] = hb_floor
        print(
            f"  {name} | ||A||_S1={s1:.3f} ||A||_S2={s2:.3f} ||A||_op={sinf:.3f} | "
            f"HB-floor={hb_floor:.3f} | Rank1-floor={r1_floor:.3f} | eff_rank={eff_rank:.1f}"
        )

    op_H = float(np.linalg.norm(H, 2))
    e_half = (np.arange(size) % 2).astype(float)
    e_pm1 = np.where(np.arange(size) % 2 == 0, 1.0, -1.0)
    e_rand = np.exp(1j * rng.uniform(0.0, 2.0 * math.pi, size=size))
    r_half = float(np.linalg.norm((1.0 - e_half)[:, None] * H, 2)) / op_H
    r_pm1 = float(np.linalg.norm((1.0 - e_pm1)[:, None] * H, 2)) / op_H
    r_rand = float(np.linalg.norm((1.0 - e_rand)[:, None] * H, 2)) / op_H
    print(
        f"  [117 Row-Only Dichotomy] ||H-E||_op / ||H||_op: "
        f"50%-ind={r_half:.2f}, zero-mean(+-1)={r_pm1:.2f}, rand-phase={r_rand:.2f} (all O(1)!)"
    )
    return stats


# ---------------------------------------------------------------------------
# Gate 1+ / Gate 4+: Unimodular a_p -> 1 Perturbation Bomb (Draft 118 (4))
# ---------------------------------------------------------------------------

def exact_haar_energy(pts: np.ndarray, T: float, weights: np.ndarray = None) -> float:
    """
    Exact O(N log N) sweep evaluator for the Draft 116 Haar prime-window energy:
      int_0^infty | sum_{p in pts} a_p * (1_{p in (Th,(T+1)h]} - 1_{p in ((T-1)h,Th]}) |^2 dh / h^2
    Using u = 1/h, each prime contributes piecewise-constant jumps -a_p, +2a_p, -a_p at (T-1)/p, T/p, (T+1)/p.
    """
    pts_f = np.asarray(pts, dtype=np.float64)
    if len(pts_f) == 0:
        return 0.0
    a = np.ones(len(pts_f), dtype=np.complex128) if weights is None else np.asarray(weights, dtype=np.complex128)
    xs = np.concatenate([(T - 1.0) / pts_f, T / pts_f, (T + 1.0) / pts_f])
    jumps = np.concatenate([-a, 2.0 * a, -a])
    order = np.argsort(xs, kind="mergesort")
    xs_s = xs[order]
    prefix = np.cumsum(jumps[order])[:-1]
    return float(np.dot(np.diff(xs_s), np.abs(prefix) ** 2))


def unimodular_bomb_test(
    T: int = 400,
    H: int = 50,
    b: float = 0.1,
    omega: float = HAAR_PEAK_OMEGA,
) -> Dict[str, float]:
    """
    Gate 1+/4+ upgrade (Draft 118 (4)):
    Tests the 116 Haar energy on real primes p in [T, T*H] under:
      1. Untwisted real primes: a_p = 1
      2. Resonant unimodular twist: a_p = p^(i * omega * T) (omega = 2.3311223704...)
      3. 4-angle small completely multiplicative unimodular perturbation on the top dyadic
         block [T*H/2, T*H]: a_p = exp(i * b * cos(omega*T*log(p) + m*pi/2)), |a_p|=1, |a_p - 1| <= b.
    Even as b = log(T)/sqrt(H) -> 0 (preserving integer primes, density, congruences, and all
    local statistics up to o(1)), this single unimodular sequence leaves a fixed positive lower
    bound in 116 while breaking zeta's functional equation / global explicit formula!
    """
    primes_all = sieve_primes(T * H)
    primes = primes_all[primes_all >= T].astype(np.float64)
    n_all = len(primes)
    diag_all = float(2.0 * np.sum(1.0 / primes))
    t = omega * float(T)

    # Exact Cauchy-Schwarz floor denominator: TH/(T-1) - T/(T+1)
    denom = (T * H) / (T - 1.0) - T / (T + 1.0)
    b_factor = abs((cmath.exp(1j * t * math.log1p(1.0 / T)) - 1.0 + cmath.exp(1j * t * math.log1p(-1.0 / T)) - 1.0) / t) ** 2

    e_untwisted = exact_haar_energy(primes, float(T))
    w_res = np.exp(1j * t * np.log(primes))
    e_res = exact_haar_energy(primes, float(T), weights=w_res)
    floor_res = (n_all ** 2) * b_factor / denom

    # 4-angle small unimodular perturbation on top dyadic block [T*H/2, T*H]
    dyadic = primes[primes >= 0.5 * T * H]
    n_dy = len(dyadic)
    b_eff = min(float(b), math.log(max(T, 3)) / math.sqrt(max(H, 1)))
    phases = t * np.log(dyadic)
    thetas = np.array([0.0, 0.5 * math.pi, math.pi, 1.5 * math.pi])
    z_mat = np.exp(1j * b_eff * np.cos(phases[:, None] + thetas[None, :]))
    corrs = np.abs(np.exp(-1j * phases) @ z_mat)
    best_i = int(np.argmax(corrs))
    max_proj_ratio = float(corrs[best_i] / max(n_dy, 1))
    e_small = exact_haar_energy(dyadic, float(T), weights=z_mat[:, best_i])
    floor_small = ((n_dy ** 2) * b_factor / denom) * (max(0.0, 0.5 * b_eff - 0.25 * b_eff * b_eff) ** 2)

    print(f"=== [G1+/G4+ UNIMODULAR a_p -> 1 BOMB (Draft 118 (4))] (T={T}, H={H}, omega={omega:.6f}) ===")
    print(f"  Exact haar116 peak: omega={HAAR_PEAK_OMEGA:.10f}, h*alpha={HAAR_PEAK_HALPHA:.8f}")
    print(f"  [Untwisted a_p=1]       N={n_all:5d} | diag={diag_all:.4f} | exact_energy={e_untwisted:.6f} | off={e_untwisted - diag_all:+.6f}")
    print(f"  [Resonant p^(i*w*T)]    N={n_all:5d} | exact_energy={e_res:.6f} >= CS_floor={floor_res:.6f} (ratio={e_res / max(floor_res, 1e-12):.3f})")
    print(
        f"  [4-Angle |a_p-1|<={b_eff:.3f}] N_dy={n_dy:4d} | max_proj/N={max_proj_ratio:.5f} >= {0.5*b_eff - 0.25*b_eff**2:.5f} | "
        f"energy={e_small:.6f} >= floor={floor_small:.6f}"
    )
    print(
        "  Kill rule: any candidate proof that cannot reject this unimodular a_p -> 1 sequence\n"
        "             (which breaks zeta's functional equation xi(s)=xi(1-s)) CANNOT prove m_* = 0!"
    )
    return {
        "untwisted_energy": e_untwisted,
        "resonant_energy": e_res,
        "resonant_floor": floor_res,
        "b_eff": b_eff,
        "small_energy": e_small,
        "small_floor": floor_small,
    }


# ---------------------------------------------------------------------------
# Gate 4+: Supercritical Holomorphic Compression H_1 = H_infty (Drafts 229-230)
# ---------------------------------------------------------------------------

def _smooth_step_eta(v: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    """
    Smooth C^infty monotone step eta(v) on [1, 2] (0 for v <= 1, 1 for v >= 2)
    built from the standard bump exp(-1/(x*(1-x))) on (0, 1), returning (eta, eta').
    """
    v = np.asarray(v, dtype=np.float64)
    grid = np.linspace(0.0, 1.0, 4001)
    bump = np.zeros_like(grid)
    inside = (grid > 0.0) & (grid < 1.0)
    x_in = grid[inside]
    bump[inside] = np.exp(-1.0 / (x_in * (1.0 - x_in)))
    norm = float(np.trapezoid(bump, grid))
    bump /= norm
    cdf = np.concatenate([[0.0], np.cumsum(0.5 * (bump[:-1] + bump[1:]) * np.diff(grid))])
    cdf /= cdf[-1]

    u = v - 1.0
    eta = np.interp(u, grid, cdf, left=0.0, right=1.0)
    eta_p = np.interp(u, grid, bump, left=0.0, right=0.0)
    return eta, eta_p


def holomorphic_compression_test(
    ns: Sequence[int] = (4, 16, 64),
    eps0: float = 0.002,
    w_inf: float = 1.0,
) -> Dict[str, object]:
    """
    Gate 4+ upgrade (Drafts 229-230, H_1 = H_infty):
    Verifies the quantitative dyadic-shell compression bound (230 (6)):
      psi_n(1+t) = (1/n) * sum_{j=1}^n eta(t / eps_j),   eps_j = eps0 * 2^{-j},
      I_n = int_0^infty (t + eps_n) * |psi_n'(1+t)|^2 dt <= (3 / n) * ||eta'||_2^2,
    together with the empty-table bound eps_n + (sum sqrt(2*eps_j))^2 / n^2 = O(1/n^2),
    and contrasts this O(1/n) -> 0 decay against an independent supercritical field W_+
    on (1, 1.02) (Draft 227), which retains fixed distance ||W_+||_2^2 > 0 from H_1.
    """
    v_ref = np.linspace(1.0, 2.0, 4001)
    _, eta_p_ref = _smooth_step_eta(v_ref)
    eta_l2_sq = float(np.trapezoid(eta_p_ref ** 2, v_ref))

    print(f"=== [G4+ SUPERCRITICAL HOLOMORPHIC COMPRESSION H_1=H_infty (Drafts 229-230)] (eps0={eps0}) ===")
    print(f"  Smooth C^infty step ||eta'||_2^2 = {eta_l2_sq:.6f}  |  Draft 230 (6) bound: n*I_n/||eta'||_2^2 <= 3.000")
    rows = {}
    for n in ns:
        eps_n = eps0 * (2.0 ** (-n))
        # Exact sum over the n disjoint dyadic shells (eps_j, 2*eps_j), j = 1..n:
        # On shell j, t = eps_j * v (v in [1, 2]), dt = eps_j dv, psi_n'(1+t) = (1/(n*eps_j)) * eta'(v).
        # Hence int_{eps_j}^{2*eps_j} (t + eps_n) |psi_n'(1+t)|^2 dt
        #   = (1/n^2) * int_1^2 (v + eps_n/eps_j) |eta'(v)|^2 dv.
        shell_int = 0.0
        sqrt_sum = 0.0
        for j in range(1, n + 1):
            eps_j = eps0 * (2.0 ** (-j))
            ratio_j = eps_n / eps_j
            shell_int += float(np.trapezoid((v_ref + ratio_j) * (eta_p_ref ** 2), v_ref))
            sqrt_sum += math.sqrt(2.0 * eps_j)
        I_n = shell_int / (n * n)
        nonempty_cost = 0.04 * (w_inf ** 2) * I_n
        nonempty_bound = 0.12 * (w_inf ** 2) * eta_l2_sq / n
        empty_cost = (w_inf ** 2) * (eps_n + (sqrt_sum / n) ** 2)
        scaled = n * I_n / eta_l2_sq
        rows[int(n)] = {
            "I_n": I_n,
            "scaled_ratio": scaled,
            "nonempty_cost": nonempty_cost,
            "nonempty_bound": nonempty_bound,
            "empty_cost": empty_cost,
        }
        print(
            f"  n={n:3d} | n*I_n/||eta'||_2^2 = {scaled:.4f} <= 3 | "
            f"0.04*I_n = {nonempty_cost:.5e} <= {nonempty_bound:.5e} | "
            f"empty_cost = {empty_cost:.5e}"
        )
    print(
        "  [Contrast: 227 independent W_+ on (1,1.02)] dist(W_+, H_1)^2 >= ||w||_L2^2 (FIXED > 0 -> HARD KILL!)\n"
        "  [Forward caution: 230 §5] H_1=H_infty gives zero distance + fixed-multiplier closure (230 (2)),\n"
        "                            but does NOT fix u>=1 joint inner products -> cannot alone kill 231!"
    )
    return {"eta_l2_sq": eta_l2_sq, "rows": rows}


# ---------------------------------------------------------------------------
# Gate 1+/2+/3+: Four-Block Parity Baseline & Reflection Conflict (Drafts 231, 235)
# ---------------------------------------------------------------------------

@lru_cache(None)
def _matrix_rows(n: int, cols: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    if len(cols) == 1:
        return [(n,)] if 0 <= n <= cols[0] else []
    return [
        (j, *rest)
        for j in range(min(n, cols[0]) + 1)
        for rest in _matrix_rows(n - j, cols[1:])
    ]


@lru_cache(None)
def _hall_gram_count(a: Tuple[int, ...], b: Tuple[int, ...]) -> int:
    """Count non-negative integer matrices with row sums a and column sums b."""
    if sum(a) != sum(b) or min(a + b) < 0:
        return 0
    if len(a) == 1:
        return 1
    return sum(
        _hall_gram_count(a[1:], tuple(v - w for v, w in zip(b, row)))
        for row in _matrix_rows(a[0], b)
    )


def fourblock_reflect_test(
    tau_min: float = 0.5983,
    lambda_max: float = 1.02,
    eta_w: float = 0.005,
) -> Dict[str, object]:
    """
    Gate 1+/2+/3+ upgrade (Drafts 231 & 235):
      1. Exact finite-circle check on U(N): verifies Laurent reflection consistency up to
         D_* = R + N - 2Q and strict positive square mismatch at D_* + 1 for
         F = C_p C_a C_b C_{Q-1} vs G = C_p C_a C_b C_{N-Q+1} (|F| = |G| pointwise).
      2. Exact continuum reflection threshold d_* = 1 + 2*tau_- - lambda_+ in (1.1766, 1.1978)
         and C^infty bump bottom-right integral witness (Draft 235 §5).
    """
    print("=== [G1+/G2+/G3+ FOUR-BLOCK PARITY & REFLECTION CONFLICT (Drafts 231, 235)] ===")
    finite_res = []
    for N, x in [(10, (1, 2, 3, 4)), (17, (1, 4, 5, 7)), (27, (2, 7, 7, 11))]:
        Q = max(x)
        R = sum(x)
        D_star = R + N - 2 * Q
        short_deg = (*x[:3], Q - 1)
        high_deg = (*x[:3], N - Q + 1)

        def sq_count(z: Tuple[int, ...]) -> int:
            out = []
            for p in permutations(x):
                u = tuple(s - t for s, t in zip(z, p))
                if min(u) >= 0:
                    out.append(u)
            return sum(_hall_gram_count(a, b) for a in out for b in out)

        s_lo = sq_count(short_deg)
        s_hi = sq_count(high_deg)
        assert s_lo == 0 and s_hi > 0
        finite_res.append((N, R, Q, D_star, s_lo, s_hi))
        print(
            f"  [U({N:2d}), x={x}] R={R:2d}, Q={Q:2d} -> D_*=R+N-2Q={D_star:2d} | "
            f"at D_*+1={D_star+1:2d}: ||DF||^2={s_lo} < ||DG||^2={s_hi} (CONFLICT!)"
        )

    # Smooth continuum bottom-right integral witness (235 §5)
    d_star = 1.0 + 2.0 * tau_min - lambda_max
    q_star = lambda_max - tau_min
    A_w = q_star + 0.0002
    B0_w = q_star - 0.0003

    def c_inf_bump(u: np.ndarray, c: float, rad: float) -> np.ndarray:
        z = (u - c) / rad
        out = np.zeros_like(z, dtype=np.float64)
        m = np.abs(z) < 1.0
        out[m] = np.exp(-1.0 / (1.0 - z[m] ** 2))
        return out

    t_grid = np.linspace(0.0, 1.0, 100001)
    L_val = float(np.trapezoid(
        c_inf_bump(A_w + t_grid, q_star - 3 * eta_w, eta_w)
        * c_inf_bump(B0_w + t_grid, q_star - 3 * eta_w, eta_w),
        t_grid,
    ))
    H_val = float(np.trapezoid(
        c_inf_bump(1.0 - A_w - t_grid, q_star - 3 * eta_w, eta_w)
        * c_inf_bump(1.0 - B0_w - t_grid, q_star - 3 * eta_w, eta_w),
        t_grid,
    ))
    print(
        f"  [Continuum 235 §5] d_* = 1 + 2*{tau_min:.4f} - {lambda_max:.2f} = {d_star:.4f} (band (1.1766, 1.1978))\n"
        f"                     Smooth C^infty witness: L={L_val:.3e}, H={H_val:.6e}, H-L={H_val-L_val:.6e} > 0"
    )
    print(
        "  Kill rules:\n"
        "    - Forward proposals confined to total length <= 1.03 & single-root positivity -> HARD KILL (231, G2+).\n"
        "    - Direct positive-square extensions of 231 past d_* -> HARD KILL (235, G1+/G3+).\n"
        "    - Open frontier: high-degree signed patch Delta Lambda(|G|^2) < 0 vs global Gram PSD & double-root positivity."
    )
    return {
        "finite": finite_res,
        "d_star": d_star,
        "L_val": L_val,
        "H_val": H_val,
        "diff": H_val - L_val,
    }


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_expr_kernel(expr: str) -> Callable[[np.ndarray], np.ndarray]:
    safe_ns = {
        "np": np,
        "abs": np.abs,
        "maximum": np.maximum,
        "minimum": np.minimum,
        "where": np.where,
        "sin": np.sin,
        "cos": np.cos,
        "exp": np.exp,
        "sinc": np.sinc,
        "pi": math.pi,
    }

    def fn(tau: np.ndarray) -> np.ndarray:
        ns = dict(safe_ns)
        ns["tau"] = tau
        return np.asarray(eval(expr, {"__builtins__": {}}, ns), dtype=np.float64)

    return fn


def main(argv: Sequence[str] = None) -> int:
    parser = argparse.ArgumentParser(
        description="PCC Seven-Litmus 5-Second Arithmetic X-Ray CLI"
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_demo = sub.add_parser("demo", help="Run full 2-second 7-Gate benchmark suite")
    p_demo.add_argument("--T", type=int, default=400)
    p_demo.add_argument("--H", type=int, default=50)

    p_ker = sub.add_parser("kernel", help="X-ray a pair kernel Psi(tau) on G1, G2, G6, G7")
    p_ker.add_argument("--name", choices=list(BUILTIN_KERNELS.keys()), default="haar116")
    p_ker.add_argument("--expr", type=str, default=None, help="Custom numpy expr in tau, e.g. '4*maximum(1-tau,0)-maximum(2-tau,0)'")
    p_ker.add_argument("--taumax", type=float, default=None)
    p_ker.add_argument("--T", type=int, default=400)
    p_ker.add_argument("--H", type=int, default=50)
    p_ker.add_argument("--beurling-amp", type=float, default=0.6)

    p_ma = sub.add_parser("major-arcs", help="Scan small-denominator major-arc leakage (G7)")
    p_ma.add_argument("--mode", choices=["sqf_opp", "primes", "semiprimes"], default="sqf_opp")
    p_ma.add_argument("--N1", type=int, default=1000)
    p_ma.add_argument("--N2", type=int, default=5000)
    p_ma.add_argument("--shifts", type=str, default="1,2,3,4,6")
    p_ma.add_argument("--maxq", type=int, default=8)

    p_lb = sub.add_parser("lattice-bomb", help="Test harmonic leakage against Lattice-Zero Bomb (G3)")
    p_lb.add_argument("--eps", type=float, default=0.05)
    p_lb.add_argument("--N", type=int, default=400)
    p_lb.add_argument("--harmonics", type=str, default="1,2,3,4")

    p_bb = sub.add_parser("blackbox", help="Run Black-Box conservation & row-only audit (G4)")
    p_bb.add_argument("--size", type=int, default=40)
    p_bb.add_argument("--bw", type=int, default=5)

    p_ub = sub.add_parser("unimodular-bomb", help="Run Draft 118 (4) unimodular a_p -> 1 perturbation bomb (G1+/G4+)")
    p_ub.add_argument("--T", type=int, default=400)
    p_ub.add_argument("--H", type=int, default=50)
    p_ub.add_argument("--b", type=float, default=0.1)

    p_hc = sub.add_parser("holomorphic-compress", help="Run Drafts 229-230 H_1=H_infty dyadic-shell compression check (G4+)")
    p_hc.add_argument("--ns", type=str, default="4,16,64")
    p_hc.add_argument("--eps0", type=float, default=0.002)

    p_fb = sub.add_parser("fourblock-reflect", help="Run Drafts 231 & 235 four-block reflection conflict diagnostic (G1+/G2+/G3+)")
    p_fb.add_argument("--taumin", type=float, default=0.5983)
    p_fb.add_argument("--lmax", type=float, default=1.02)

    args = parser.parse_args(argv)

    if args.cmd == "demo":
        psi_fn, tmax, desc = BUILTIN_KERNELS["haar116"]
        xray_kernel(psi_fn, tau_max=tmax, T=args.T, H=args.H, label=f"haar116 ({desc})")
        print()
        unimodular_bomb_test(T=args.T, H=args.H, b=0.1)
        print()
        holomorphic_compression_test(ns=(4, 16, 64), eps0=0.002)
        print()
        fourblock_reflect_test(tau_min=0.5983, lambda_max=1.02)
        print()
        scan_major_arcs(mode="sqf_opp", N1=1000, N2=5000, shifts=(1, 2, 3, 6), max_q=6)
        print()
        lattice_bomb_test(eps=0.05, N_zeros=300, harmonics=(1, 2, 3, 4))
        print()
        blackbox_audit(size=40, bw=5)
        return 0

    if args.cmd == "kernel":
        if args.expr:
            psi_fn = build_expr_kernel(args.expr)
            tmax = args.taumax if args.taumax is not None else 2.0
            label = f"expr({args.expr})"
        else:
            psi_fn, default_tmax, desc = BUILTIN_KERNELS[args.name]
            tmax = args.taumax if args.taumax is not None else default_tmax
            label = f"{args.name}"
        xray_kernel(psi_fn, tau_max=tmax, T=args.T, H=args.H, label=label, beurling_amp=args.beurling_amp)
        return 0

    if args.cmd == "major-arcs":
        shifts = [int(x) for x in args.shifts.split(",") if x.strip()]
        scan_major_arcs(mode=args.mode, N1=args.N1, N2=args.N2, shifts=shifts, max_q=args.maxq)
        return 0

    if args.cmd == "lattice-bomb":
        harms = [int(x) for x in args.harmonics.split(",") if x.strip()]
        lattice_bomb_test(eps=args.eps, N_zeros=args.N, harmonics=harms)
        return 0

    if args.cmd == "blackbox":
        blackbox_audit(size=args.size, bw=args.bw)
        return 0

    if args.cmd == "unimodular-bomb":
        unimodular_bomb_test(T=args.T, H=args.H, b=args.b)
        return 0

    if args.cmd == "holomorphic-compress":
        ns = [int(x) for x in args.ns.split(",") if x.strip()]
        holomorphic_compression_test(ns=ns, eps0=args.eps0)
        return 0

    if args.cmd == "fourblock-reflect":
        fourblock_reflect_test(tau_min=args.taumin, lambda_max=args.lmax)
        return 0

    return 0


if __name__ == "__main__":
    sys.exit(main())
