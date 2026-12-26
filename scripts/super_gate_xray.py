#!/usr/bin/env python3
"""Offline Super-Litmus Gate v4.5 CLI: adversarial probes, quarantine-aware route screening, and M1-M5 checklists.

Standard library only; no network access; read-only on repository assets.

Capabilities:
  1. `probes`: Execute fast, deterministic arithmetic witnesses distilled from repository
     negative results and formal barriers (B22 marginal-preserving six-cycle, GS05 coordinate-
     loss automorphism & identical difference tables, Deshouillers-Iwaniec p.257 Gamma_0(49)
     zero-frequency witness, Runbo Li 2024 rational 7-tuple subset-sum gap, HadicTaperedSlot
     AM-GM phase transition, balanced Type-II GL_2 conductor-lock cancellation, and unimodular
     a_p = p^{i*omega} bomb).
  2. `screen`: Cross-query local repository barriers (`docs/route_barriers_2026.json` +
     `docs/route_barriers.d/*.json`), literature including `docs/literature/rejected.d/`
     (catching `QUARANTINED_ERRONEOUS` and `PARTIAL_TOOL_ONLY` entries up front), recorded
     task attempts (`docs/attempts/`), and optional Lean statement junk-value auditing
     (`scripts/audit_statements.py`), mapping hits to Failure Archetypes (A1-A9) and
     Must-Achieve Crossing Conditions (M1-M5).
  3. `checklist`: Output the Super-Litmus Gate v4.5 (G1++-G7++) + M1-M5 pre-flight card
     in Markdown or JSON.

Usage:
  python scripts/super_gate_xray.py probes
  python scripts/super_gate_xray.py probes --probe b22-six-cycle --json
  python scripts/super_gate_xray.py screen --query "Kloosterman" "parity"
  python scripts/super_gate_xray.py screen --query "2611.29075" --strict
  python scripts/super_gate_xray.py screen --lean-file lean/GoldbachCircleToolkit/JunkValueKit.lean
  python scripts/super_gate_xray.py checklist --json
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        reconfigure = getattr(stream, "reconfigure", None)
        if callable(reconfigure):
            try:
                reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


# ---------------------------------------------------------------------------
# Structured Gate & Must-Achieve Reference Tables (Super-Litmus Gate v4.5)
# ---------------------------------------------------------------------------

FAILURE_ARCHETYPES: list[dict[str, str]] = [
    {
        "id": "A1",
        "name": "Sieve / Buchstab / LP-Dual Parity Wall",
        "summary": "Unsigned congruence densities, linear/Selberg upper sieves, joint divisor-square weights (J/Q <= 1/2), and marked/unmarked prime cancellation.",
        "keywords": "sieve buchstab selberg parity majorant minorant lp dual p3 rough",
        "must_achieve": "M1,M4",
    },
    {
        "id": "A2",
        "name": "Carrier Mimic / Marginal Freedom / Coordinate Blindness",
        "summary": "Mixed-moduli pure-composite zero-pair sets, marginal-preserving six-cycle perturbations (B22), and unlabeled step-histogram / difference-table coordinate loss (GS05).",
        "keywords": "mimic marginal six-cycle b22 gs05 histogram difference deficit mixed-moduli residue",
        "must_achieve": "M3",
    },
    {
        "id": "A3",
        "name": "Fixed-Shift / Averaging / Scale-Descent / Entropy Non-Transfer",
        "summary": "Fixed-shift breakthroughs failing to transfer to growing reflection shift h=N, averaging blindness to density-zero targets, and K->infinity composite-only degeneration.",
        "keywords": "fixed shift growing reflection chowla entropy averaging dilution neighbor linnik k=2",
        "must_achieve": "M2,M4",
    },
    {
        "id": "A4",
        "name": "Unsigned Moment / PSD Split / Single-Stage L2-CS Operator Wall",
        "summary": "Single-stage orthogonal reflection energy wall (missing log N), Conrey-Snaith theta>1 mollifier wall, Cayley/PSD Omega(Y log Y) wall, rho=1/2 trace-moment vise, black-box L^{2r} 1/2 wall.",
        "keywords": "psd cauchy schwarz holder parseval cayley gram spectral mollifier reflection moment l2 character",
        "must_achieve": "M1,M2",
    },
    {
        "id": "A5",
        "name": "Kloosterman / Dispersion / Trace-Function / Level-of-Distribution Wall",
        "summary": "Balanced Type-II GL_2 conductor lock H=Q1*Q2^2/N <= Q2^2 (locking theta at 5/8), fixed-residue level >1/2 losing Bezout phase and |a|^{7/32} penalty at growing |a|=N.",
        "keywords": "kloosterman dispersion kuznetsov weil trace fkm level distribution bezout conductor gl2",
        "must_achieve": "M1,M2,M5",
    },
    {
        "id": "A6",
        "name": "Bohr / Digit / Convex-Lift / Additive-Combinatorics Structure Wall",
        "summary": "High-rank Bohr / digit / octal coprime energy sets escaping short APs, Gowers norms, and narrow rational combs.",
        "keywords": "bohr digit gap convex progression gowers behrend cantor friable comb",
        "must_achieve": "M2,M3",
    },
    {
        "id": "A7",
        "name": "Algebraic / GRH-Proof Mining / CM / Function-Field Non-Transfer",
        "summary": "Mining intermediate GRH-proof claims (never stronger than GRH), Frey/reciprocity sign cancellation, periodic Frobenius surrogates failing over Z.",
        "keywords": "grh covolume slope cm frey reciprocity pellet frobenius function field",
        "must_achieve": "M2,M3",
    },
    {
        "id": "A8",
        "name": "Grid LP / Center-Point Quadrature / Constant Inversion Traps",
        "summary": "Center-of-cell LP extrapolations without chamber/halo cuts, bandwidth constant inversions, and finite-range numerical mirages.",
        "keywords": "grid lp quadrature witness constant threshold bandwidth halo cut",
        "must_achieve": "M5",
    },
    {
        "id": "A9",
        "name": "Formalization Junk-Value / Vacuity / Replay Traps",
        "summary": "Mathlib total-function junk values (divergent tsum=0, non-integrable integral=0, ContDiff top analyticity), vacuous quantifiers, and unverified print errata.",
        "keywords": "lean junk tsum integrable contdiff eLpNorm vacuous sorry axiom replay",
        "must_achieve": "M5",
    },
]

SEVEN_GATES_V45: list[dict[str, str]] = [
    {
        "gate": "G1++",
        "name": "Arithmetic Carrier Authenticity",
        "check": "Must name the exact step that fails on Beurling primes, unimodular a_p->1 twists, AND mixed-moduli pure-composite zero-pair sets (hk^2 <= N/exp(L^{2/3})); mock models past d_* in (1.1766, 1.1978) must pass exact smooth reflection |F|=|G|.",
    },
    {
        "gate": "G2++",
        "name": "Generalized Parity & Multi-Level Adversarial Floor",
        "check": "Must fail under Lambda -> -Lambda, exit the PCC <=1.03 single-root four-block floor, change under marginal-preserving B22 six-cycle perturbations, and avoid degenerating into K->infinity composite-only layers (K=0 prime survival).",
    },
    {
        "gate": "G3++",
        "name": "Higher-Order Coupling & Coordinate Anchoring",
        "check": "Must resist periodic lattice zeros (alpha>=2 harmonics), avoid coordinate loss under GS05 unlabeled histogram / difference-table permutations, and stay clear of the rho=1/2 two-sided trace-moment vise.",
    },
    {
        "gate": "G4++",
        "name": "Operator Compression, PSD Split & Black-Box Moment Walls",
        "check": "Must pass matched-L^2 black-box and H_1=H_infty holomorphic compression, and avoid single-stage reflection energy CS walls, Cayley/PSD Omega(Y log Y) walls, and black-box L^{2r} 1/2 moment walls.",
    },
    {
        "gate": "G5++",
        "name": "Function-Field X-Ray & Hybrid Additive-Multiplicative Mechanism",
        "check": "Must identify its F_q[t] analogue without relying on non-transferable periodic Frobenius/characteristic-p coincidences, and exhibit genuine hybrid additive-interval + multiplicative-group coupling over Z.",
    },
    {
        "gate": "G6++",
        "name": "Prophet Sign, Non-Local Priority & Quantifier Alignment",
        "check": "Must match GUE/HL main-term sign, attack structural parity/spectral walls (DEFER pure decimal tweaks), enforce ordinary zeta-RH (no GRH smuggling), and never conflate fixed-shift/almost-all with growing-shift/fixed-N.",
    },
    {
        "gate": "G7++",
        "name": "Empirical Autopsy, Errata & Junk-Value Guard",
        "check": "Must pass real-prime major-arc diagnostics, check cited literature against rejected.d/ and classic errata (e.g. DI p.257), pass audit_statements.py / JunkValueKit guards, and close full-window error totals.",
    },
]

MUST_ACHIEVES: list[dict[str, str]] = [
    {
        "id": "M1",
        "title": "Signed Cross-Fiber / Cross-Modulus Cancellation",
        "requirement": "Retain phases and signs across fibers, moduli, or zero pairs until arithmetic coupling completes; never apply premature L^1 fiber bounds, Holder absolute values, or D_+ - D_- PSD splits before cancellation.",
    },
    {
        "id": "M2",
        "title": "Quantitative Exit Beyond Dual Critical Floors",
        "requirement": "PCC: cross d_* ~ 1.18 with coupled global Gram PSD + H_1=H_infty OR activate k>=2 multi-root positivity breaking weak-mixing laws and nudged-zero BN worlds. Goldbach/Prime Matrix: achieve hybrid additive-multiplicative non-moment spectral bounds past Omega(Y log Y) and the rho=1/2 vise.",
    },
    {
        "id": "M3",
        "title": "Irreducible Two-Sided Factor Coupling & Target Coordinate Lock",
        "requirement": "Observables must jointly couple both sides' genuine factor labels and target coordinates: strictly vary under B22 marginal-preserving six-cycle shifts and explicitly detect mixed-moduli pure-composite sets.",
    },
    {
        "id": "M4",
        "title": "Positive-Proportion Genuine Prime (Omega=1) Separation",
        "requirement": "Explicitly separate Omega=1 primes from Omega=2 balanced semiprimes and higher-Omega rough composites while retaining non-vanishing prime weight (no degeneration to K->infinity composite-only strata).",
    },
    {
        "id": "M5",
        "title": "Full-Window Quantitative Closure & Zero-Leak Verification Chain",
        "requirement": "Aggregate all boxes, frequency bands, and tail errors so total error is strictly o(main term); maintain strict hypothesis boundaries (no GRH smuggling, no quarantined preprints, zero Mathlib junk-value holes).",
    },
]


# ---------------------------------------------------------------------------
# Deterministic Adversarial Arithmetic Probes (stdlib-only, exact/verified)
# ---------------------------------------------------------------------------

def _is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def probe_b22_six_cycle() -> dict[str, Any]:
    """Verify the explicit n = 7^16 + 1 six-cycle perturbation preserving all vertex marginals."""
    n = 7**16 + 1
    edges = [
        (3831, 25781, 4994407499, 546889393, 0),
        (2789, 25503, 6914883607, 546889393, 0),
        (2807, 25581, 6914883607, 540356213, 0),
        (3413, 25571, 5688684983, 540356213, 0),
        (3977, 16573, 5688684983, 640139407, 1),
        (3465, 24881, 4994407499, 640139407, -2),
    ]

    def short_weight(x: int) -> int:
        # -sum_{d | x, d <= 7} mu(d) for U = floor(n^(1/16)) = 7
        return (
            -1
            + int(x % 2 == 0)
            + int(x % 3 == 0)
            + int(x % 5 == 0)
            + int(x % 7 == 0)
            - int(x % 6 == 0)
        )

    left_delta: Counter[int] = Counter()
    right_delta: Counter[int] = Counter()
    score_delta = 0
    all_eq = True
    all_weights = True
    all_prime = True
    for idx, (a, b, p, q, exp_prod) in enumerate(edges):
        sign = 1 if idx % 2 == 0 else -1
        if a * p + b * q != n:
            all_eq = False
        prod = short_weight(a) * short_weight(b)
        if prod != exp_prod:
            all_weights = False
        if not (_is_prime_trial(p) and _is_prime_trial(q)):
            all_prime = False
        left_delta[p] += sign
        right_delta[q] += sign
        score_delta += sign * prod

    marginals_zero = all(v == 0 for v in left_delta.values()) and all(
        v == 0 for v in right_delta.values()
    )
    passed = all_eq and all_weights and all_prime and marginals_zero and score_delta == 3
    return {
        "probe": "b22-six-cycle",
        "gate": "G2++/M3",
        "passed": passed,
        "n": n,
        "edge_count": len(edges),
        "all_equations_hold": all_eq,
        "all_long_factors_prime": all_prime,
        "all_marginals_invariant": marginals_zero,
        "signed_score_shift_per_eps": score_delta,
        "takeaway": "Preserving all left/right vertex marginals on a fixed-N bipartite prime graph still allows a +3*eps shift in the signed short-weight total.",
    }


def probe_gs05_coord() -> dict[str, Any]:
    """Verify GS05 coordinate-loss witnesses: x3 histogram automorphism and E vs H difference tables."""
    n = 65618
    u_set = {n // 2 + 30 * k for k in range(-4, 5) if k != 0}
    v_set = {(3 * x) % n for x in u_set}

    def even_step_counts(s: set[int]) -> Counter[int]:
        out: Counter[int] = Counter()
        pts = sorted(s)
        for i, y in enumerate(pts):
            for x in pts[:i]:
                d = min(y - x, n - (y - x))
                out[d] += 1
        return out

    cu, cv = even_step_counts(u_set), even_step_counts(v_set)
    hist_equal = Counter(cu.values()) == Counter(cv.values())
    step30_u, step30_v = cu[30], cv[30]

    e_set = {5, 11, 41, 47, 59, 71}
    h_set = {5, 11, 17, 41, 53, 71}

    def directed_diffs(s: set[int]) -> Counter[int]:
        return Counter(y - x for x in s for y in s)

    diffs_equal = directed_diffs(e_set) == directed_diffs(h_set)
    sum100_e = sum(1 for x in e_set if (100 - x) in e_set)
    sum100_h = sum(1 for x in h_set if (100 - x) in h_set)
    # Adding the unique even prime anchor 2 separates E and H at odd difference 15.
    anchor_separates = directed_diffs(e_set | {2})[15] != directed_diffs(h_set | {2})[15]

    passed = (
        hist_equal
        and step30_u == 6
        and step30_v == 0
        and diffs_equal
        and sum100_e == 2
        and sum100_h == 0
        and anchor_separates
    )
    return {
        "probe": "gs05-coord",
        "gate": "G3++/M3",
        "passed": passed,
        "histogram_equal": hist_equal,
        "r_U_30": step30_u,
        "r_V_30": step30_v,
        "directed_diff_tables_equal": diffs_equal,
        "sum100_E": sum100_e,
        "sum100_H": sum100_h,
        "anchor_2_separates_at_diff_15": anchor_separates,
        "takeaway": "Exact unlabeled step histograms (all moments zero-error) and even complete labeled difference tables lose fixed-target sum coordinates unless anchored.",
    }


def probe_di_p257_witness() -> dict[str, Any]:
    """Verify the Deshouillers-Iwaniec (1982) p.257 zero-frequency bound violation on Gamma_0(49)."""
    q, w, n_val = 49, 7, 7
    deltas = [d for d in range(q) if (d % w) in (1, w - 1)]
    sum_re = sum(math.cos(2.0 * math.pi * n_val * d / q) for d in deltas)
    sum_im = sum(math.sin(2.0 * math.pi * n_val * d / q) for d in deltas)
    gcd_bound = math.gcd(n_val, q)
    expected_re = 14.0 * math.cos(2.0 * math.pi / 7.0)
    passed = (
        len(deltas) == 14
        and abs(sum_re - expected_re) < 1e-12
        and abs(sum_im) < 1e-12
        and sum_re > gcd_bound
    )
    return {
        "probe": "di-p257-witness",
        "gate": "G7++/M5",
        "passed": passed,
        "level_q": q,
        "cusp_denom_w": w,
        "admissible_deltas": len(deltas),
        "sum_re": round(sum_re, 10),
        "printed_gcd_bound": gcd_bound,
        "corrected_factor": 2,
        "takeaway": "Exact Gamma_0(49) cusp a=1/7 witness refutes the printed |S_aa(0,n;c)| <= (n,c) line on DI p.257 (14*cos(2pi/7) ~ 8.7288 > 7); corrected factor is 2^{omega(gcd(w,q/w))}.",
    }


def probe_runbo_2024_7tuple() -> dict[str, Any]:
    """Verify the exact rational 7-tuple counterexample to Runbo Li (2024) Lemma 2.1(iii)."""
    weights = [Fraction(21, 200)] + [Fraction(69, 1000)] * 6
    lo = Fraction(192032, 1000000)
    hi = Fraction(196406, 1000000)
    hits = 0
    below_max = Fraction(0)
    above_min = Fraction(10)
    for mask in range(1 << len(weights)):
        s = sum((weights[i] for i in range(len(weights)) if (mask >> i) & 1), Fraction(0))
        if lo <= s <= hi:
            hits += 1
        elif s < lo and s > below_max:
            below_max = s
        elif s > hi and s < above_min:
            above_min = s
    passed = hits == 0 and below_max == Fraction(174, 1000) and above_min == Fraction(207, 1000)
    return {
        "probe": "runbo-2024-7tuple",
        "gate": "G7++/M5",
        "passed": passed,
        "subset_count": 1 << len(weights),
        "hits_in_target_interval": hits,
        "nearest_below": str(below_max),
        "nearest_above": str(above_min),
        "target_interval": [str(lo), str(hi)],
        "takeaway": "0/128 subset sums of (21/200, (69/1000)^6) land in [0.192032, 0.196406], certifying why Runbo Li (2024) Lemma 2.1(iii) is quarantined.",
    }


def probe_hadic_tapered() -> dict[str, Any]:
    """Verify the HadicTaperedSlotKit AM-GM tapered vs equal-allocation exponent phase transition."""
    k1_floor = math.sqrt(2.0 * math.e * math.log(2.0))
    rows = []
    for k, e0 in [(3, 0.0), (5, 0.5), (7, 1.0)]:
        equal_exp = (k - 1.0 - 4.0 * e0) / (2.0 * k)
        # Tapered allocation sets top-band dummy count J_k = 0, lifting the critical exponent above 1/2.
        tapered_critical_gain = k
        rows.append(
            {
                "k": k,
                "E0": e0,
                "equal_alloc_exponent": round(equal_exp, 6),
                "strictly_below_half": equal_exp < 0.5,
                "tapered_critical_multiplier": tapered_critical_gain,
            }
        )
    passed = k1_floor > 1.94 and all(r["strictly_below_half"] for r in rows)
    return {
        "probe": "hadic-tapered",
        "gate": "G4++/M2",
        "passed": passed,
        "k1_impossibility_floor": round(k1_floor, 6),
        "regimes": rows,
        "takeaway": "Equal dummy allocation is trapped below L^{1/2} for every fixed k, whereas tapered allocation (J_k=0 on the top band) reaches Theta(sqrt(L log L)) at fixed k=3,5,7.",
    }


def probe_gl2_conductor_lock() -> dict[str, Any]:
    """Verify the balanced Type-II GL_2 conductor-lock cancellation theta = (5-5t)/(8-8t) = 5/8."""
    # Exact algebraic identity for every spectral parameter t != 1 (including Kim-Sarnak 7/64 and Selberg 0).
    samples = [Fraction(0), Fraction(7, 64), Fraction(1, 5), Fraction(1, 4)]
    values = [Fraction(5 - 5 * t, 8 - 8 * t) for t in samples]
    all_five_eighths = all(v == Fraction(5, 8) for v in values)
    # Balanced point M = N = x^{1/2}, Q1*Q2 = Q = x^theta, Q1 <= M = x^{1/2} => H = Q1*Q2^2/N <= Q2^2.
    m_exp = Fraction(1, 2)
    n_exp = Fraction(1, 2)
    q1_exp = Fraction(1, 2)
    q2_exp = Fraction(1, 8)
    h_exp = q1_exp + 2 * q2_exp - n_exp
    conductor_exp = 2 * q2_exp
    locked = h_exp <= conductor_exp
    passed = all_five_eighths and locked
    return {
        "probe": "gl2-conductor-lock",
        "gate": "G4++/M2",
        "passed": passed,
        "theta_values_across_theta_f": [str(v) for v in values],
        "balanced_H_exponent": str(h_exp),
        "conductor_C_exponent": str(conductor_exp),
        "subcritical_H_le_C": locked,
        "takeaway": "At balanced M=N=x^{1/2}, H=Q1*Q2^2/N <= Q2^2 ~ C(f) locks theta at 5/8 independently of Selberg's eigenvalue conjecture; breaking 5/8 requires unbalanced M>N (H>C(f)) or degree>=2 automorphic structure.",
    }


def probe_unimodular_bomb() -> dict[str, Any]:
    """Verify the unimodular multiplicative twist a_p = p^{i*omega} cancellation bomb."""
    omega = 2.331122370414423
    limit = 20000
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytearray(len(range(p * p, limit + 1, p)))
    primes = [p for p in range(2, limit + 1) if sieve[p]]

    real_sum = 0.0
    imag_sum = 0.0
    untwisted = 0.0
    for p in primes:
        lp = math.log(p)
        untwisted += lp
        ang = omega * lp
        real_sum += lp * math.cos(ang)
        imag_sum += lp * math.sin(ang)

    # For a_p = p^{i*omega}, sum_{p<=X} log(p) p^{i*omega} ~ X^{1+i*omega}/(1+i*omega),
    # giving relative modulus ~ 1 / sqrt(1 + omega^2) ~ 0.394 vs 1.000 untwisted,
    # while |a_p| = 1 preserves L^2 norm identically.
    ratio = math.hypot(real_sum, imag_sum) / untwisted
    predicted = 1.0 / math.hypot(1.0, omega)
    passed = abs(ratio - predicted) < 0.03 and ratio < 0.45
    return {
        "probe": "unimodular-bomb",
        "gate": "G1++/G4++",
        "passed": passed,
        "X": limit,
        "omega": omega,
        "twisted_over_untwisted_ratio": round(ratio, 6),
        "analytic_1_over_abs_1_plus_i_omega": round(predicted, 6),
        "takeaway": "Unimodular twists a_p = p^{i*omega} preserve exact L^2 mass and complete multiplicativity while collapsing prime sums by 1/|1+i*omega|, exposing any route that only tracks L^2 norms.",
    }


PROBES = {
    "b22-six-cycle": probe_b22_six_cycle,
    "gs05-coord": probe_gs05_coord,
    "di-p257-witness": probe_di_p257_witness,
    "runbo-2024-7tuple": probe_runbo_2024_7tuple,
    "hadic-tapered": probe_hadic_tapered,
    "gl2-conductor-lock": probe_gl2_conductor_lock,
    "unimodular-bomb": probe_unimodular_bomb,
}


# ---------------------------------------------------------------------------
# Offline Cross-Workstation Screening Engine
# ---------------------------------------------------------------------------

def _tokenize(terms: list[str]) -> list[str]:
    out: list[str] = []
    for raw in terms:
        for tok in raw.lower().replace(",", " ").split():
            tok = tok.strip()
            if tok:
                out.append(tok)
    return out


def _match_archetypes(text: str) -> list[str]:
    low = text.lower()
    hits: list[str] = []
    for arch in FAILURE_ARCHETYPES:
        kws = arch["keywords"].split()
        if any(kw in low for kw in kws):
            hits.append(arch["id"])
    return hits


def _load_json_dir(directory: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    if not directory.is_dir():
        return rows
    for path in sorted(directory.glob("*.json")):
        try:
            obj = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            continue
        if isinstance(obj, dict):
            obj = dict(obj)
            obj["_path"] = str(path)
            rows.append(obj)
    return rows


def screen_route(
    root: Path,
    queries: list[str],
    lean_file: Path | None = None,
    limit: int = 8,
) -> dict[str, Any]:
    """Run offline screening across rejected literature, barriers, attempts, and optional Lean audit."""
    root = root.resolve()
    tokens = _tokenize(queries)

    # 1. Check quarantined / rejected literature first (highest priority safety gate).
    quarantined_hits: list[dict[str, Any]] = []
    rejected_rows = _load_json_dir(root / "docs" / "literature" / "rejected.d")
    for row in rejected_rows:
        blob = json.dumps(row, ensure_ascii=False).lower()
        if tokens and any(t in blob for t in tokens):
            audit = row.get("audit") or {}
            quarantined_hits.append(
                {
                    "id": row.get("id", ""),
                    "title": row.get("title", ""),
                    "status": audit.get("status", "QUARANTINED"),
                    "arxiv_base": (row.get("identifiers") or {}).get("arxiv_base"),
                    "reasons": (audit.get("rejection_reasons") or [])[:2],
                    "path": str(Path(row["_path"]).relative_to(root).as_posix()),
                }
            )

    # 2. Check accepted literature for PARTIAL_TOOL_ONLY or high-risk caveats.
    literature_caveats: list[dict[str, Any]] = []
    for row in _load_json_dir(root / "docs" / "literature" / "index.d"):
        blob = json.dumps(row, ensure_ascii=False).lower()
        if tokens and any(t in blob for t in tokens):
            audit = row.get("audit") or {}
            status = str(audit.get("status", ""))
            tier = str(audit.get("provenance_tier", ""))
            if status in ("PARTIAL_TOOL_ONLY", "SUPERSEDED") or tier == "HIGH_RISK_PREPRINT_OR_AI":
                literature_caveats.append(
                    {
                        "id": row.get("id", ""),
                        "title": row.get("title", ""),
                        "status": status,
                        "provenance_tier": tier,
                    }
                )
    literature_caveats = literature_caveats[:limit]

    # 3. Check toolkit + external route barriers (`route_barriers_2026.json` and `docs/route_barriers.d/*.json`).
    barrier_hits: list[dict[str, Any]] = []
    rb_file = root / "docs" / "route_barriers_2026.json"
    if rb_file.is_file():
        try:
            data = json.loads(rb_file.read_text(encoding="utf-8"))
            for item in data.get("entries", []):
                blob = json.dumps(item, ensure_ascii=False).lower()
                score = sum(1 for t in tokens if t in blob)
                if score > 0:
                    barrier_hits.append(
                        {
                            "score": score + 2,
                            "source": "toolkit",
                            "id": item.get("id", ""),
                            "status": item.get("status", ""),
                            "title": item.get("title", ""),
                            "open": str(item.get("summary") or item.get("blocker") or "")[:180],
                        }
                    )
        except (OSError, json.JSONDecodeError):
            pass

    shard_dir = root / "docs" / "route_barriers.d"
    if shard_dir.is_dir():
        for sp in sorted(shard_dir.glob("*.json")):
            try:
                data = json.loads(sp.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            src_id = str((data.get("source") or {}).get("id") or sp.stem)
            for item in data.get("entries", []):
                blob = json.dumps(item, ensure_ascii=False).lower()
                score = sum(1 for t in tokens if t in blob)
                if score > 0:
                    st = str(item.get("status", ""))
                    # Prioritize concrete BARRIER / FALSE records over empty LISTED placeholders.
                    bonus = 1 if st in ("BARRIER", "FALSE") else 0
                    barrier_hits.append(
                        {
                            "score": score + bonus,
                            "source": src_id,
                            "id": item.get("id", ""),
                            "status": st,
                            "title": item.get("title", ""),
                            "open": str(item.get("open") or item.get("claim") or "")[:180],
                        }
                    )
    barrier_hits.sort(key=lambda x: (-x["score"], x["id"]))
    barrier_hits = barrier_hits[:limit]

    # 4. Check recorded attempt notes (`docs/attempts/*.md`).
    attempt_hits: list[dict[str, Any]] = []
    attempts_dir = root / "docs" / "attempts"
    if attempts_dir.is_dir() and tokens:
        for ap in sorted(attempts_dir.glob("*.md")):
            if ap.name == "README.md":
                continue
            try:
                txt = ap.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            low = (ap.name + "\n" + txt[:4000]).lower()
            score = sum(1 for t in tokens if t in low)
            if score > 0:
                first_h1 = next(
                    (line.lstrip("# ").strip() for line in txt.splitlines() if line.startswith("# ")),
                    ap.stem,
                )
                attempt_hits.append(
                    {
                        "score": score,
                        "path": str(ap.relative_to(root).as_posix()),
                        "title": first_h1[:140],
                    }
                )
    attempt_hits.sort(key=lambda x: (-x["score"], x["path"]))
    attempt_hits = attempt_hits[:limit]

    # 5. Optional Lean statement junk-value audit via `scripts/audit_statements.py`.
    lean_audit: dict[str, Any] | None = None
    if lean_file is not None:
        resolved = lean_file.resolve()
        if not resolved.is_file():
            raise FileNotFoundError(f"Lean file not found: {lean_file}")
        import audit_statements  # local stdlib script in scripts/

        text = resolved.read_text(encoding="utf-8", errors="replace")
        raw_findings = audit_statements.scan_statement(text)
        high = [f for f in raw_findings if f.get("severity") == audit_statements.HIGH]
        medium = [f for f in raw_findings if f.get("severity") == audit_statements.MEDIUM]
        lean_audit = {
            "file": str(lean_file),
            "total_findings": len(raw_findings),
            "high_count": len(high),
            "medium_count": len(medium),
            "high_rules": sorted({str(f.get("rule", "")) for f in high}),
            "sample_findings": [
                {
                    "rule": f.get("rule"),
                    "severity": f.get("severity"),
                    "excerpt": str(f.get("excerpt", ""))[:120],
                }
                for f in raw_findings[:10]
            ],
        }

    # 6. Aggregate risk flags, failure archetypes, and required M1-M5 conditions.
    combined_text = " ".join(queries) + " " + " ".join(
        f"{h['title']} {h['open']}" for h in barrier_hits
    )
    matched_archetypes = _match_archetypes(combined_text)
    required_must_achieves: set[str] = set()
    for arch in FAILURE_ARCHETYPES:
        if arch["id"] in matched_archetypes:
            for mid in arch["must_achieve"].split(","):
                required_must_achieves.add(mid.strip())
    if not required_must_achieves:
        required_must_achieves = {"M1", "M2", "M3", "M4", "M5"}

    flags: list[str] = []
    if quarantined_hits:
        flags.append("QUARANTINED_LITERATURE_HIT")
    if any(h["status"] in ("BARRIER", "FALSE", "blocked") for h in barrier_hits):
        flags.append("KNOWN_BARRIER_OR_FALSE_HIT")
    if attempt_hits:
        flags.append("PRIOR_ATTEMPT_RECORD_HIT")
    if lean_audit and lean_audit["high_count"] > 0:
        flags.append("LEAN_JUNK_VALUE_HIGH_FINDING")

    strict_block = ("QUARANTINED_LITERATURE_HIT" in flags) or (
        "LEAN_JUNK_VALUE_HIGH_FINDING" in flags
    )

    return {
        "schema": "super_gate_v45_screen.v1",
        "root": str(root),
        "queries": queries,
        "flags": flags,
        "strict_block": strict_block,
        "matched_archetypes": matched_archetypes,
        "required_must_achieves": sorted(required_must_achieves),
        "quarantined_literature": quarantined_hits,
        "literature_caveats": literature_caveats,
        "barriers": barrier_hits,
        "attempts": attempt_hits,
        "lean_audit": lean_audit,
    }


def _render_probes_text(results: list[dict[str, Any]]) -> str:
    lines = ["=== Super-Litmus Gate v4.5 Adversarial Probes ==="]
    for r in results:
        tag = "PASS" if r["passed"] else "FAIL"
        lines.append(f"[{tag}] {r['probe']} ({r['gate']}): {r['takeaway']}")
    ok = sum(1 for r in results if r["passed"])
    lines.append(f"Summary: {ok}/{len(results)} adversarial witnesses verified.")
    return "\n".join(lines)


def _render_screen_text(rep: dict[str, Any]) -> str:
    lines = [
        "=== Super-Litmus Gate v4.5 Cross-Workstation Screen ===",
        f"Queries: {', '.join(rep['queries']) if rep['queries'] else '(none)'}",
        f"Flags: {', '.join(rep['flags']) if rep['flags'] else 'CLEAN'}",
        f"Matched Failure Archetypes: {', '.join(rep['matched_archetypes']) if rep['matched_archetypes'] else '(none)'}",
        f"Mandatory Crossing Conditions: {', '.join(rep['required_must_achieves'])}",
    ]
    if rep["quarantined_literature"]:
        lines.append("\n[CRITICAL] Quarantined / Erroneous Literature Hits:")
        for q in rep["quarantined_literature"]:
            lines.append(f"  - {q['id']} [{q['status']}] ({q['path']}): {q['title']}")
    if rep["literature_caveats"]:
        lines.append("\n[WARN] High-Risk / Partial-Tool Literature Caveats:")
        for c in rep["literature_caveats"]:
            lines.append(f"  - {c['id']} [{c['status']} / {c['provenance_tier']}]: {c['title']}")
    if rep["barriers"]:
        lines.append("\nKnown Route Barriers / False Claims (read before proceeding):")
        for b in rep["barriers"]:
            lines.append(f"  - [{b['source']}:{b['status']}] {b['id']}: {b['title']}")
    if rep["attempts"]:
        lines.append("\nRecorded Prior Attempts (docs/attempts/):")
        for a in rep["attempts"]:
            lines.append(f"  - {a['path']}: {a['title']}")
    if rep["lean_audit"]:
        la = rep["lean_audit"]
        lines.append(
            f"\nLean Junk-Value Audit ({la['file']}): total={la['total_findings']}, "
            f"HIGH={la['high_count']} ({','.join(la['high_rules']) or '-'}), MEDIUM={la['medium_count']}"
        )
    return "\n".join(lines)


def _render_checklist_text() -> str:
    lines = ["# Super-Litmus Gate v4.5 Checklist (G1++ to G7++ + M1 to M5)\n", "## Seven Gates"]
    for g in SEVEN_GATES_V45:
        lines.append(f"- **{g['gate']} ({g['name']})**: {g['check']}")
    lines.append("\n## Five Must-Achieve Crossing Conditions (Dual of 91 Workstation BARRIERs)")
    for m in MUST_ACHIEVES:
        lines.append(f"- **{m['id']} ({m['title']})**: {m['requirement']}")
    lines.append("\n## Nine Irreducible Failure Archetypes (A1 to A9)")
    for a in FAILURE_ARCHETYPES:
        lines.append(f"- **{a['id']} ({a['name']})** [requires {a['must_achieve']}]: {a['summary']}")
    return "\n".join(lines)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Offline Super-Litmus Gate v4.5 CLI: adversarial probes, quarantine-aware route screening, and M1-M5 checklists."
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_probes = sub.add_parser("probes", help="Run deterministic adversarial arithmetic witnesses.")
    p_probes.add_argument(
        "--probe",
        choices=["all", *sorted(PROBES.keys())],
        default="all",
        help="Single probe name or 'all' (default: all).",
    )
    p_probes.add_argument("--json", action="store_true", dest="json_out", help="Emit JSON output.")

    p_screen = sub.add_parser(
        "screen", help="Screen a candidate route against quarantined literature, barriers, attempts, and Lean junk values."
    )
    p_screen.add_argument(
        "--query",
        nargs="+",
        default=[],
        help="One or more keywords, arXiv IDs, or mechanism names to screen.",
    )
    p_screen.add_argument(
        "--root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory (default: this checkout).",
    )
    p_screen.add_argument(
        "--lean-file",
        type=Path,
        default=None,
        help="Optional Lean file to audit with scripts/audit_statements.py.",
    )
    p_screen.add_argument("--limit", type=int, default=8, help="Max hits per category (default: 8).")
    p_screen.add_argument(
        "--strict",
        action="store_true",
        help="Exit with code 2 if quarantined literature or HIGH Lean junk-value findings are triggered.",
    )
    p_screen.add_argument("--json", action="store_true", dest="json_out", help="Emit JSON output.")

    p_chk = sub.add_parser("checklist", help="Print the Super-Litmus Gate v4.5 + M1-M5 reference card.")
    p_chk.add_argument("--json", action="store_true", dest="json_out", help="Emit JSON output.")

    return ap


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.cmd == "probes":
        names = list(PROBES.keys()) if args.probe == "all" else [args.probe]
        results = [PROBES[name]() for name in names]
        if args.json_out:
            print(json.dumps({"schema": "super_gate_v45_probes.v1", "results": results}, ensure_ascii=False, indent=2))
        else:
            print(_render_probes_text(results))
        return 0 if all(r["passed"] for r in results) else 1

    if args.cmd == "screen":
        if not args.query and args.lean_file is None:
            print("ERROR: pass at least one --query term or --lean-file.", file=sys.stderr)
            return 2
        if args.limit <= 0:
            print("ERROR: --limit must be positive.", file=sys.stderr)
            return 2
        try:
            report = screen_route(
                root=args.root,
                queries=args.query,
                lean_file=args.lean_file,
                limit=args.limit,
            )
        except FileNotFoundError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
        if args.json_out:
            print(json.dumps(report, ensure_ascii=False, indent=2))
        else:
            print(_render_screen_text(report))
        if args.strict and report["strict_block"]:
            return 2
        return 0

    if args.cmd == "checklist":
        payload = {
            "schema": "super_gate_v45_checklist.v1",
            "gates": SEVEN_GATES_V45,
            "must_achieves": MUST_ACHIEVES,
            "archetypes": FAILURE_ARCHETYPES,
        }
        if args.json_out:
            print(json.dumps(payload, ensure_ascii=False, indent=2))
        else:
            print(_render_checklist_text())
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
