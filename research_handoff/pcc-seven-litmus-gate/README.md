# PCC Seven-Litmus Gate Kit v3.0 (2-Minute Pre-Flight & 5-Second Arithmetic X-Ray)

> **Tier-3 Research Handoff Notice**: This directory contains pre-flight falsification documentation and a numerical/finite-model diagnostic CLI (`pcc_xray.py`) for ordinary $\zeta$-RH pair-correlation (PCC) and parity-wall research. It is **not** part of the Tier-1 certified Lean core, does not assert Lean formalization of asymptotic analytic estimates, and makes no claim of resolving PCC, $m_* = 0$, or $\nu_{\rm s}([1, 1.02]) = 0$. See [`docs/research/PCC_PARITY_WALL_AND_SEVEN_LITMUS_GATE.md`](../../docs/research/PCC_PARITY_WALL_AND_SEVEN_LITMUS_GATE.md) and [`docs/attribution.d/pcc_xray.md`](../../docs/attribution.d/pcc_xray.md) for scope and attribution.

A lightweight, portable falsification toolkit for screening new analytic number theory / pair correlation (PCC: $\alpha > 1$, $m_* = 0$, continuous singular spectrum $\nu_{\rm s}([1, 1.02]) = 0$, breaking the Selberg Parity Wall) ideas **before** committing to full proofs or Lean formalizations.

**What's New in v3.0**:
- **New `holomorphic-compress` Subcommand (Gate 4+, $\mathcal H_1 = \mathcal H_\infty$)**: Implements the smooth $C^\infty$ dyadic-shell compression check ($O(1/n)$ quadratic cost, $O(1/n^2)$ empty-table cost) and **HARD KILLS** mock models that attach independent $u > 1$ high-frequency noise while flagging forward schemes that stop at mere subcritical compressibility without new $u \ge 1$ joint inner products.
- **New `fourblock-reflect` Subcommand (Gate 1+/2+/3+)**: Encodes both the **G2+ four-block parity baseline** (hard-killing forward proposals confined to total length $\le 1.03$ + ordinary/single-root positivity) and the **exact reflection conflict** at $D_* = R+N-2Q$ / $d_* = 1+2\tau_--\lambda_+ \in (1.1766, 1.1978)$ with Hall matrix counting and a smooth $C^\infty$ bottom-right integral witness.
- **Parity-Wall Priority Guardrail (Gate 6+)**: Separates structural attacks on the parity wall & continuous singular spectrum from pure decimal-place constant polishing.
- **Preserved Core Checks**: `unimodular-bomb` ($a_p \to 1$), unbiased 8-draw semiprime G2 control, exact `haar116` peak $h\alpha \to 0.37100965$, major-arc leakage scanner, lattice-zero bomb, and black-box audit.

## Package Contents

- [`SHARE_BRIEF.md`](./SHARE_BRIEF.md) — One-page Chinese overview & quick sharing brief (v3.0, self-contained).
- [`SEVEN_LITMUS_GATE.md`](./SEVEN_LITMUS_GATE.md) — Full v3.0 7-Gate Pre-Flight Protocol (Beurling/Reflection, Parity/Four-Block Baseline, Lattice-Zero/Reflection Chain, Black-Box/$\mathcal H_1=\mathcal H_\infty$ Compression, $\mathbb F_q[t]$ X-Ray, GUE/HL Prophet + Priority Guardrail, Real-Prime Autopsy), historical calibration table, $\mathbb F_q[t] \leftrightarrow \mathbb Z$ cheat sheet, and copy-pasteable v3.0 pre-flight scorecard.
- [`pcc_xray.py`](./pcc_xray.py) — Standalone Python 3 CLI + importable API (requires Python 3.10+ and NumPy; runs in ~2 seconds).

## Quick Start

Requires Python 3.10+ and `numpy`. From the repository root:

```bash
# 1. Full ~2-second v3.0 benchmark across all 7 modules
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py demo

# 2. Gate 4+: Supercritical holomorphic compression H_1=H_infty check
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py holomorphic-compress --ns 4,16,64

# 3. Gate 1+/2+/3+: Four-block parity floor & reflection conflict check
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py fourblock-reflect --taumin 0.5983 --lmax 1.02

# 4. X-ray any pair kernel Psi(tau) (built-in or custom NumPy formula in tau)
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py kernel --name haar116 --T 400 --H 50
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py kernel --expr "4*maximum(1-tau,0)-maximum(2-tau,0)" --taumax 2.0 --T 800 --H 100

# 5. Scan small-denominator major-arc leakage (catches smooth-function hallucinations)
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py major-arcs --mode sqf_opp --shifts 1,2,3,4,6 --maxq 8
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py major-arcs --mode primes --shifts 2,4,6,12 --maxq 8

# 6. Lattice-Zero Bomb harmonic check (alpha = 1, 2, 3, 4)
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py lattice-bomb --eps 0.05 --N 400 --harmonics 1,2,3,4

# 7. Black-Box adapter conservation & row-only dichotomy check
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py blackbox --size 40 --bw 5

# 8. Unimodular a_p -> 1 perturbation bomb (Gate 1+/4+)
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py unimodular-bomb --T 800 --H 100 --b 0.1
```

## Python API Usage

```python
import numpy as np
from pcc_xray import (
    xray_kernel,
    unimodular_bomb_test,
    holomorphic_compression_test,
    fourblock_reflect_test,
    scan_major_arcs,
    lattice_bomb_test,
    blackbox_audit,
)

holomorphic_compression_test(ns=(4, 16, 64))
fourblock_reflect_test(tau_min=0.5983, lambda_max=1.02)
xray_kernel(
    lambda tau: np.where(tau < 1, 1.0, np.where(tau < 2, -1.0, 0.0)),
    tau_max=2.0,
    T=400,
    H=50,
    label="step_diff",
)
```
