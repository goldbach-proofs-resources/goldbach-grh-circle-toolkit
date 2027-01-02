# Super-Litmus Gate v4.5: Cross-Workstation Failure Anatomy, Positive Distillation, and Five Must-Achieve Crossing Conditions

> **Scope & Honesty Notice**: This research synthesis distills public barrier ledgers, recorded task attempts, audited literature digests, and pure-Mathlib Lean 4.36.0 obstruction kits already in this repository into a unified pre-flight screening protocol (**Super-Litmus Gate v4.5**: Seven Hard Gates `G1++`–`G7++` + Five Must-Achieve Crossing Conditions `M1`–`M5`) paired with the offline verification CLI [`scripts/super_gate_xray.py`](../../scripts/super_gate_xray.py). Every claim strictly distinguishes **Tier-1 Lean 4.36.0 pure-Mathlib theorems**, **Tier-2 exact finite/rational counterexamples**, **Tier-3 paper arguments**, and **Tier-4 unrefereed 2026 preprints**. Ordinary $\zeta$-RH pair correlation ($\alpha > 1$), elimination of continuous singular spectrum, and fixed-$N$ binary Goldbach remain open.

---

## 1. Complete Failure Anatomy: Nine Irreducible Failure Archetypes (A1–A9)

Auditing all **394 entries** of the pinned external failure ledger [`goldbach-frontier.json`](../route_barriers.d/goldbach-frontier.json) (commit `b9a1090c`: `130 FALSE`, `103 UNPROVED`, `91 BARRIER`, `43 LISTED`, `24 SUPERSEDED`, `2 LOSS`, `1 NOT APPLICABLE AS STATED`) alongside [`route_barriers_2026.json`](../route_barriers_2026.json) (`B01`–`B14`, `C01`, `P01`–`P04`), [`docs/attempts/`](../attempts/README.md), [`docs/literature/`](../literature/README.md) (including `rejected.d/`), and Tier-1 obstruction kits collapses hundreds of blocked attempts into **9 mutually exclusive failure archetypes** (exact 394/394 partition of `goldbach-frontier.json`):

| Archetype | Root Obstruction Mechanism | `goldbach-frontier.json` Count | Representative Repository Evidence |
| :--- | :--- | :---: | :--- |
| **A1** | **Sieve / Buchstab / LP-Dual Parity Wall** | **32** | [`PARITY_BARRIERS_AND_2026_ROUTES.md`](./PARITY_BARRIERS_AND_2026_ROUTES.md), [`2026-12-15-joint-selberg-marginals.md`](../attempts/2026-12-15-joint-selberg-marginals.md), [`RamareParityIdentityKit.lean`](../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) |
| **A2** | **Carrier Mimic / Marginal Freedom / Coordinate Blindness** | **18** | [`2026-12-15-mixed-moduli-semiprime-tests.md`](../attempts/2026-12-15-mixed-moduli-semiprime-tests.md), [`2026-12-16-b22-separated-six-cycle.md`](../attempts/2026-12-16-b22-separated-six-cycle.md), [`2026-12-16-gs05-fixed-target.md`](../attempts/2026-12-16-gs05-fixed-target.md), [`2026-12-15-fixed-deficit-kernel.md`](../attempts/2026-12-15-fixed-deficit-kernel.md) |
| **A3** | **Fixed-Shift / Averaging / Scale-Descent / Entropy Non-Transfer** | **27** | [`hughes-2026-two-point-chowla-shifted-primes.md`](../literature/digests/hughes-2026-two-point-chowla-shifted-primes.md), [`openai-2026-ordinary-two-point-chowla-elliott.md`](../literature/digests/openai-2026-ordinary-two-point-chowla-elliott.md), [`bai-2026-parity-shifted-primes-overlap.md`](../literature/digests/bai-2026-parity-shifted-primes-overlap.md), [`2026-12-08-hadic-tapered-slot-threshold.md`](../attempts/2026-12-08-hadic-tapered-slot-threshold.md) |
| **A4** | **Premature Absolute Values / Unsigned Moments / PSD Splits / Single-Stage $L^2$-CS Walls** *(largest cause: 22.8%)* | **90** | [`ReflectionParityGramKit.lean`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean), [`CayleyCompressionObstructionKit.lean`](../../lean/GoldbachCircleToolkit/CayleyCompressionObstructionKit.lean), [`ParityDilationObstructionKit.lean`](../../lean/GoldbachCircleToolkit/ParityDilationObstructionKit.lean), [`PolynomialMomentBarrierKit.lean`](../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean), [`2026-12-16-triangle-log-saving-v1.md`](../attempts/2026-12-16-triangle-log-saving-v1.md) |
| **A5** | **Kloosterman / Dispersion / Trace-Function / Level-of-Distribution Walls** | **52** | [`ROMANOFF_SIEVE_GL2_BARRIERS.md`](./ROMANOFF_SIEVE_GL2_BARRIERS.md), [`runbo-li-2026-primes-ap-multilinear.json`](../literature/rejected.d/runbo-li-2026-primes-ap-multilinear.json), [`2026-12-09-kloosterman-bilinear-short-orbits.md`](../attempts/2026-12-09-kloosterman-bilinear-short-orbits.md) |
| **A6** | **Bohr / Digit / Convex-Lift / Additive-Combinatorics Structure Walls** | **51** | [`2026-12-17-friable-energy-digit-obstruction.md`](../attempts/2026-12-17-friable-energy-digit-obstruction.md), `F-EXP-100`, `F-Y9-001`–`005` |
| **A7** | **Algebraic / GRH-Proof Mining / CM / Function-Field Non-Transfer** | **42** | `F-GRH-001`–`002`, `F-SN-028/034/036/048/052/076`, `F-EXP-080` |
| **A8** | **Grid LP / Center-Point Quadrature / Constant Inversion Traps** | **50** | [`2026-12-09-red2-semiprime-tail-budget.md`](../attempts/2026-12-09-red2-semiprime-tail-budget.md), [`runbo-li-2024-chen-goldbach-ii.json`](../literature/rejected.d/runbo-li-2024-chen-goldbach-ii.json), `F-EXP-045/046/095` |
| **A9** | **Formalization Junk-Value / Vacuity / Print Errata Traps** | **32** | [`JunkValueKit.lean`](../../lean/GoldbachCircleToolkit/JunkValueKit.lean), [`DIZeroFrequencyPrintRefuteKit.lean`](../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean), `F-LEAN-001`–`032` |

---

## 2. Positive Gold Distilled from Failures

Every blocked route above leaves behind sharper positive invariants, exact counterexample probes, or reusable Lean theorems:

1. **Balanced Type-II $\mathrm{GL}_2$ Conductor Lock (`ROMANOFF_SIEVE_GL2_BARRIERS.md` Part III)**: At the balanced point $M = N = x^{1/2}$ with $Q_1 \le M$, the dual length satisfies $H = Q_1 Q_2^2 / N \le Q_2^2 \asymp C(f)$, locking the distribution level at $\theta = (5 - 5\theta_f)/(8 - 8\theta_f) = 5/8$ independently of Selberg's eigenvalue conjecture ($\theta_f$ cancels identically). This isolates the only two structural exits: (a) unbalanced $M > N$ pushing $H > C(f)$ into supercritical decay, or (b) degree $\ge 2$ automorphic structure prior to Kuznetsov.
2. **AM–GM Tapered Dummy Allocation Phase Transition ([`HadicTaperedSlotKit.lean`](../../lean/GoldbachCircleToolkit/HadicTaperedSlotKit.lean))**: Setting top-band dummies $J_k = 0$ and concentrating dummies on small-prime bands lets fixed $k \in \{3, 5, 7\}$ surpass the equal-allocation $L^{1/2}$ ceiling to reach $\Theta(\sqrt{L\log L})$.
3. **Cross-Fiber Cancellation & 3-Layer $z = N^{5/18}$ Parity Bridge ([`ReflectionParityGramKit.lean`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean), [`ParityDilationObstructionKit.lean`](../../lean/GoldbachCircleToolkit/ParityDilationObstructionKit.lean), [`BalancedMinorArcGramKit.lean`](../../lean/GoldbachCircleToolkit/BalancedMinorArcGramKit.lean))**: Numerical diagnostics in [`2026-12-08-parity-dilation-rank1-and-primitive-char-barriers.md`](../attempts/2026-12-08-parity-dilation-rank1-and-primitive-char-barriers.md) show 91%–94% of $\mu$-cancellation lives strictly across fibers; meanwhile $z = N^{5/18}$ formally eliminates all $\Omega \ge 4$ complements via $2P_1 = C - L - 2P_3$ with $+0.2844 M$ TWF margin, isolating $k = 1$ post-CS off-diagonal $G_{\rm off}$ in Zone 2 as a concrete non-degenerate target.
4. **Sharp Adaptive & Rigid Diagnostics**: Adaptive signed probes ($S_g$ in [`2026-12-15-mixed-moduli-semiprime-tests.md`](../attempts/2026-12-15-mixed-moduli-semiprime-tests.md)) immediately separate mixed-moduli pure-composite sets by $-(\log 2 + o(1))U$; exact joint divisor-square rigidity in [`2026-12-15-joint-selberg-marginals.md`](../attempts/2026-12-15-joint-selberg-marginals.md) proves $J/Q \le 1/2 + o(1)$; and the nudged-zero real-prime world `BN` in [`2026-12-16-triangle-log-saving-v1.md`](../attempts/2026-12-16-triangle-log-saving-v1.md) provides a razor-sharp ordinary-$\zeta$-RH test bench.
5. **Exact LP Shadow Prices & Moment-Bypass Exemplars**: `F-EXP-022/051/090` show a one-sided lower bound of 52%–70% of the restricted three-prime model (`P3`) suffices to cross exceptional-set exponent $0.1$, while [`2026-12-09-kloosterman-bilinear-short-orbits.md`](../attempts/2026-12-09-kloosterman-bilinear-short-orbits.md) demonstrates bypassing an eighth-moment bottleneck via twisted second moments.
6. **Exact Formal & Literature Guardrails**: [`JunkValueKit.lean`](../../lean/GoldbachCircleToolkit/JunkValueKit.lean) (`spike` / `eLpNorm`), [`DIZeroFrequencyPrintRefuteKit.lean`](../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean) ($\Gamma_0(49)$ witness against DI p.257), and `docs/literature/rejected.d/` prevent wasted rounds on vacuous statements, misprinted classic bounds, or quarantined preprints.

---

## 3. Super-Litmus Gate v4.5 (`G1++`–`G7++`)

| Gate | Name | Mechanical Falsification Question | Hard-Kill / Defer Rule | Offline Tool |
| :--- | :--- | :--- | :--- | :--- |
| **G1++** | **Arithmetic Carrier Authenticity** | Which exact step breaks on Beurling primes, unimodular $a_p \to 1$ twists, AND mixed-moduli pure-composite zero-pair sets ($hk^2 \le N/\exp(L^{2/3})$)? For mock models past $d_* \in (1.1766, 1.1978)$, does exact smooth reflection $\|F\|=\|G\|$ hold? | Zero lines break on any of the three carriers, or mock model fails smooth reflection past $d_*$ $\implies$ **HARD KILL**. | `super_gate_xray.py probes --probe unimodular-bomb` |
| **G2++** | **Generalized Parity & Multi-Level Floor** | Which step fails under $\Lambda \mapsto -\Lambda$, exits the PCC $\le 1.03$ single-root four-block floor, changes under B22 marginal-preserving six-cycle shifts, and preserves $K=0$ genuine primes (not $K\to\infty$ composite-only strata)? | Survives parity flip, stays inside $\le 1.03$ / B22 six-cycle invariance, or vanishes at $K=0$ $\implies$ **HARD KILL**. | `super_gate_xray.py probes --probe b22-six-cycle` |
| **G3++** | **Higher-Order Coupling & Coordinate Lock** | Does it rule out periodic lattice zeros ($\alpha \ge 2$), survive GS05 unlabeled-histogram / difference-table coordinate permutations, and clear the $\rho=1/2$ two-sided trace-moment vise? | Blind to $\alpha\ge 2$ harmonics, loses target coordinates, or trapped in $\rho=1/2$ vise $\implies$ **HARD KILL / RED FLAG**. | `super_gate_xray.py probes --probe gs05-coord` |
| **G4++** | **Operator Compression, PSD & Black-Box Moment Walls** | Does it pass matched-$L^2$ black-box & $\mathcal H_1=\mathcal H_\infty$ compression AND bypass single-stage reflection energy CS, Cayley/PSD $\Omega(Y\log Y)$, black-box $L^{2r}$ $1/2$, and balanced $\mathrm{GL}_2$ conductor-lock walls? | Collides with any Lean-certified wall without a genuine hybrid exit $\implies$ **HARD KILL**. | `super_gate_xray.py probes --probe gl2-conductor-lock` |
| **G5++** | **Function-Field & Hybrid Additive-Multiplicative Coupling** | Does it work in $\mathbb F_q[t]$ without relying on non-transferable characteristic-$p$ / periodic Frobenius coincidences, and does it genuinely couple additive intervals with multiplicative group structure over $\mathbb Z$? | Fails in $\mathbb F_q[t]$, relies on periodic Pellet/Frobenius surrogates, or decouples additively/multiplicatively $\implies$ **RED FLAG**. | `super_gate_xray.py screen --query ...` |
| **G6++** | **Prophet Sign, Non-Local Priority & Quantifier Alignment** | Matches GUE/HL sign? Attacks structural walls rather than decimal constant polishing? Keeps strict ordinary $\zeta$-RH / unconditional boundaries and never conflates fixed-shift/almost-all with growing-shift/fixed-$N$? | Wrong sign, GRH smuggling, or quantifier conflation $\implies$ **HARD KILL**; decimal-only tweak $\implies$ **DEFER**. | `super_gate_xray.py screen --query ...` |
| **G7++** | **Empirical Autopsy, Errata & Junk-Value Guard** | Passes real-prime major-arc diagnostics, checks cited literature against `rejected.d/` and classic errata (DI p.257), passes `audit_statements.py` / `JunkValueKit`, and closes full-window error totals? | Quarantined citation, HIGH Lean junk finding, hidden $O(1)$ peak, or unsummed box error $\implies$ **BLOCK / RECALIBRATE**. | `super_gate_xray.py screen --strict --lean-file ...` |

---

## 4. Five Absolute Must-Achieve Crossing Conditions (M1–M5)

Dualizing all 91 `BARRIER` entries in `goldbach-frontier.json` together with the Tier-1 Lean obstruction kits yields **five necessary positive crossing conditions** that any genuine parity-breaking / singular-spectrum-eliminating / fixed-$N$ binary Goldbach route must satisfy:

- **M1 (Signed Cross-Fiber / Cross-Modulus Cancellation)**: Retain complex phases and signs across fibers, moduli, or zero pairs until arithmetic coupling completes; prohibit premature fiber-$L^1$, global Hölder, or $D_+ - D_-$ PSD splits.
- **M2 (Quantitative Exit Beyond Dual Critical Floors)**:
  - *PCC (ordinary $\zeta$-RH)*: cross $d_* \approx 1.18$ with coupled global Gram PSD + $\mathcal H_1=\mathcal H_\infty$ compression, or activate $k \ge 2$ multi-root positivity breaking weak-mixing laws and the nudged-zero `BN` world.
  - *Fixed-$N$ Goldbach / Prime Matrices*: establish non-moment hybrid additive–multiplicative spectral bounds bypassing the $\Omega(Y\log Y)$ Cayley/PSD wall and the $\rho = 1/2$ trace-moment vise (e.g., polynomial-scale $k=1$ post-CS $G_{\rm off}$ in Zone 2 or unbalanced $H > C(f)$ $\mathrm{GL}_2$ regimes).
- **M3 (Irreducible Two-Sided Factor Coupling & Target Coordinate Lock)**: Core observables must jointly couple both sides' genuine prime-factor labels and target coordinates, strictly changing under B22 six-cycle shifts and rejecting mixed-moduli pure-composite sets.
- **M4 (Positive-Proportion Genuine Prime $\Omega = 1$ Separation)**: Explicitly separate $\Omega = 1$ primes from $\Omega = 2$ balanced semiprimes and higher-$\Omega$ rough composites while preserving non-vanishing prime weight (no degeneration to $K \to \infty$ composite-only layers).
- **M5 (Full-Window Quantitative Closure & Zero-Leak Verification Chain)**: Aggregate all sub-boxes, frequency bands, and truncation tails to strictly $o(\text{main term})$, enforcing strict hypothesis boundaries (ordinary $\zeta$-RH vs GRH), quarantined-literature screening, and `JunkValueKit` / `audit_statements.py` compliance.

---

## 5. Offline CLI Quickstart & Reproducibility

Run from the repository root (Python 3.10+, standard library only, zero network):

```bash
# 1. Verify all 7 deterministic adversarial arithmetic probes
python scripts/super_gate_xray.py probes

# 2. Screen a candidate route (intercepts quarantined literature & known barriers)
python scripts/super_gate_xray.py screen --query "Kloosterman" "2611.29075" --strict

# 3. Audit a Lean file for junk-value holes alongside keyword barrier screening
python scripts/super_gate_xray.py screen --query "spectral" --lean-file lean/GoldbachCircleToolkit/JunkValueKit.lean

# 4. Print the full Super-Litmus Gate v4.5 + M1-M5 checklist (Markdown or JSON)
python scripts/super_gate_xray.py checklist --json
```

Unit tests live in [`tests/test_super_gate_xray.py`](../../tests/test_super_gate_xray.py) and run cleanly under `python -m unittest discover -s tests`.
