# Ordinary $\zeta$-RH Pair Correlation: Structural Obstruction Map & Seven-Litmus Fast-Screening Gate (v3.0)

> **Scope & Accuracy Notice (Tier-3 Research Handoff — Not Certified Lean Core)**
> - This note summarizes structural obstructions, falsification diagnostics, and fast-screening gates accumulated during an ordinary $\zeta$-RH (no GRH) study of Montgomery's Pair Correlation Conjecture (PCC, $\alpha > 1$), the frequency-1 boundary atom ($m_* = 0$), continuous singular spectrum ($\nu_{\rm s}([1, 1.02]) = 0$), and the Selberg parity wall.
> - **Evidence separation**: Analytic statements below summarize **paper-level derivations** (explicitly conditional on ordinary $\zeta$-RH and cited analytic inputs) paired with **numerical/exact finite-model checks** in [`pcc_xray.py`](../../research_handoff/pcc-seven-litmus-gate/pcc_xray.py). None of the asymptotic pair-correlation or singular-spectrum statements are claimed to be formalized in Tier-1 Lean or proved unconditionally; ordinary PCC, $m_* = 0$, and $\nu_{\rm s}([1, 1.02]) = 0$ remain **OPEN**.
> - **No task spoilers**: This note contains no open-task proofs, live platform scores, or private workspace paths.

Companion files in this repository:
- Full v3.0 7-Gate pre-flight protocol & scorecard: [`SEVEN_LITMUS_GATE.md`](../../research_handoff/pcc-seven-litmus-gate/SEVEN_LITMUS_GATE.md)
- One-page Chinese overview & CLI quickstart: [`SHARE_BRIEF.md`](../../research_handoff/pcc-seven-litmus-gate/SHARE_BRIEF.md)
- Standalone arithmetic X-ray CLI (Python 3.10+ & NumPy): [`pcc_xray.py`](../../research_handoff/pcc-seven-litmus-gate/pcc_xray.py) ([`README.md`](../../research_handoff/pcc-seven-litmus-gate/README.md))
- Attribution & model disclosure: [`pcc_seven_litmus_gate.md`](../attribution.d/pcc_seven_litmus_gate.md) · [`pcc_xray.md`](../attribution.d/pcc_xray.md)

---

## 1. Why Local Rewrites Loop: The "Homomorphic Return" Problem

Under ordinary $\zeta$-RH, Montgomery's theorem fixes the pair-correlation Fourier spectrum on $|u| < 1$, leaving the boundary atom $m_* = \nu(\{1\})$, the continuous singular mass $\nu_{\rm s}([1, 1.02])$, and the supercritical density on $u \ge 1$ open. A recurring failure mode in iterative research—especially in AI-assisted multi-round campaigns—is **homomorphic return**: changing test windows, adjusting short-moment degrees, or swapping equivalent bilinear rewrites while never enlarging the underlying arithmetic information closure.

All such rewrites collide with the same structural walls:
1. **Unimodular / Beurling invariance**: Arguments that never genuinely invoke the functional equation $\xi(s) = \xi(1-s)$ and integer additive structure survive either Beurling pseudo-primes or completely multiplicative unimodular perturbations $a_p = \exp(i b \cos(\omega T \log p + \theta)) \to 1$, and therefore cannot eliminate $m_* > 0$.
2. **Selberg parity and the four-block finite-length floor**: Any argument relying purely on upper-bound sieves, single-root positivity, or finite-length correlation constraints inside total length $\le 1.03$ is stopped by explicit signed/four-block moment models that preserve cross-1 cancellation and single-root positivity while retaining nonzero singular mass and $-1/2$ opposite-parity cross-terms.
3. **Subcritical compression without new supercritical inner products**: Compressing $u > 1$ observables back to strictly subcritical polynomials ($u < 1$) rules out naive independent high-frequency noise mocks, but by itself does not determine new $u \ge 1$ joint inner products.

---

## 2. Structural Rigidity & Obstruction Map (Summary)

| Mechanism / Obstruction | Evidence Level | What It Rules Out (Negative / Rigidity Content) | What Remains Open |
| :--- | :--- | :--- | :--- |
| **Supercritical Holomorphic Compression ($\mathcal{H}_1 = \mathcal{H}_\infty$)** | Paper derivation (ordinary $\zeta$-RH) + numerical dyadic-shell witness (`pcc_xray.py holomorphic-compress`) | Every $u > 1$ positive-frequency analytic product (including continuous part and arbitrary fixed multipliers) approximates without conjugation in the strictly subcritical ($< 1$) analytic closure at explicit $O(1/\sqrt{n})$ quadratic dyadic-shell cost (`n * I_n / ||eta'||_2^2 <= 3`). **Hard-kills** mock models attaching independent $u > 1$ background noise (`dist(W_+, H_1) > 0`). | Subcritical compressibility alone does not pin down new $u \ge 1$ joint inner products, so it cannot by itself exclude finite-length four-block models. |
| **Four-Block Parity Baseline ($\le 1.03$)** | Paper construction + finite/continuum model (`pcc_xray.py fourblock-reflect`) | Demonstrates that cross-1 zero-norm cancellation, truncated compression, and single-root positivity inside total length $\le 1.03$ still allow nonzero singular mass and $-1/2$ opposite-parity cross-terms. **Hard-kills** any forward proof confined to $\le 1.03$ + ordinary/single-root positivity. | Requires exiting the $\le 1.03$ single-root regime via supercritical length, multi-root positivity ($k \ge 2$), or genuine parity-breaking arithmetic cancellation. |
| **High-Length Smooth Reflection Conflict ($d_* \in (1.1766, 1.1978)$)** | Exact Hall-matrix witness + $C^\infty$ smooth integral witness (`pcc_xray.py fourblock-reflect`) | Past $D_* = R + N - 2Q$ (continuum $d_* = 1 + 2\tau_- - \lambda_+ \in (1.1766, 1.1978)$), exact smooth reflection $|F_\epsilon| = |G_\epsilon|$ breaks unmodified positive-square extensions $\Lambda_{\rm dir}$ (e.g., $U(10)$: $D_*=12$, at $13$ $\|DF\|^2 = 0 < \|DG\|^2 = 1$; $U(17)$: $D_*=20$, at $21$ $0 < 1$; $U(27)$: $D_*=32$, at $33$ $0 < 4$). | High-degree signed patches $\Delta\Lambda(|G_\epsilon|^2) < 0$ must still be tested against global Gram positive-semidefiniteness and multi-root positivity ($k \ge 2$). |
| **Unimodular $a_p \to 1$ Bomb & Row-Only Operator Wall** | Paper perturbation + numerical audit (`pcc_xray.py unimodular-bomb`, `blackbox`) | Completely multiplicative unimodular twists $|a_p| = 1$, $a_p \to 1$ create resonant $O(1)$ spectral energy at the exact Haar autocorrelation peak $h\alpha = \omega/(2\pi) \approx 0.37100965$ ($\tan(\omega/2)=\omega$); row-only or matched-$L^2$ black-box estimates incur $O(1)$ operator-norm loss. | Any valid proof of $m_* = 0$ must identify the exact step broken by $a_p \to 1$ (genuinely using $\xi(s)=\xi(1-s)$ / global explicit-formula coupling). |
| **Rational-Arc, Moving-Center Sparse, and Weak-Mixing Boundaries** | Paper derivations (ordinary $\zeta$-RH) + finite algebraic checks | Whole rational-arc families (denominators $\le T^{0.12}$, radius $T^{0.08}/X$) carry zero singular mass on $[1, 1.02]$; moving-center sparse upper bounds alone still admit arbitrary singular increments unless coupled with short-product and opposite-parity joint constraints; weak-mixing positive probability laws still accommodate singular continuous spectrum above $u = 2$ and density deficits on $[1, 1.02]$. | Uniform thin-cover / signed cancellation upper bounds on coprime opposite-parity cross sums remain **OPEN**. |
| **Decimal-Place Upper-Bound Polishing** | Methodological guardrail (`G6+`) | Refining local upper bounds (e.g., incremental decimal reductions on $\nu_{\rm s}([1, 1.02])$ or $\nu([1, 1.02])$) without expanding the arithmetic information closure does not cross the parity wall. | Structural priority belongs to genuine parity-sensitive arithmetic inputs, global Gram + multi-root ($k \ge 2$) couplings, or new supercritical inner products. |

---

## 3. Seven-Litmus Fast-Screening Gate (v3.0)

Before investing multi-round derivations or formalization effort in a new PCC / parity-wall proposal, run the 2-minute paper scorecard in [`SEVEN_LITMUS_GATE.md`](../../research_handoff/pcc-seven-litmus-gate/SEVEN_LITMUS_GATE.md) and the ~2-second CLI audit:

```bash
python research_handoff/pcc-seven-litmus-gate/pcc_xray.py demo
```

| Gate | Screening Target | Fast Hard-Kill / Red-Flag Condition | CLI Subcommand |
| :--- | :--- | :--- | :--- |
| **G1+** | Beurling primes + unimodular $a_p \to 1$ + smooth reflection past $d_*$ | Zero lines break on Beurling primes or $a_p \to 1$ (forward), or mock model fails smooth reflection past $d_* \in (1.1766, 1.1978)$ $\implies$ **HARD KILL** | `kernel`, `unimodular-bomb`, `fourblock-reflect` |
| **G2+** | Selberg parity + four-block ($\le 1.03$) floor | Survives $\Lambda \mapsto -\Lambda$, uses only upper-bound sieves, or stays inside total length $\le 1.03$ + single-root positivity $\implies$ **HARD KILL** | `kernel`, `fourblock-reflect` |
| **G3+** | Lattice-zero harmonic chain ($\alpha = 1, 2, 3, \dots$) + coupled reflection | Blind to $\alpha \ge 2$ harmonics or ignores cross-degree reflection/Gram coupling $\implies$ **RED FLAG** | `lattice-bomb`, `fourblock-reflect` |
| **G4+** | Black-box $L^2$ adapter + $\mathcal{H}_1 = \mathcal{H}_\infty$ compression | Backward mock attaches independent $u > 1$ noise $\implies$ **HARD KILL**; forward route stops at subcritical compressibility without new $u \ge 1$ joint inner products $\implies$ **RED FLAG** | `blackbox`, `unimodular-bomb`, `holomorphic-compress` |
| **G5** | Function-field X-ray ($\mathbb{F}_q[t]$) | Fails in $\mathbb{F}_q[t]$ or cannot name its monodromy / cohomological / global-positivity counterpart $\implies$ **RED FLAG** | Translation table in `SEVEN_LITMUS_GATE.md` |
| **G6+** | GUE / Hardy–Littlewood main-term sign + anti-polishing guardrail | Wrong expected sign / premature absolute values $\implies$ **HARD KILL**; pure decimal-constant tweaking with no new mechanism $\implies$ **DEFER** | `kernel` |
| **G7** | Real-prime 5-second autopsy & major-arc leakage ($q = 2, \dots, 12$) | Smooth-function assumption masks $O(1)$ small-denominator peaks ($q = 2: 1.000$, $q = 4: 0.707$) or sign contradicts real primes $\implies$ **RECALIBRATE** | `major-arcs`, `kernel` |

### Anti-Loop Workflow Recommendations for Multi-Agent Research
To reduce homomorphic looping in multi-agent mathematical campaigns:
1. **Orthogonal parallel tracks with periodic convergence**: Separate proposals by *arithmetic information source* (e.g., global explicit-formula coupling vs. reflection/multi-root obstructions vs. cross-problem operator/matrix transfer) rather than running parallel parameter tweaks of the same short-moment ansatz.
2. **Meta-gate updates on family failure**: Whenever an entire ansatz family hits a structural barrier, distill the obstruction into a deterministic falsification check (like `holomorphic-compress` or `fourblock-reflect`) and promote it into the pre-flight gate before starting the next round.
3. **Executable falsification certificates**: Require every candidate route to ship a fast, deterministic numerical or finite-model check alongside its paper argument so regressions and hidden major-arc leaks surface in seconds.

---

## 4. Relation to Existing Certified Modules in This Repository

Researchers working on pair correlation, reflection barriers, or parity obstructions in Lean `4.36.0` can combine this Tier-3 screening suite with existing **Tier-1 pure-Mathlib modules** already verified in this repository:
- [`HardyLittlewoodPairCorrelationKit.lean`](../../lean/GoldbachCircleToolkit/HardyLittlewoodPairCorrelationKit.lean) — Route 1 conditional pair correlation (`F(α, T) → 1` for `|α| ≥ 1` from uniform Hardy–Littlewood), off-diagonal shift rearrangement, Gaussian $L^2$ decomposition, and Abel summation.
- [`ReflectionParityGramKit.lean`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean) — Formalized Hilbert-space reflection energy barriers, mollified residual identities, Buchstab 3-layer parity bridge, and post-Cauchy–Schwarz Gram decomposition.
- [`ParityDilationObstructionKit.lean`](../../lean/GoldbachCircleToolkit/ParityDilationObstructionKit.lean) — Formalized parity-dilation obstruction infrastructure.
- [`TwoSidedSpectralCoverKit.lean`](../../lean/GoldbachCircleToolkit/TwoSidedSpectralCoverKit.lean) — Common row and column covers from soft spectral weights.
- [`PARITY_BARRIERS_AND_2026_ROUTES.md`](./PARITY_BARRIERS_AND_2026_ROUTES.md) — Complementary binary-Goldbach 52-route barrier map and `scripts/route_barriers.py` query CLI.

Notice the strict boundary: those Tier-1 modules carry pure-Mathlib Lean proofs audited to `[propext, Classical.choice, Quot.sound]`, whereas `pcc_xray.py` and `SEVEN_LITMUS_GATE.md` live in Tier-3 `research_handoff/` strictly as pre-flight falsification and research-triage tools.
