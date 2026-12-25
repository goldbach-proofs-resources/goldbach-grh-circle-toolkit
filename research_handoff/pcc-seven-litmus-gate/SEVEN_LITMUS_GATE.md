# PCC Seven-Litmus Fast-Screening Gate (v3.0)

**Purpose**: Before committing multi-round derivations, Lean formalizations, or long manuscripts toward breaking the **Selberg Parity Wall** and eliminating continuous singular spectrum ($\nu_{\rm s}([1, 1.02]) = 0$), boundary atoms ($m_* = 0$), and ordinary PCC ($\alpha > 1$) under pure $\zeta$-RH (no GRH), pass every candidate idea through **7 fast falsification gates** (2 minutes paper check + ~2 seconds CLI check via [`pcc_xray.py`](./pcc_xray.py) v3.0).

> **Scope Note**: The numerical checks and paper-calibration entries below are **research-screening diagnostics** (Tier-3 handoff), not Lean-verified theorems. See [`PCC_PARITY_WALL_AND_SEVEN_LITMUS_GATE.md`](../../docs/research/PCC_PARITY_WALL_AND_SEVEN_LITMUS_GATE.md) for the broader structural map and relation to Tier-1 Lean modules.

**v3.0 Upgrades**:
- **Gate 4+ Supercritical Holomorphic Compression ($\mathcal H_1 = \mathcal H_\infty$)**: Upgraded G4 with the pure-$\zeta$-RH global rigidity mechanism $\mathcal H_1 = \mathcal H_\infty$. Immediately **HARD KILLS** any fake model that attaches an independent $u > 1$ high-frequency field $W_+$ or requires conjugation to recover $u > 1$ products; conversely **RED-FLAGS** any forward proposal that stops at subcritical compressibility without supplying new $u \ge 1$ joint inner products or higher-order positivity.
- **Gate 2+ Four-Block Parity Baseline ($\le 1.03$)**: Upgraded G2 to require every forward attack on the parity wall / singular spectrum to identify which exact step breaks the four-block moment functional (which satisfies cross-1 cancellation, truncated compression, and single-root positivity up to total length $1.03$). Any proposal confined to total length $\le 1.03$ and ordinary + single-root positivity is **HARD KILLED** on sight.
- **Gate 1+/3+ High-Length Smooth Reflection Gate**: Added exact reflection conflict testing past $D_* = R + N - 2Q$ ($d_* = 1 + 2\tau_- - \lambda_+ \in (1.1766, 1.1978)$) via fixed smooth divisor tests $|F_\epsilon| = |G_\epsilon|$, killing unmodified positive-square extensions $\Lambda_{\rm dir}$ and forcing high-degree signed patches $\Delta\Lambda(|G_\epsilon|^2) < 0$ to face global Gram positivity and multi-root positivity ($k \ge 2$).
- **Gate 6+ Parity-Wall Priority Guardrail**: Formally separates structural attacks on the parity wall and continuous singular spectrum from pure decimal-place constant polishing; pure constant tweaks without new structural mechanisms are marked `DEFER`.
- **Two CLI Subcommands in `pcc_xray.py` v3.0**: `holomorphic-compress` (dyadic-shell $O(1/n)$ decay check) and `fourblock-reflect` (exact Hall matrix reflection conflict + $C^\infty$ bump continuum witness).

*(Retains core calibrations: unimodular $a_p \to 1$ bomb, unbiased 8-draw semiprime control, exact `haar116` peak $h\alpha \to 0.37100965$, Cesàro G6, G3 harmonic stress-test scope.)*

**Core Principle**: An idea that fails **any** hard gate (`Gate 1–5`) cannot break the Parity Wall without injecting additional arithmetic input; discard or redesign it immediately before writing a full proof.

---

## 1. The 7-Gate Fast Checklist (v3.0 — 2-Minute Scorecard)

| Gate | Name | 30-Second Mechanical Question | Kill / Red-Flag Condition | Verification Tool |
|---|---|---|---|---|
| **G1+** | **Beurling + Unimodular $a_p \to 1$ + Smooth Reflection** | (a) Replace $p$ by Beurling primes $q_k$; (b) keep $p \in \mathbb Z$ and twist by completely multiplicative unimodular $a_p \to 1$; **(c) v3.0**: for any mock model past $d_* \in (1.1766, 1.1978)$, test exact smooth reflection $|F_\epsilon| = |G_\epsilon|$. **Which exact line breaks?** | **ZERO lines break** on (a) or (b) (forward), OR fails smooth reflection past $d_*$ (backward mock) $\implies$ **HARD KILL**. | `pcc_xray.py kernel`, `unimodular-bomb`, `fourblock-reflect` |
| **G2+** | **Selberg Parity + Four-Block ($\le 1.03$) Baseline** | (a) Flip $\Lambda \mapsto -\Lambda$ or substitute unbiased even-$\Omega$ semiprimes / drop negative half; **(b) v3.0**: for any forward proof targeting $\nu_{\rm s}(I) = 0$ or $m_* = 0$, **which exact step fails on the four-block moment functional** (which satisfies cross-1 cancellation, truncated compression, and single-root positivity up to $1.03N$)? | Survives parity flip, relies purely on upper-bound sieves, **or stays inside total length $\le 1.03$ with only ordinary + single-root positivity** $\implies$ **HARD KILL**. | Manual check + `pcc_xray.py kernel` & `fourblock-reflect` |
| **G3+** | **Lattice-Zero Bomb & High-Length Reflection Chain** | (a) Feed periodic lattice zeros $\gamma_k = \frac{2\pi k}{\log T}$ ($m_1 = 1$, harmonic chain $\alpha = 1,2,3,\dots$); **(b) v3.0**: check whether high-degree signed patches $\Delta\Lambda(|G_\epsilon|^2) < 0$ survive coupled reflection + global Gram positivity. | Cannot kill lattice zeros, stays blind to $\alpha \ge 2$ harmonics, or ignores cross-degree reflection/Gram coupling $\implies$ **RED FLAG**. | `pcc_xray.py lattice-bomb` & `fourblock-reflect` |
| **G4+** | **Black-Box + Unimodular + Supercritical Holomorphic Compression ($\mathcal H_1 = \mathcal H_\infty$)** | (a) Replace $c_n$ by matched-$L^2$ black-box or unimodular $a_p \to 1$; **(b) v3.0**: verify $\inf_{D \in \mathcal P_1} \|Y - D\|_2 = 0$ (no conjugation!), fixed-multiplier closure $\sum_i \|Z_i(Y - D)\|_2 \to 0$, and $O(\|w\|_\infty / \sqrt{n})$ dyadic-shell cost with absolutely continuous residual $\mathcal R(F_n)$. | **Backward model**: attaches independent $u > 1$ field $W_+$ with $\mathrm{dist}(W_+, \mathcal H_1) > 0$ $\implies$ **HARD KILL**.<br>**Forward proposal**: only re-proves subcritical compression / measurability without new $u \ge 1$ joint inner products or multi-root positivity $\implies$ **RED FLAG (stalled before four-block floor)**. | `pcc_xray.py blackbox`, `unimodular-bomb`, `holomorphic-compress` |
| **G5** | **Function-Field X-Ray ($\mathbb F_q[t]$)** | Translate the scheme to monic irreducibles in $\mathbb F_q[t]$. **Does it work in $\mathbb F_q[t]$, and what geometric / monodromy structure ($\mathrm{USp}, \mathrm{PU}$, Frobenius) does it mirror?** | Fails even in $\mathbb F_q[t]$ where $B_* = 0$ is already solved (Keating–Rudnick), or has no monodromy/cohomological analogue $\implies$ **RED FLAG**. | Translation table (§3 below) |
| **G6+** | **GUE / HL Prophet & Parity-Wall Priority Guardrail** | (a) Compute GUE / Hardy–Littlewood + Cesàro-weighted Gallagher (`Goldston–Suriajaya`) main term & sign; **(b) v3.0 priority check**: does the proposal genuinely attack the parity wall / continuous singular spectrum, or merely shave decimals off existing local upper bounds? | Wrong main-term sign / premature absolute values $\implies$ **HARD KILL**.<br>Pure decimal-constant polishing with no new structural mechanism $\implies$ **DEFER (do not spend main-track rounds)**. | `pcc_xray.py kernel` |
| **G7** | **Real-Prime 5-Second Autopsy** | Run the candidate kernel / shifted sum on real primes up to $N = 2 \times 10^5$ and scan small-denominator major arcs $q = 2, \dots, 12$. **Are there hidden $O(1)$ peaks, sign flips, or finite-grid rounding leaks?** | Smooth-function assumption hides $O(1)$ major-arc peaks ($q=2: 1.000$, $q=4: 0.707$) or numerical sign contradicts claim $\implies$ **RED FLAG / RECALIBRATE**. | `pcc_xray.py major-arcs` & `kernel` |

**Passing Rule (v3.0)**:
- **Proceed to full manuscript + Lean**: **G1+, G2+, G4+, G6+, G7 ALL GREEN**, explicit answers recorded for **G3+ & G5**, and **NOT deferred** as pure constant-polishing under G6+.
- **Immediate reject / redesign**: Any **HARD KILL** on G1+, G2+, G4+, or G6+.

---

## 2. Historical Calibration Across Route Families

How representative route classes score on the v3.0 7 Gates:

| Route Family | G1+ Beurling / Reflect | G2+ Parity / Four-Block | G3+ Lattice / Chain | G4+ Black-Box / $\mathcal H_1=\mathcal H_\infty$ | G5 $\mathbb F_q[t]$ | G6+ Prophet / Scope | G7 Real Primes | Structural Outcome |
|---|---|---|---|---|---|---|---|---|
| Determinantal / Petersson return / $H_s^\alpha$ / PSD | FAIL | FAIL | FAIL | **FAIL** ($T^{1/2}$ / $T^1$ / $m_1/C_A$ tax) | Partial / FAIL | PASS | PASS / WARN | Blocked by information-return wall & row-only dichotomy |
| Haar prime-window difference $B_*$ | Neutral (exact equiv.) | Neutral | **PASS** | PASS | **PASS** (Keating–Rudnick) | **PASS** ($-\epsilon^2<0$) | **PASS** (`-0.29`) | Cleanest pure-prime equivalence |
| Selberg upper sieve ($h < L^2$) | **PASS** | **FAIL** past $L^2$ | Partial | PASS | Partial | Fails $>L^2$ | PASS | Kills $h = o(L^2)$ unconditionally; hits parity wall at $L^2$ |
| Clifford/Dirac paths & unimodular $d^{it}$ | **FAIL** ($a_p\to 1$) | **FAIL** | FAIL | **FAIL** ($O(b_j^2)\to 0$) | FAIL | **FAIL** | PASS | Immediately killed by G1+/G4+ unimodular bomb |
| Two-inverse level avg & $-1/2$ cross isolation | **PASS** (integers) | Partial (isolates $-1/2$ cross) | PASS | **PASS** | Partial | PASS | **PASS** | Isolates exact parity cross; cannot drive mass to zero alone |
| Independent high-freq $W_+$ four-block mock | Partial | Mock (survives parity) | N/A | **HARD KILL by G4+ ($\mathcal H_1=\mathcal H_\infty$)** | N/A | N/A | N/A | Eliminated by real $u>1$ zero-norm & $\mathcal H_1 = \mathcal H_\infty$ |
| Global holomorphic compression $\mathcal H_1 = \mathcal H_\infty$ | **PASS** (real reflection) | Neutral (keeps signed cross) | **PASS** | **ESTABLISHES G4+** ($O(1/\sqrt n)$) | Partial | PASS (no $u\ge 1$ inner prod.) | **PASS** | Global rigidity theorem; upgrades G4 to G4+ |
| Four-block $\le 1.03N$ + single-root positivity mock | Passes $\le 1.03N$; **killed $>d_*$** | **ESTABLISHES G2+ floor** | Passes $k=1$; untested $k\ge 2$ | Passes truncated compression $\le 1.03N$ | Circle only | Mock | **PASS** | Shows $\le 1.03N$ + single-root positivity cannot kill singular spectrum |
| Mixed-length one-sided joint mean square | **PASS** (integers) | Partial (upper bound) | **PASS** | **PASS** | Partial | Structural vs numeric tweak | **PASS** | Upgrades mixed-length squares; defer pure decimal tweaks |
| Smooth reflection conflict past $d_* \in (1.1766, 1.1978)$ | **ESTABLISHES G1+ past $d_*$** | **PASS** (signed 4-block) | **ESTABLISHES G3+ chain test** | Complements $\mathcal H_1=\mathcal H_\infty$ | Circle reflection | **PASS** | **PASS** | Kills unmodified positive-square extension $\Lambda_{\rm dir}$; leaves signed patches vs global PSD & multi-root positivity |
| Rational-arc exclusion + moving-center sparse tests | **PASS** (integers) | Needs joint parity cross | **PASS** | **PASS** | Partial | Structural | **PASS** | Excludes rational-arc support; moving-center sparse tests alone still allow singular increments |

**Key Lesson from v3.0 Calibration**:
Any route capable of breaking the Parity Wall and driving $\nu_{\rm s}(I) \to 0$ must **simultaneously** exit the four-block $\le 1.03$ single-root regime (either crossing total length $d_* \approx 1.18$ with reflection + global Gram positivity + $\mathcal H_1=\mathcal H_\infty$ compression, OR activating multi-root joint positivity $\Phi_\Lambda^{(k)} \ge 0$ for $k \ge 2$ / genuine parity-sensitive arithmetic cancellation).

---

## 3. $\mathbb F_q[t] \leftrightarrow \mathbb Z$ Quick Translation Cheat Sheet (Gate 5)

| Number Field ($\mathbb Z$) | Function Field ($\mathbb F_q[t]$) | What Breaks the Wall in $\mathbb F_q[t]$ |
|---|---|---|
| Prime $p \in [T, T^{1+\epsilon}]$ | Monic irreducible $P$ of degree $N$ | Fixed degree $N$, large finite field $q \to \infty$ |
| Short interval $(Th, (T+1)h]$ | Polynomials sharing top $N - k$ coefficients | Exact affine subspace of $\mathbb F_q[t]$ |
| Haar prime difference $D_T(h)$ | Variance of prime polynomials in short intervals | **Keating–Rudnick (2014)**: proved via $\mathrm{PU}(N-1)$ / $\mathrm{USp}$ equidistribution |
| $\mathcal H_1 = \mathcal H_\infty$ compression | Finite-degree truncation $C_i = 0$ ($i > N$) | Exact polynomial degree cap $N$ + determinant reflection $C_{N-i} = C_N \bar C_i$ |
| Reflection conflict at $d_* \approx 1.18$ | Coupled Laurent identities above $D_* = R+N-2Q$ | Global unitarity / full $U(N)$ positive probability law |
| $\zeta$-RH + Montgomery $\alpha > 1$ | Weil RH (Deligne) + Katz monodromy | **Extra information**: étale cohomology $H^1$ + Frobenius eigenvalues + geometric monodromy group |
| Candidate new tool over $\mathbb Z$ | Must name its exact $\mathbb F_q[t]$ counterpart | **Red flag** if the counterpart does NOT use cohomology/monodromy/reciprocity/global positivity |

---

## 4. Fill-in-the-Blank Pre-Flight Card (v3.0 — Copy for New Rounds / Handoffs)

```markdown
### [Pre-Flight 7-Gate Card v3.0] Proposal: <Name>
- **Target Check (G6+ Priority)**: Attacks Parity Wall / $\nu_{\rm s}(I)=0$ / PCC directly, or decimal constant tweak? `<STRUCTURAL / DEFER>`.
- **G1+ Beurling + Unimodular $a_p\to 1$ + Reflection (30s)**: Exact line that breaks on Beurling primes AND unimodular $a_p\to 1$; if a mock model, status under smooth reflection past $d_* \in (1.1766, 1.1978)$: `<cite exact step / equation>`.
- **G2+ Parity + Four-Block Floor (30s)**: Exact step that fails under $\Lambda \mapsto -\Lambda$, AND exact mechanism that exits the $\le 1.03$ four-block floor (total length $> 1.03$, multi-root $k \ge 2$, or genuine arithmetic parity cancellation): `<cite exact step>`.
- **G3+ Lattice Bomb & Reflection Chain**: Contradiction on $\gamma_k = 2\pi k/\log T$ ($\alpha \ge 2$ harmonics) and behavior under coupled reflection / global Gram PSD: `<brief answer>`.
- **G4+ Black-Box + $\mathcal H_1=\mathcal H_\infty$ Compression**:
  - Rejects matched-$L^2$ black-box & unimodular $a_p\to 1$? `<YES/NO + why>`.
  - Backward model: satisfies $\mathrm{dist}(W_+, \mathcal H_1)=0$, fixed-multiplier closure, and $O(1/\sqrt n)$ dyadic-shell bound? `<YES/KILL>`.
  - Forward proposal: adds genuinely new $u \ge 1$ joint inner product / multi-root constraint beyond subcritical compression? `<YES/RED-FLAG>`.
- **G5 Function Field**: $\mathbb F_q[t]$ analogue & geometric source of cancellation: `<brief answer>`.
- **G6+ Prophet**: GUE / Hardy–Littlewood predicted sign & required relative saving: `<value / scaling>`.
- **G7 5s Autopsy (`pcc_xray.py` v3.0)**: Command run + key output (`holomorphic-compress`, `fourblock-reflect`, `kernel`, `major-arcs`): `<paste 2 lines>`.
- **Verdict**: `PASS (proceed)` / `DEFER (constant tweak)` / `KILL (redesign at Gate X)`.
```
