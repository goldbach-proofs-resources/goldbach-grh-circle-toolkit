# Rank-3 Bispectrum, Szegő Spectral Entropy, and Non-2nd-Order Parity-Wall Benchmarks

> **Tier-3 Diagnostic Scope Notice**
> - This document and its companion pure-stdlib script [`scripts/parity_wall_forge.py`](../../scripts/parity_wall_forge.py) (tested by [`tests/test_parity_wall_forge.py`](../../tests/test_parity_wall_forge.py)) form an **offline Tier-3 diagnostic and anti-cheat benchmark suite**.
> - They verify exact algebraic identities, finite-sample prime-triple calibrations, Toeplitz prediction-variance transitions, and negative/invariance controls across six non-2nd-order mechanisms.
> - **No open conjecture is claimed solved**: Montgomery's Pair Correlation Conjecture (PCC) for ordinary $\zeta(s)$ under RH, the Riemann Hypothesis (RH), and the binary Goldbach conjecture all remain **OPEN**.

---

## 1. Motivation: Why Pure 2nd-Order Diagnostics Hit the Parity & Horizon Walls

As documented in [`PARITY_BARRIERS_AND_2026_ROUTES.md`](PARITY_BARRIERS_AND_2026_ROUTES.md) and [`FAILED_ROUTE_LESSONS.md`](FAILED_ROUTE_LESSONS.md), pure 2nd-order analytic diagnostics face two tightly coupled structural blind spots:

1. **M2 Global Parity Sign-Flip Blindness**: Any purely quadratic functional of a centered parity fluctuation $c$ (or of the von Mangoldt / Liouville sign $\Lambda, \lambda$) satisfies $(-c)^2 = +c^2$ and $(-\Lambda)^2 = +\Lambda^2$. Consequently, 2-point correlations ($p_2 - p_1 = h$) and Parseval $L^2$ energies cannot distinguish an enriched prime weight from its parity-inverted semiprime mirror.
2. **Subcritical Horizon Blindness ($|\alpha| \le 1$)**: Inside the subcritical frequency band $|\alpha| \le 1$, smooth GUE-type absolutely continuous densities, discrete half-integer lattice models (Alternative Hypothesis / 367-type atomic combs), and dissociated continuous-singular weak-mixing measures (Riesz products) can share identical low-frequency Fourier moments, producing identical 2-point form factors and identical low-order Szegő prediction variances.

To stress-test candidate non-2nd-order observables without third-party dependencies, [`scripts/parity_wall_forge.py`](../../scripts/parity_wall_forge.py) packages six reproducible pure-Python (stdlib-only) modules.

---

## 2. Reproducible Benchmark Commands

```bash
# Run all six diagnostic modules (human-readable summary)
python scripts/parity_wall_forge.py all

# Machine-readable JSON report for automated pipelines
python scripts/parity_wall_forge.py all --json

# Run individual modules
python scripts/parity_wall_forge.py bispectrum --json
python scripts/parity_wall_forge.py prime-triple --json
python scripts/parity_wall_forge.py sl3-cubic --json
python scripts/parity_wall_forge.py szego --json
python scripts/parity_wall_forge.py tao-dilation --json
python scripts/parity_wall_forge.py rough-control --json

# Run unit tests (Python 3.10+ stdlib only)
python -m unittest tests/test_parity_wall_forge.py -v
```

---

## 3. Summary of Verified Mechanisms and Reproduced Numbers

All numerical values below are reproduced verbatim by `python scripts/parity_wall_forge.py all --json`.

### 3.1 Module 1 (`bispectrum`): Exact GUE Rank-3 Bispectrum vs. Half-Integer 0-1 Occupancy Conservation

For the stationary GUE sine-kernel determinantal process, let $K_2(\alpha) = \min(|\alpha|, 1)$ and let $\widehat{T}_3(\alpha_1, \alpha_2)$ denote the 2D Fourier transform of the connected 3-point cluster function $2\,\mathrm{sinc}(u)\,\mathrm{sinc}(v)\,\mathrm{sinc}(u - v)$:

$$\widehat{T}_3(\alpha_1, \alpha_2) = 2 \max\!\Bigl(0,\; \min\bigl(\tfrac12, \alpha_1 + \tfrac12, -\alpha_2 + \tfrac12\bigr) - \max\bigl(-\tfrac12, \alpha_1 - \tfrac12, -\alpha_2 - \tfrac12\bigr)\Bigr).$$

For $\alpha_1, \alpha_2, \alpha_1 + \alpha_2 \ne 0$, the exact GUE 3-point bispectrum is

$$B_3^{\mathrm{GUE}}(\alpha_1, \alpha_2) = K_2(\alpha_1) + K_2(\alpha_2) + K_2(\alpha_1 + \alpha_2) - 2 + \widehat{T}_3(\alpha_1, \alpha_2).$$

Two exact structural identities follow immediately:

1. **Exact Subcritical Cancellation**: Across the entire subcritical hexagon $\max(|\alpha_1|, |\alpha_2|, |\alpha_1 + \alpha_2|) \le 1$, the pair-diagonal terms and connected cluster term cancel identically: $B_3^{\mathrm{GUE}}(\alpha_1, \alpha_2) \equiv 0$ (verified to $\le 1.11 \times 10^{-16}$ across all subcritical test points).
2. **Supercritical Thin-Strip Gap vs. Half-Integer 0-1 Conservation**: For any simple 0-1 point process $\eta_k \in \{0, 1\}$ on the half-integer lattice $\frac12\mathbb{Z}$ with mean density $1$ ($\sum_{k=0}^{2N-1} \eta_k = N$), the pointwise idempotence $\eta_k^2 = \eta_k$ forces the exact cyclic convolution identity
   $$\frac{1}{2N} \sum_{r \notin \{0, m\}} \frac{F[r]\, F[(m - r) \bmod 2N]\, \overline{F[m]}}{N} \equiv 0$$
   for every single realization and every non-zero mode $m$ (verified to $\le 1.75 \times 10^{-15}$ on random, alternating, and clustered 0-1 realizations on $L = 128$ sites). In contrast, integrating $B_3^{\mathrm{GUE}}(\alpha_1, \alpha - \alpha_1)$ across the period $\alpha_1 \in [-1, 1]$ concentrates strictly on the supercritical thin strip $\alpha_1 = -1 + u$ ($0 < u < \alpha$), giving:

| $\alpha$ | Exact $\int_{-1}^1 B_3^{\mathrm{GUE}}\,d\alpha_1 = \alpha^2/2$ | Quadrature Error | Half-Int 0-1 (`AH`) | M2 Flip ($-\mathrm{GUE}$) | Subcritical Fraction |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `0.05` | `+0.001250` | `2.71e-17` | `0.000000` | `-0.001250` | `97.5%` |
| `0.10` | `+0.005000` | `1.30e-17` | `0.000000` | `-0.005000` | `95.0%` |
| `0.25` | `+0.031250` | `1.39e-17` | `0.000000` | `-0.031250` | `87.5%` |
| `0.50` | `+0.125000` | `4.16e-17` | `0.000000` | `-0.125000` | `75.0%` |
| `0.80` | `+0.320000` | `0.00e+00` | `0.000000` | `-0.320000` | `60.0%` |

---

### 3.2 Module 2 (`prime-triple`): Real-Prime Shifted Bilinear Triple Correlation $p_1 p_3 + h = p_2$

Via the explicit formula, the supercritical thin-strip frequencies $(-(1 - u),\; 1 + \alpha - u,\; -\alpha)$ pair prime bands $p_1 \sim T^{1-u}$, $p_2 \sim T^{1+\alpha-u}$, and $p_3 \sim T^{\alpha}$ through the phase $(p_1 p_3 / p_2)^{it}$, yielding the shifted bilinear triple correlation $p_1 p_3 + h = p_2$.

For fixed odd primes $p_1, p_3$ and even shift $h \ne 0$, conditioning on $q \in \{p_1, p_3\}$ dividing $p_1 p_3$ upgrades the Hardy–Littlewood twin-prime singular series $S(h)$ by the **exact double-coprime calibration factor**:

$$c(p_1, p_3; h) = \prod_{\substack{q \in \{p_1, p_3\} \\ \text{distinct}}} \begin{cases} 0 & \text{if } q \mid h, \\ \dfrac{q - 1}{q - 2} & \text{if } q \nmid h. \end{cases}$$

Over $p_1 \in [1000, 4000]$ (382 primes) and $p_3 \in [11, 59]$ (13 primes):

| Shift $h$ | Observed Weighted Sum | HL Double-Coprime Prediction | Ratio `obs/pred` | M2 Sign-Flip Ratio |
| ---: | ---: | ---: | ---: | ---: |
| `2` | `176585.4` | `177363.4` | `0.9956` | `-1.0` |
| `4` | `184620.1` | `177363.4` | `1.0409` | `-1.0` |
| `6` | `357705.3` | `354726.9` | `1.0084` | `-1.0` |
| `12` | `360376.8` | `354726.9` | `1.0159` | `-1.0` |
| `30` | `463858.7` | `472969.1` | `0.9807` | `-1.0` |

Unlike 2-point prime correlations ($(-\Lambda)^2 = +\Lambda^2$), this 3-point bilinear correlation reverses sign under M2 ($(-\Lambda)^3 = -\Lambda^3$, ratio `-1.0`).

---

### 3.3 Module 3 (`sl3-cubic`): $\mathrm{SL}_3$ Cubic Determinant Blade ($\mathrm{Sym}^2 \Delta$ / Ramanujan $\tau(p)$)

For the self-dual $\mathrm{SL}_3(\mathbb{Z})$ automorphic form $\mathrm{Sym}^2 \Delta$, the Satake parameters at prime $p$ are $(\alpha^2, 1, \beta^2)$ where $\alpha + \beta = \tau(p) p^{-11/2}$ and $\alpha \beta = 1$. Their complete homogeneous symmetric polynomials $h_k(p) = A(p^k, 1)$ obey the exact cubic determinant identity:

$$h_3(p) + h_1(p)^3 - 2 h_1(p) h_2(p) = e_3(p) = +1.$$

Under the Liouville parity flip $h_k(p) \mapsto (-1)^k h_k(p)$, the cubic determinant flips identically to $-1$. Over all 25 primes $p \le 97$ (computed from exact integer coefficients of $\Delta(q) = q \prod_{n \ge 1}(1 - q^n)^{24}$):
- $\max_{p \le 97} |\mathrm{CubicDet}_{\mathrm{true}}(p) - (+1)| = 8.88 \times 10^{-16}$,
- $\max_{p \le 97} |\mathrm{CubicDet}_{\mathrm{flip}}(p) - (-1)| = 8.88 \times 10^{-16}$.

**Structural Diagnostic**: This exact parity-breaking lock couples all three prime-power layers $(p, p^2, p^3)$ simultaneously. Restricting an operator solely to squarefree rough integers drops the $p^2, p^3$ layers and reverts to sign-flip invariance $h_1 \mapsto -h_1$.

---

### 3.4 Module 4 (`szego`): Kolmogorov–Szegő Toeplitz Spectral Entropy Ruler

Let $M_{\mathrm{crit}} = 16$ represent the subcritical horizon ($|\alpha| \le 1$) and $M_0 = M_{\mathrm{crit}} + 1 = 17$. Consider three spectral measures on $[-\pi, \pi]$ whose Toeplitz matrices $T_M(c)_{ij} = c_{|i-j|}$ are factored via exact Cholesky decomposition to obtain prediction variance $\sigma_{M-1}^2 = L_{M-1,M-1}^2 = \det(T_M) / \det(T_{M-1})$:

1. **Smooth AC**: flat density ($c_0 = 1$, $c_k = 0$ for $k \ne 0$).
2. **Dissociated Riesz Product (Continuous-Singular 367-Type Prototype)**:
   $$R_K(t) = \prod_{j=0}^{K-1} \bigl(1 + a \cos(M_0 3^j t)\bigr), \qquad a = 0.95,\; K = 6.$$
   Because $\{3^j\}$ is dissociated, every non-zero harmonic has $|k| \ge M_0 = 17 > M_{\mathrm{crit}}$, yielding **exact zero Fourier leakage** (`0.000e+00`) inside $1 \le |k| \le M_{\mathrm{crit}}$.
3. **Discrete Atomic Comb (`AH`-Type)**: periodic lattice comb with $c_k = 1$ iff $M_0 \mid k$.

| Order $M$ | Max Lag $M - 1$ | $\alpha = (M - 1)/M_{\mathrm{crit}}$ | Regime | Smooth AC $\sigma^2$ | Riesz Singular $\sigma^2$ | Atomic AH $\sigma^2$ |
| ---: | ---: | ---: | :--- | ---: | ---: | ---: |
| `9` | `8` | `0.50` | `SUBCRITICAL` | `1.000000` | `1.000000` | `1.000000` |
| `17` | `16` | `1.00` | `SUBCRITICAL` | `1.000000` | `1.000000` | `1.000000` |
| `18` | `17` | `1.06` | `SUPERCRITICAL` | `1.000000` | `0.774375` | `0.000000` |
| `35` | `34` | `2.12` | `SUPERCRITICAL` | `1.000000` | `0.774375` | `0.000000` |
| `55` | `54` | `3.38` | `SUPERCRITICAL` | `1.000000` | `0.599657` | `0.000000` |
| `110` | `109` | `6.81` | `SUPERCRITICAL` | `1.000000` | `0.518042` | `0.000000` |
| `160` | `159` | `9.94` | `SUPERCRITICAL` | `1.000000` | `0.429019` | `0.000000` |

**Entropy-Ruler Verdict**: For all $M - 1 \le M_{\mathrm{crit}}$ ($\alpha \le 1$), all three measure classes are information-theoretically indistinguishable ($\sigma^2 = 1.000000$). Crossing into the supercritical regime ($M - 1 \ge M_0$), the atomic AH comb suffers an instantaneous rank drop ($\sigma^2 = 0.000000$ at $M = 18$), whereas the continuous-singular Riesz product decays multiplicatively step-by-step starting from $1 - (a/2)^2 = 0.774375$.

---

### 3.5 Module 5 (`tao-dilation`): Tao Prime-Dilation Entropy & M2 Invariance Audit

On $[1, 30000]$ with logarithmic weights $w_n \propto 1/n$, comparing true Liouville $\lambda(n)$, its M2 sign flip $-\lambda(n)$, and a correlated Markov fake parity ($P(\text{stay}) = 0.75$):

| Sequence | Log-Avg Corr ($h = 1$) | $H(X_n \mid X_{n+1})$ (bits) | Mean Dilation Violation $X(pn) \ne -X(n)$ |
| :--- | ---: | ---: | ---: |
| `true_liouville` | `-0.07731` | `0.99568` | `0.00000` |
| `m2_flip_neg_liouville` | `-0.07731` | `0.99568` | `0.00000` |
| `correlated_markov_fake` | `+0.55536` | `0.76438` | `0.50443` |

**Honest M2 & Cross-Scale Diagnostic**:
1. Prime dilation immediately rejects correlated non-multiplicative fake parity (`0.50443` vs `0.00000`).
2. However, $\lambda(n)$ and $-\lambda(n)$ are **100% identical** under both $X(pn) = -X(n)$ and all 2-point correlations (`m2_corr_diff = 0.0`, `m2_entropy_diff = 0.0`). Pure prime dilation targets Chowla-type correlations of $\lambda$, not the Goldbach sign choice $1 - \lambda$ vs $1 + \lambda$.
3. Translating $\mu(qn) = -\mu(n)$ to frequency space shifts supercritical frequencies $\alpha_1 > 1$ at height $T_1$ into $\alpha_2 = \alpha_1 / (1 + \delta)$ at height $T_2 = T_1^{1+\delta}$ (e.g., $\alpha_1 \in \{1.01, 1.05, 1.15\}$ map into $\{0.808, 0.840, 0.920\} < 1$ for $\delta = 0.25$), showing that cross-scale height coupling is required rather than single-window limits.

---

### 3.6 Module 6 (`rough-control`): Dyadic Rough-Integer Anti-Cheat & Buyi Legendre Control

On the dyadic window $[4000, 8000]$ with roughness $z = 21 > 8000^{1/3}$, every rough integer $n$ with $P^-(n) > z$ strictly satisfies $\Omega(n) \in \{1, 2\}$ (`687` rough integers = `457` primes + `230` semiprimes, `strict_omega_in_1_2 = true`):

- **Parseval FFT vs. Exact Sparse 3-AP Consistency**: `fft_vs_sparse_abs_err = 2.15e-11` across all `26,801` rough 3-AP triples.
- **M2 Polarity Separation**: Rank-2 $L^2$ energy gives ratio `+1.0` (M2-blind), whereas the 3-AP cubic functional $\mathrm{AP}_3(c)$ gives ratio `-1.0` (M2-sensitive).
- **Anti-Cheat Lesson on Rough $\mathrm{AP}_3(\lambda)$ and Buyi Legendre Tensors**:
  - Even after removing macroscopic $1/\log n$ density drift via 16-bin detrending (`ap3_lambda_bin_detrended = +948.42` vs. 40 stratified permutations `23.13 +/- 319.28`, $Z = +2.90$), positive 3-AP bias on rough semiprimes is expected from elementary Type-I divisibility closure ($q \mid a$ and $q \mid b \implies q \mid c$ for $a + c = 2b$ and $q \in (z, \sqrt{2X}]$) and must **not** be misread as parity-breaking proof progress.
  - Because the Jacobi symbol satisfies quadratic reciprocity identically for all odd coprime integers (both primes and semiprimes), finite-modulus Buyi Legendre Gram matrices (`||G_P - G_S||_F = 0.26609`) and 3-body Buyi Legendre tensors $T_p = \mathbb{E}_{a+c=2b}[X_p(a)X_p(b)X_p(c)]$ for $p \in \{2, 3, 5, 7\}$ remain near zero (`|T_p(P) - T_p(S)| <= 0.032`).

---

## 4. Attribution & Provenance

See [`docs/attribution.d/parity_wall_forge.md`](../attribution.d/parity_wall_forge.md) and [`docs/attribution.d/rank3_bispectrum_szego_benchmark.md`](../attribution.d/rank3_bispectrum_szego_benchmark.md).
