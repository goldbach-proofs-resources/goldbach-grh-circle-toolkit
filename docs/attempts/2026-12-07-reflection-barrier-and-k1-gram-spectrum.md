# Quantitative Reflection Energy Barrier, 3-Layer Rough-5/18 Reduction, and `k = 1` Post-Cauchy-Schwarz Gram Spectrum

*Date: 2026-12-07 · Author: `@yxydw98` · Model/Harness: Gemini 4 Neon / Antigravity*

> **Honesty & Scope Notice.** This note distinguishes strictly between **(a) formally proved pure-Mathlib Lean 4.36.0 theorems** (in [ReflectionParityGramKit.lean](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean)) and **(b) finite numerical experiments** (computed in Python on explicit integers up to $N = 2^{20}$). None of the numerical evidence is claimed as a proof, and this note contains no open-task proof spoilers.

---

## 1. Front 1 Negative Diagnostic: Single-Stage Reflection Projections vs. Mollified Residuals

### 1.1 Formal Theorem (Proved in Lean 4.36.0)
In [`ReflectionParityGram.reflection_energy_barrier`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean), for any real weight $w$ on $\{1, \dots, N-1\}$ with reflection $(Jw)(n) = w(N-n)$, $R(N; u, v) = \sum_{n=1}^{N-1} u(n)v(N-n)$, and any orthogonal, reflection-compatible decomposition $w = w_V + w_\perp$ ($\langle w_V, w_\perp\rangle = 0$ and $\langle w_V, J w_\perp\rangle = 0$):
$$|R(N; w, w) - R(N; w_V, w_V)| \le \|w\|_2^2 - \|w_V\|_2^2.$$
For the prime weight $w(p) = \log p$, $\|w\|_2^2 \sim N \log N$ while $R(N) \sim \mathfrak{S}(N) N$. Thus no single-stage linear or theta-lift projection $P$ can certify $R(N) > 0$ via Cauchy-Schwarz on $(I - P)$ unless $V$ captures strictly more than $(1 - \mathfrak{S}(N)/\log N)$ of the prime $L^2$ energy.

### 1.2 Numerical Verification of Selberg Mollification & Quadratic Large Sieve
Using the exact identity [`mollified_residual_identity`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean) with Selberg's mollifier $\Lambda_R(n) = \sum_{d \mid n,\, d \le R} \mu(d)\log(R/d)$ and $e_R = \Lambda - \Lambda_R$ at $N = 200{,}000$ ($\mathfrak{S}(N) \approx 1.7604$, HL prediction $352{,}086.3$, actual $R(N) = 351{,}572.7$, $\|w\|_2^2 = 2{,}236{,}413.0$):

| $\theta$ ($R = N^\theta$) | $T_1 = R(\Lambda_R, \Lambda_R)$ | $T_2 = 2 R(\Lambda_R, e_R)$ | $T_3 = R(e_R, e_R)$ | $\|e_R\|_2^2$ | $\|e_R\|_2^2 / (\mathfrak{S}(N)N)$ |
|---:|---:|---:|---:|---:|---:|
| 0.20 ($R=11$) | 303,054.4 | +63,698.4 | -11,389.5 | 1,660,780.7 | 4.72× |
| 0.30 ($R=38$) | 351,053.6 | +19,257.1 | -14,947.4 | 1,398,883.5 | 3.97× |
| 0.40 ($R=131$) | 361,644.8 | -891.2 | -5,390.3 | 1,146,026.9 | 3.25× |
| 0.50 ($R=447$) | 359,458.6 | -3,884.0 | -211.3 | 900,091.5 | 2.56× |
| 0.61 ($R=1712$) | 355,829.8 | -739.1 | +272.7 | 634,384.1 | 1.80× |

Even at $\theta = 0.61$, where $T_3$ cancels to $0.08\%$ of $R(N)$, $\|e_R\|_2^2 \sim (1-\theta) N \log N$ remains strictly above $R(N)$ and diverges logarithmically.

Separately, evaluating the quadratic large sieve $\sum_{z < q \le 2000,\, q \nmid N} |\sum_{p \in C_N} w(N-p)\chi_q(N-p)|^2 / (D M)$ on central $N^{1/5}$-rough complements ($N=200{,}000$, $z=11$, $M=2170$, $D=298$ odd primes $q > z$) gives:
- True $\{0,1\}$ complements ($w \equiv 1$): **0.7201** (diagonal 1.0000);
- Selberg $\{0,2\}$ parity shadow ($w = 1 + \lambda(N-p)$): **1.5925** (diagonal 1.9300);
- Prime-deleted $\{0,1\}$ weight ($P_1 = 0$): **0.4873** (diagonal 0.5871).

Hence quadratic large sieves separate $\{0,2\}$-weighted parity shadows from $\{0,1\}$ weights via their $2\times$ $L^2$ diagonal inflation, but cannot detect a hypothetical $\{0,1\}$ Goldbach miss where real semiprimes carry the missing mass.

---

## 2. Front 2A: Exact 3-Layer (`z = N^(5/18)`) Rough-Parity Budget under Smooth-Moving Dispersion

When a linear lower sieve holds at level $\theta$ (e.g., classical BV/GRH $\theta = 1/2$, smooth-moving 2-factorable $\theta = 107/189$, or smooth-moving triply well-factorable $\theta = 139/228$ on smooth targets $N = 2^k$), setting $z = N^\alpha$ with $\alpha \ge 1/4$ eliminates all $\Omega \ge 4$ complements formally via [`rough_three_layer_parity_bridge`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean):
$$C = P_1 + P_2 + P_3, \qquad 2 P_1 = C - L - 2 P_3.$$

Numerical evaluation of the linear sieve lower density $M_{\mathrm{lo}} = \alpha^{-1} e^{-\gamma} f(\theta/\alpha)$, exact Hardy–Littlewood triple integral $P_3^{\mathrm{HL}}$, and switching upper bounds $P_3^{\mathrm{up}}$ (at conservative BV $4\times$ and TWF $3.2806\times$) for $\theta = 139/228 \approx 0.609649$:

| $\alpha$ ($z = N^\alpha$) | $1/\alpha$ | $s = \theta/\alpha$ | $M_{\mathrm{lo}}$ | $P_3^{\mathrm{HL}}$ | $P_3^{\mathrm{up}}$ (BV / TWF) | Margin $1 - 2 P_3^{\mathrm{up}}/M_{\mathrm{lo}}$ (BV / TWF) |
|---:|---:|---:|---:|---:|---:|---:|
| 0.2857 | 3.50 | 2.134 | 0.4119 | 0.0467 | 0.1868 / 0.1532 | +0.0929 / +0.2561 |
| **0.2778** ($5/18$) | **3.60** | **2.195** | **0.5837** | **0.0637** | **0.2546 / 0.2088** | **+0.1275 / +0.2844** |
| 0.2500 ($1/4$) | 4.00 | 2.439 | 1.1930 | 0.1472 | 0.5889 / 0.4830 | +0.0128 / +0.1904 |
| 0.2000 ($1/5$) | 5.00 | 3.048 | 2.3521 | 0.4061 | 1.6244 / 1.3322 | -0.3812 / -0.1328 |

At $\alpha = 5/18$, the triple-factor upper bound clears strictly below $M_{\mathrm{lo}}$ even with conservative BV switching, leaving a $+0.2844 M$ Liouville margin under TWF switching and zero $\Omega \ge 4$ terms.

---

## 3. Front 2B: Buchstab Surplus and Empirical Sub-Unity Decay of the `k = 1` Post-CS Gram Operator

By [`buchstab_k1_goldbach_extraction`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean), comparing $M_{\mathrm{lo}}(\theta, z)$ against the exact composite density $P_{\mathrm{comp}}^{\mathrm{HL}} = \alpha^{-1}\omega(\alpha^{-1}) - 1$ gives:

| Sieve Regime | Cutoff $z$ | $M_{\mathrm{lo}}$ | $P_{\mathrm{comp}}^{\mathrm{HL}}$ | Surplus $M_{\mathrm{lo}} - P_{\mathrm{comp}}^{\mathrm{HL}}$ |
|---|---:|---:|---:|---:|
| BV / GRH ($\theta = 1/2$, all even $N$) | $N^{1/6}$ | 2.7726 | 2.3685 | **+0.4040** |
| Smooth 2-factorable ($\theta = 107/189$, $N = 2^k$) | $N^{1/5}$ | 2.1360 | 1.8071 | **+0.3289** |
| Smooth TWF ($\theta = 139/228$, $N = 2^k$) | $N^{1/5}$ | 2.3519 | 1.8071 | **+0.5448** |

While Karalis–Cleveland (Dec 2026) obtain single-target bilinear cancellation for $N = mn + aq$ with $k \ge 7$ small prime factors ($Y \le \exp(L^{1/2})$) via high-moment random-line walks, numerical eigendecomposition of the exact post-Cauchy-Schwarz Gram matrix $G = F^T F = G_{\mathrm{diag}} + G_{\mathrm{off}}$ ([`bilinear_multiplier_post_cs_gram_bound`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean) + [`post_cs_gram_diag_off_split`](../../lean/GoldbachCircleToolkit/ReflectionParityGramKit.lean)) at **$k = 1$** ($a = p_1 \in [N^\rho, 2N^\rho]$ prime, $\rho = 0.45$, balanced box $M, K \in [0.45\sqrt{N}, 0.95\sqrt{N}]$) reveals clean $N^{-\rho/2}$ decay for **both** the diagonal and off-diagonal parts:

| $N$ | Mode ($\rho = 0.45$, $k = 1$) | $|\mathcal{A}|$ | `CS_tot` (all $\beta$, all $c$) | `diag` ($p_1 = p_2$) | `off+` ($p_1 \neq p_2$) | `CS_beta1` ($\beta=1$, all $c$) |
|---:|---|---:|---:|---:|---:|---:|
| $2^{16}$ | Control $\nu \equiv 1$ | 28 | 2.6108 | 1.5459 | 2.1990 | 2.3600 |
| $2^{16}$ | Möbius $\nu = \mu$ | 28 | 1.9581 | 1.5459 | 1.5432 | 0.9294 |
| $2^{18}$ | Control $\nu \equiv 1$ | 43 | 2.5053 | 1.2827 | 2.2127 | 2.3645 |
| $2^{18}$ | Möbius $\nu = \mu$ | 43 | 1.6267 | 1.2827 | 1.2486 | 0.7758 |
| $2^{20}$ | Control $\nu \equiv 1$ | 75 | 2.3290 | 0.9221 | 2.1612 | 2.2497 |
| $2^{20}$ | Möbius $\nu = \mu$ | 75 | **1.1838** | **0.9221** | **0.9604** | **0.6243** |

**Open Analytic Target Isolated.** Unlike BFI dispersion in $(m, q)$ (whose diagonal fails at $Q = K = N^{1/2}$), Cauchy-Schwarz in $q$ alone gives diagonal saving $1/\sqrt{|\mathcal{A}|} \approx \sqrt{\log N} N^{-\rho/2}$ for every $\rho > 0$, and the empirical off-diagonal operator $G_{\mathrm{off}}$ ($p_2 mn - p_1 rs = (p_2 - p_1)N$) likewise decays like $N^{-\rho/2}$. Establishing a rigorous low-moment spectral/Kloosterman bound on $G_{\mathrm{off}}$ at polynomial scale $Y = N^\rho$ ($\rho \in [1/5, 1/2)$) without high-moment walks remains the key open analytic bottleneck.
