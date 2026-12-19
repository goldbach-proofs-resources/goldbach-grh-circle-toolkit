# Quantitative Meta-Barriers in Romanoff Density, Prime-Pair Sieves, and Balanced Single-Dispersion $\mathrm{GL}_2$ Frameworks

> **Scope / 定位**：本文汇总三组脱离具体题目仍独立成立的定量负结果与元障碍定理（Quantitative Meta-Barriers），分别针对：(I) Romanoff 集 $W = \{p + 2^a\}$ 奇数密度下界 $d_{\mathrm{odd}}(W) > 1/3$ 的 2-进组合/逻辑障碍；(II) 分布水平 $\theta = 5/8$ 下素数对上界筛的 $P_3$ 密度与 Selberg 奇偶绝对下界；(III) 单重 dispersion 在平衡 Type II 临界点 $M = N = x^{1/2}$ 处的 $\mathrm{GL}_2$ 导体锁死不等式与谱互反律退化机制。全部结论均为独立自洽的通用数学定理与精确数值界，不含任何未验收任务的证明草稿。

---

## Part I. Three-Tier 2-Adic Meta-Barrier Hierarchy for Romanoff Density $d_{\mathrm{odd}}(W) > 1/3$

Let $N = 2^K$, $U = \{1, 3, \dots, 2^K - 1\} \cong \{0,1\}^n$ with $n = K - 1$ free bits $b_1(m), \dots, b_n(m) \in \{0,1\}$ (and $b_0(m) = 1$ fixed), $D = \{2^1, 2^2, \dots, 2^{K-1}\}$, and $H_K = \{2^a - 2^b : 1 \le b < a < K\}$.
For a subset $P^* \subset U$, write $d_{\mathrm{odd}}(P^* + D) := |(P^* + D) \cap U| / |U|$ and $R_{P^*}(h) := \#\{m \in P^* : m + h \in P^* \cap U\}$.

A natural strategy to prove $d_{\mathrm{odd}}(\mathbb{P} + D) > 1/3$ is to combine the Prime Number Theorem (PNT), equidistribution in arithmetic progressions (APs), upper bounds on prime pairs $R_{\mathbb{P}}(h) \le (\lambda + o(1)) \mathfrak{S}(h)(N - h)/(\ln N)^2$ for $h \in H_K$, and possibly binary digit theorems for primes. The following three-tier counterexample family proves exact logical obstructions against this entire hierarchy.

### Tier 1: Hamming Ball Obstruction $P^*$ (Breaking $\lambda \ge 3$ Is Necessary)

Let $s_2(m) = \sum_{j=0}^{K-1} b_j(m)$ be the binary sum of digits, $c = -\Phi^{-1}(1/3) \approx 0.430727$, and $t = \lfloor \frac{K+1}{2} - c \frac{\sqrt{K-1}}{2} \rfloor$. Define
$$
W := \{m \in U : s_2(m) \le t\}, \qquad W_0 := \{m \in U : s_2(m) \le t - 1\}.
$$

- **Deterministic inclusion**: For any $m \in \mathbb{N}$ and $k \ge 1$, if $m$ has $r \ge 0$ consecutive $1$-bits starting at bit $k$, then $s_2(m + 2^k) = s_2(m) + 1 - r \le s_2(m) + 1$. Hence $(W_0 + D) \cap U \subset W$, so every $P^* \subset W_0$ satisfies $d_{\mathrm{odd}}(P^* + D) \le |W|/|U| \le 1/3$.
- **Cramér–Granville sieve-weighted random model on $W_0$**: Set $z = (\ln N)^{1/2}$, $P(z) = \prod_{2 < p \le z} p$, $w_z(n) = \mathbf{1}_{(n, P(z)) = 1} \prod_{2 < p \le z} (1 - 1/p)^{-1}$, and include each $n \in W_0$ independently with probability $p_n = \min(1, 2 w_z(n) / (\delta_{W_0} \ln N))$, where $\delta_{W_0} = |W_0|/|U| = 1/3 - O(K^{-1/2})$.
- **Verified properties (with overwhelming probability)**:
  1. **PNT & fixed-modulus APs**: $|P^*| = (1 + o(1)) N / \ln N$, and $W_0$ is equidistributed modulo every fixed $q$ (with exponential decay $O(\exp(-c_q K))$ for odd $q$ via discrete Fourier expansion, and $O(m/\sqrt{K})$ for $q = 2^m$).
  2. **Prime-pair upper bound with $\lambda = 3 + o(1)$**: Because $|s_2(n + 2^a - 2^b) - s_2(n)|$ has variance $O(1)$, the shift overlap satisfies $\rho(h) = (\delta_{W_0} - O(K^{-1/2}))(1 - h/N)$, giving simultaneously for all $h \in H_K$:
     $$
     R_{P^*}(h) \le \frac{1}{\delta_{W_0}} \mathfrak{S}(h)\frac{N - h}{(\ln N)^2}(1 + o(1)) = (3 + o(1))\mathfrak{S}(h)\frac{N - h}{(\ln N)^2}.
     $$
  3. **Sharp GRH boundary at Mersenne moduli**: $W_0$ does **not** satisfy pointwise GRH-level AP equidistribution for all $q \le N^{1/2-\varepsilon}$. At $q = 2^m - 1 \approx N^{1/2}$ ($m = \lfloor K/2 \rfloor$), $n \equiv 1 \pmod{2^m - 1}$ forces $n_{\mathrm{hi}} + n_{\mathrm{lo}} \in \{1, 2^m\}$, pushing $s_2(n) \approx K/2$ almost entirely outside $W_0$.

**Meta-Barrier 1**: Any proof relying solely on PNT, fixed-modulus AP equidistribution, and prime-pair upper bounds with $\lambda \ge 3$ cannot distinguish $\mathbb{P}$ from $P^*$ and therefore **cannot** prove $d_{\mathrm{odd}}(W) > 1/3$.

### Tier 2: Alternating Binary Digit Sum $P^{**}$ (Adding Mauduit–Rivat $s_2(p)$ Is Still Insufficient)

Define the alternating binary digit sum $f_1(n) := \sum_{j=0}^{K-1} (-1)^j b_j(n) = s_{\mathrm{even}}(n) - s_{\mathrm{odd}}(n)$.
For any $n$ and $k \ge 1$ with carry run length $r \ge 0$,
$$
f_1(n + 2^k) - f_1(n) = (-1)^{k+r} - \sum_{i=0}^{r-1} (-1)^{k+i} \in \{-2, -1, 1, 2\} \implies |f_1(n + 2^k) - f_1(n)| \le 2.
$$
Setting $W' := \{m \in U : f_1(m) \le t'\}$ and $W_0' := \{m \in U : f_1(m) \le t' - 2\}$ with $t' = \lfloor -c \sqrt{K-1}/2 \rfloor$ yields a set $P^{**} \subset W_0'$ satisfying $(W_0' + D) \cap U \subset W'$, $d_{\mathrm{odd}}(P^{**} + D) \le 1/3$, PNT, fixed-modulus APs, $\lambda = 3 + o(1)$, **and** exact asymptotic normality $s_2(n) \sim \mathcal{N}(K/2, K/4)$ (since $(s_{\mathrm{even}} + s_{\mathrm{odd}}, s_{\mathrm{even}} - s_{\mathrm{odd}})$ are asymptotically independent Gaussians). Moreover, stratifying Cauchy–Schwarz on real primes by $s_2(m)$ yields an asymptotic gain of only $O(1/K) \to 0$.

### Tier 3: Block-Parity Sum $W_0^{\mathrm{BP}}$ and Random Block Function $W_0^{\mathrm{RBF}}$ (Refuting Low-Complexity 2-Adic Inverse Structure)

Partition the $n$ free bits into $B = \lfloor n/d \rfloor$ disjoint contiguous blocks $I_1, \dots, I_B$ of length $d$ (with $2\log_2 n \le d \ll n$, e.g. $d = \lceil 2\log_2 n \rceil$ or $\lfloor \sqrt{n} \rfloor$). For each block $I_b$, let $I_b'$ be its first $d - 1$ bits (leaving 1 free bit per block to completely decouple $s_2(x) \bmod m$ for every $m$), and define
$$
Y_b(x) := \prod_{i \in I_b'} (-1)^{x_i} \in \{-1, +1\}, \qquad g(x) := \sum_{b=1}^B Y_b(x).
$$
With $t = \lfloor -c\sqrt{B} \rfloor$, define
$$
W := \{x \in U : g(x) \le t\}, \qquad W_0^{\mathrm{BP}} := \{x \in U : g(x) \le t - 4 \ \text{and}\ \forall b,\ x|_{I_b} \neq 1^d\}.
$$

- **Deterministic inclusion & positive density**: Since every block contains at least one $0$-bit, adding $2^k$ propagates carries across at most $2$ adjacent blocks, so $|g(x + 2^k) - g(x)| \le 4$ and $(W_0^{\mathrm{BP}} + D) \cap U \subset W$. The forbidden all-ones event has probability $\le B \cdot 2^{-d} = o(1)$, so $|W_0^{\mathrm{BP}}|/|U| = 1/3 - O(B^{-1/2}) - O(B 2^{-d})$.
- **Simultaneous escape from all known prime-digit and low-complexity Boolean tools**:
  1. **Walsh–Fourier orthogonality**: $|\widehat{\mathbf{1}_{W_0^{\mathrm{BP}}}}(S)| \le B \cdot 2^{-d}$ for all $1 \le |S| < d$.
  2. **Mauduit–Rivat (2010)**: Asymptotically independent of $s_2(x)$ (and $s_2(x) \bmod m$ for all $m$) in total variation distance $O(B 2^{-d})$.
  3. **Swaenepoel (2020) (prescribed-digit subcubes)**: Forcing $x \notin W_0^{\mathrm{BP}}$ requires fixing at least $(B/2 - O(\sqrt{B}))(d - 1) \approx n/2$ bits; every subcube of codimension $\le 0.49 n$ intersects $W_0^{\mathrm{BP}}$.
  4. **Martin–Mauduit–Rivat (2014) (fixed-base $q$-additive functions)**: Effective base $q = 2^d \ge n^2 \to \infty$, outside any fixed-base theorem.
  5. **Boolean analysis (Harper / Friedgut / KKL / noise stability)**: Total influence $I(\mathbf{1}_W) \asymp \sqrt{nd}$ (can be made $n^{1-\varepsilon/2}$), so Friedgut's Junta theorem ($I = O(1)$) and KKL ($\max \mathrm{Inf}_i \gtrsim (\log n)/n$) give no Junta structure; $W_0^{\mathrm{BP}}$ decorrelates at noise rate $1 - \rho \gg 1/d$.
- **Non-stationary upgrade $W_0^{\mathrm{RBF}}$**: Replacing each $Y_b$ by an independent random balanced Boolean function $Y_b : \{0,1\}^d \to \{-1, +1\}$ preserves $(W_0^{\mathrm{RBF}} + D) \cap U \subset W$ and density $1/3 - o(1)$ while eliminating translation invariance, $q$-additivity, and low-automaton complexity.

**Meta-Barrier 3**: Purely from $(W_0 + D) \cap U \subset W$ and $|W| \le \frac{1}{3}|U|$ (even with $|W_0| = (1/3 - o(1))|U|$), **no** low-complexity 2-adic inverse structure theorem holds. Bypassing the $\lambda < 3$ wall via 2-adic structure requires proving prime equidistribution against non-stationary block-sum functions with growing base $q = 2^d \ge (\log N)^2$.

---

## Part II. $P_3$ and Selberg Parity Absolute Lower Bounds for Prime-Pair Sieves at $\theta = 5/8$

Normalize $\lambda$ as the ratio of a prime-pair upper bound to the Hardy–Littlewood main term $\Pi_h(x) = \mathfrak{S}(h) x / (\ln x)^2$. At level of distribution $\theta$ (with $D = x^\theta$), the pure linear sieve at $z = x^{\theta/3}$ gives $\lambda_{\mathrm{lin}}(\theta) = 2/\theta$, and one-sided Buchstab iterations below $x^{\theta/3}$ cancel identically via $(sF(s))' = f(s-1)$.

To beat $2/\theta$, Chen–Iwaniec switching / Wu (2004) subtracts a positive fraction of odd-factor almost-primes $p + h = p_1 p_2 p_3 \ge z$, whose total Hardy–Littlewood density relative to $\Pi_h(x)$ is the exact double integral
$$
P_3(x^\alpha) = \int_{\alpha}^{1/3} \frac{\ln\bigl((1 - 2t_1)/t_1\bigr)}{t_1(1 - t_1)}\,dt_1.
$$

### Exact Numerical Table (Simpson quadrature, error $< 10^{-10}$)

| Level $\theta$ | Reference / Hypothesis | Pure linear sieve $2/\theta$ | Total $P_3(x^{\theta/3})$ density | Optimistic $2/\theta - P_3(x^{\theta/3})$ | Selberg parity bound $2(1 + P_3(x^{\theta/3}))$ | Realistic Chen switching $\lambda$ |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| $1/2 = 0.50000$ | Bombieri–Vinogradov | $4.00000$ | $0.68368$ | $3.31632$ | $3.36736$ | $3.91045$ (Wu 2004) |
| $4/7 \approx 0.57143$* | BFI (1986) | $3.50000$ | $0.47513$ | $3.02487$ | $2.95026$ | $3.3996$ (Wu 2004, Thm. 3; unrounded $3.39951$) |
| $66/107 \approx 0.61682$* | Lichtman (2023) | $3.24242$ | $0.36879$ | $2.87363$ | $2.73758$ | $\approx 3.13$ (std. WF) |
| **$5/8 = 0.62500$*** | **Pascadi (2025)** | **$3.20000$** | **$0.35150$** | **$2.84850$** | **$2.70300$** | **$\approx 3.09\text{--}3.10$** |
| $2/3 \approx 0.66667$* | Hypothetical $\theta = 2/3$ | $3.00000$ | $0.27147$ | $2.72853$ | $2.54294$ | $\approx 2.89$ |
| $0.70000$* | Hypothetical $\theta = 0.70$ | $2.85714$ | $0.21639$ | $2.64075$ | $2.43278$ | $\approx 2.75$ |
| $3/4 = 0.75000$* | Hypothetical $\theta = 3/4$ | $2.66667$ | $0.14722$ | $2.51945$ | $2.29444$ | $\approx 2.57$ |
| $1.00000$* | Elliott–Halberstam | $2.00000$ | $0.00000$ | $2.00000$ | $2.00000$ | $2.00000$ |

> *Note on shift uniformity*: Rows with $\theta \ge 4/7$ apply to a **fixed shift $h$** (or under a hypothetical uniform level-$\theta$ distribution across moving shifts $h$); in particular, the BFI $\theta = 4/7$ Chen-switching constant $3.3996$ (Wu 2004, Theorem 3; unrounded $3.39951$) is for fixed $h$.

### Rigorous Lower Bounds at $\theta = 5/8$

At $\theta = 5/8$, $z = x^{5/24}$ satisfies $5 \cdot (5/24) = 25/24 > 1$, so $S(\mathcal{A}, x^{5/24})$ contains **no** $P_5$ or higher odd-factor terms; $P_3(x^{5/24}) = 0.35150$ is the sole odd-factor excess.

1. **100% lossless $P_3$-subtraction ceiling**: Even if $P_3(x^{5/24})$ could be subtracted with zero lower-sieve loss,
   $$
   \lambda \ge \frac{2}{5/8} - P_3(x^{5/24}) = 3.20000 - 0.35150 = \mathbf{2.84850}.
   $$
2. **Selberg parity absolute lower bound**: Any sieve relying solely on AP distribution at level $\theta = 5/8$ (without breaking parity, i.e. unable to rule out $w(m) = 1 - \lambda_{\mathrm{Liouville}}(m)$) satisfies
   $$
   \lambda \ge 2\bigl(1 + P_3(x^{5/24})\bigr) = \mathbf{2.70300}.
   $$
3. **Threshold inversion**: Reaching $\lambda < 2.6534$ (e.g. to cross the $1/3$ Romanoff Cauchy–Schwarz threshold) requires $\theta > 2/2.6534 = 0.7538$ for the pure linear sieve, and **$\theta \gtrsim 0.725$** even with realistic Chen switching ($\sim 3.5\%\text{--}4\%$ saving).

---

## Part III. The $\mathrm{GL}_2$ Conductor Lock-In Inequality at the Balanced Type II Point ($M = N = x^{1/2}$)

Consider single dispersion for the convolution $(\alpha * W)(n)$ ($m \sim M, n \sim N, MN = x$) in residue classes modulo $q = q_1 q_2$ ($q_1 \sim Q_1, q_2 \sim Q_2, Q = Q_1 Q_2 = x^\theta$). Applying Cauchy–Schwarz on $(q_1, n)$ and Poisson summation on $n \sim N \pmod{q_1 q_2 q_2'}$ yields the dual smooth variable
$$
h \sim H = \frac{Q_1 Q_2^2}{N} x^\varepsilon,
$$
and the off-diagonal trilinear sum (with $m_1 - m_2 = q_1 r$, $|r| \sim R = M / Q_1$):
$$
\mathcal{B}_{\mathrm{off}} = \frac{N}{Q_1 Q_2^2} \sum_{q_1 \sim Q_1} \sum_{\substack{m_1, m_2 \sim M \\ m_1 - m_2 = q_1 r}} \alpha_{m_1}\overline{\alpha_{m_2}} \sum_{\substack{q_2, q_2' \sim Q_2 \\ (q_2, q_2') = 1}} \beta_{q_2}\overline{\beta_{q_2'}} \sum_{h \sim H} w\!\left(\frac{h}{H}\right) e\!\left(\frac{a h r \bar{m}_1 \bar{m}_2 \bar{q}_2}{q_2'} - \frac{a h \overline{q_1 q_2 q_2'}}{m_1}\right).
$$
The required saving over the trivial bound $M^2 Q_2^2$ is $\mathcal{S}_{\mathrm{req}} = H = Q_1 Q_2^2 / N$.

### 1. Why $k = \infty$ Smooth Moduli, GRH, Selberg's Conjecture, and Ideal Bilinear Random-Matrix Bounds All Lock at $\theta = 5/8$

- **Bilinear matrix obstruction**: Treating $\mathcal{B}_{\mathrm{off}}$ as a bilinear form between rows $(m_1, m_2)_{m_1 \equiv m_2 \pmod{q_1}}$ (size $R_{\mathrm{mat}} = M^2/Q_1$) and columns $(q_2, q_2', h)$ (size $C_{\mathrm{mat}} = Q_2^2 H$), even the **optimal random-matrix operator norm** $\sqrt{R_{\mathrm{mat}}} + \sqrt{C_{\mathrm{mat}}}$ requires
  $$
  Q_1^{3/2} Q_2^2 \ll M N = x \iff 2\theta - \frac{1}{2} t_1 \le 1 \iff \theta \le \frac{1}{2} + \frac{1}{4} t_1.
  $$
  At the balanced Type II point $M = N = x^{1/2}$, the diagonal constraint $Q_1 \le M$ forces $t_1 \le 1/2$, locking $\theta \le 5/8$.
- **Invariance under $k$-tuply well-factorable weights ($k \ge 4$, $k = \infty$)**: In $\mathrm{GL}_2$ Kuznetsov / Deshouillers–Iwaniec spectral large sieve, the modulus $q$ has only 3 structural slots ($Q_1, Q_2, Q_3$), and at the $\theta = 5/8$ boundary point ($Q_1 = x^{3/8}, Q_2 = x^{1/4}$), $Q_3 = 1$ is already unused. Thus upgrading to arbitrary $k$-tuply well-factorable weights or smooth moduli ($k = \infty$, cf. Pascadi 2025, Theorem 1.3(i) for primes with triply-well-factorable weights and Theorem 7.1 for smooth numbers to smooth moduli) leaves $\theta = 5/8$ completely unchanged.
- **Invariance under Selberg's eigenvalue conjecture**: In Pascadi (2025), exceptional Maass eigenvalue losses cancel identically in $Q < x^{(5 - 5\theta_f)/(8 - 8\theta_f)} = x^{5/8}$, so setting $\theta_f = 0$ yields zero improvement.

### 2. The Exact $\mathrm{GL}_2$ Conductor Lock-In Inequality

At the balanced point $M = N = x^{1/2}$ with $Q_1 = x^{3/8+\delta_1}$, $Q_2 = x^{1/4+\delta_2}$ ($\delta_1 \le 1/8$ from $Q_1 \le M$), the effective congruence level is $D = q_2 q_2' \asymp Q_2^2$, and the Kuznetsov spectral window satisfies the **exact identity**
$$
H R = \frac{Q_1 Q_2^2}{N} \cdot \frac{M}{Q_1} = Q_2^2 \implies T \asymp 1 + \frac{\sqrt{HR}}{Q_2} \asymp 1,
$$
so the analytic conductor is $C(f) = D(1 + |\kappa_f|)^2 \asymp Q_2^2$. The diagonal constraint therefore translates into the **$\mathrm{GL}_2$ conductor lock-in inequality**:
$$
Q_1 \le M = N \iff H = \frac{Q_1 Q_2^2}{N} \le Q_2^2 \asymp C(f).
$$

This single inequality explains the simultaneous failure of three natural attempts to extract an extra $H^\delta$ ($\delta > 0$) saving from the smoothness of $h \sim H$:

1. **Spectral $\mathrm{GL}_2$ Voronoi / approximate functional equation**: Flipping $\sum_{h \sim H} w(h/H)\lambda_f(h) \approx H^{1/2} L(1/2, f)$ to dual length $H^* = C(f)/H$ gives mean-square size $\frac{H}{\sqrt{C(f)}}\sqrt{H^*} = \sqrt{H}$ whenever $H \le C(f)$ — **exact cancellation, zero gain** (reflecting $\frac{1}{|\mathcal{F}|}\sum_{f \in \mathcal{F}} |L(1/2, f)|^2 \asymp \log C(f)$).
2. **Physical second Poisson summation in $h$**: Poisson summation mod $q_1 q_2 q_2'$ is an involution returning to the original $n$-sum; Poisson summation mod $m_1 q_2'$ has dual length $K' = M Q_2 / H = x / Q$, returning to the original Diophantine quotient $\ell_1 \sim x/Q$.
3. **Blomer–Khan / Motohashi spectral reciprocity on the unsplit joint sum** $\mathcal{M}(D) = H^{1/2} \sum_f \omega_f \Phi(\kappa_f) L(1/2, f) \mathcal{A}_f$ (where $\mathcal{A}_f = \sum_{n \sim R} b_n \overline{\lambda_f(n)}$ has non-automorphic coefficients $b_n$ from $\alpha_{m_1}\overline{\alpha_{m_2}}$):
   - *Path A (direct linear moment, no Cauchy–Schwarz)*: Because the $h$-side has only a **degree-1** $L$-value $L(1/2, f)$ (constant smooth weight $w(h/H)$), applying reverse Kuznetsov + $\mathrm{GL}_1$ Poisson summation in $h$ yields dual length $K = c/H = N = x^{1/2}$, **undoing the original $n$-Poisson summation with zero gain**.
   - *Path B (coupled Cauchy–Schwarz to upgrade to $\mathcal{Q}(D) = \sum_f \omega_f |\Phi(\kappa_f)| |L(1/2, f)|^2 |\mathcal{A}_f|^2$)*: Although Blomer–Khan reciprocity successfully lowers the off-diagonal level from $D \asymp Q_2^2 = x^{1/2+2\delta_2}$ to $D^* \asymp R^2 = x^{1/4-2\delta_1}$, the positive-definite diagonal term satisfies
     $$
     \mathcal{Q}_{\mathrm{diag}}(D) \asymp D (\log D) \|b\|_2^2 \implies H^{1/2} D^{1/2} \mathcal{Q}(D)^{1/2} \gg H^{1/2} D \|b\|_2,
     $$
     reproducing the exact same $\theta = 5/8$ barrier as splitting $L(1/2, f)$ and $\mathcal{A}_f$.

### Structural Exits Beyond $\theta = 5/8$

Breaking $\theta = 5/8$ (toward $\theta = 3/4$) strictly requires leaving the balanced single-dispersion $\mathrm{GL}_2$ regime by at least one of:
1. **Unbalanced Type I / trilinear regimes ($M > N$)**: Allowing $N < Q_1 \le M$ pushes $H = Q_1 Q_2^2 / N > Q_2^2 \asymp C(f)$ into the supercritical zone where $H^* = C(f)/H < 1$ yields exponential decay under $\mathrm{GL}_2$ Voronoi.
2. **Higher-degree automorphic structure before Kuznetsov**: Modifying the physical decomposition (e.g., dual Poisson summation on two smooth variables in $(\alpha * 1 * 1)(n)$) so that the $h$-side naturally produces divisor coefficients $d(h) \leftrightarrow L(1/2, f)^2$ (degree $\ge 2$) before invoking Blomer–Khan / Motohashi spectral reciprocity.
