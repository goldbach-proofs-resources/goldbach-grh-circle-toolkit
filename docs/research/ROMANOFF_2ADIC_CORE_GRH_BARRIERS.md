# 2-Adic Core, GRH Short-Interval Variance, Hypercube Spectral, and Local Weighted Cauchy–Schwarz Barriers for Romanoff Density

> **Scope / 定位**：本文汇总五组脱离具体题目仍独立成立的通用数学工具与定量障碍定理，涵盖：(I) 高位 Cayley 图 $G_K$ 的移位刚性谱 $\Lambda_\eta$ 与 Selberg (1943) RH 短区间 $L^2$ 方差消灭定理；(II) GRH 下模 $2^m q$ 短区间方差（$2^m$ 精确相消）、单调上包络引理与次弧 $L^2$ 双重硬墙；(III) 配对基 4 差值二次型 $F_\pi(x) \bmod 29$ 同时逃逸 GRH、Mauduit–Rivat 与固定阶 Gowers $U^d$ 的反例构造；(IV) 超立方体 $Q_L$ 二阶谱 / SDP 松弛的严格 No-Go 定理与 $V_6$ 基准构造；(V) 小奇模数局部加权 Cauchy–Schwarz 对 Romanoff 密度下界的精确 Jensen 天花板 $1/(\lambda + (\ln 2)/2)$。全部结论均严格区分无条件与 RH/GRH 条件假设，数值表均标注为数值验证，不含任何未验收任务的证明草稿或私有路径。

---

## Part I. Shift-Rigid Spectrum $\Lambda_\eta$ on $G_K$ and Selberg's RH Short-Interval $L^2$ Variance Theorem

Let $X = 2^L$, $U_L = \{x \in (0, 2^L) : 2 \nmid x\}$ ($|U_L| = 2^{L-1}$), and $D = \{2^k : 1 \le k \le L - 1\}$. Split $x = y \cdot 2^{L-K} + z$ with low part $z \in [0, 2^{L-K})$ odd and high part $y \in \mathbb{Z}/2^K\mathbb{Z}$. For high shifts $k = (L - K) + j$ ($0 \le j < K$), $x + 2^k = (y + 2^j)\cdot 2^{L-K} + z \pmod{2^L}$ leaves $z$ unchanged and acts on $y$ via the directed Cayley graph $G_K = \operatorname{Cay}(\mathbb{Z}/2^K\mathbb{Z}, S_K)$, $S_K = \{2^0, 2^1, \dots, 2^{K-1}\}$.

### 1.1 Spectral Concentration on $G_K$ and Refutation of High-Bit Pseudorandom Cores

Define the averaging operator $(Tf)(y) = \frac{1}{K}\sum_{j=0}^{K-1} f(y + 2^j \bmod 2^K)$ on $\mathbb{Z}/2^K\mathbb{Z}$. In the additive Fourier basis $e_\xi(y) = e(\xi y / 2^K)$, $T$ is diagonal with eigenvalues
$$
\lambda(\xi) = \frac{1}{K} \sum_{j=0}^{K-1} e\!\left(\frac{\xi \cdot 2^j}{2^K}\right), \qquad \Lambda_\eta := \{\xi \in \mathbb{Z}/2^K\mathbb{Z} \setminus \{0\} : |\lambda(\xi)| \ge \eta\}.
$$

**Theorem 1.1 (High-Bit Spectral Concentration, unconditional).**
Let $A, B \subset \mathbb{Z}/2^K\mathbb{Z}$ satisfy $\mu(A) = \alpha > 0$, $\mu(B) = \beta \le 1/3$, and suppose every $y \in A$ has at least $(1 - \delta)K$ indices $j \in [0, K-1]$ with $y + 2^j \in B$ ($\delta < 1 - \beta$). Setting $\eta = \frac{1 - \delta - \beta}{2}\sqrt{\alpha/\beta}$,
$$
\sum_{\xi \in \Lambda_\eta} |\widehat{\mathbf{1}_A}(\xi)|^2 \ge \frac{(1 - \delta - \beta)^2}{4\beta}\alpha^2.
$$

*Proof.* From $\langle \mathbf{1}_A, T\mathbf{1}_B \rangle \ge (1 - \delta)\alpha$, Parseval gives $(1 - \delta)\alpha \le \alpha\beta + \sum_{\xi \neq 0} \lambda(\xi)\widehat{\mathbf{1}_A}(\xi)\overline{\widehat{\mathbf{1}_B}(\xi)}$. Splitting into $\Lambda_\eta$ and $\Lambda_\eta^c$, the tail is bounded by $\eta\sqrt{\alpha\beta} = \frac{1-\delta-\beta}{2}\alpha$, and Cauchy–Schwarz on $\Lambda_\eta$ yields the claim. $\square$

**Proposition 1.2 (Exponential Thinness of $\Lambda_\eta$, proof sketch / claim).**
Truncating the binary expansion of $\xi \cdot 2^j / 2^K \pmod 1$ at $m = \lceil \log_2(4/\eta) \rceil$ bits and partitioning $j$ into $m$ residue classes modulo $m$ yields $m$ independent-summand groups. By Hoeffding's inequality and a union bound (proof sketch),
$$
|\Lambda_\eta| \le 2^{(1 - c(\eta))K}, \qquad c(\eta) = \Omega\!\left(\frac{\eta^2}{\log(2/\eta)}\right) > 0.
$$
Consequently, no Fourier-flat high-bit pseudorandom set ($\max_{\xi \neq 0}|\widehat{\mathbf{1}_A}(\xi)| \le 2^{-(1/2 - c(\eta)/3)K}$) can satisfy $A + S_K \subset B$ (even for $(1-o(1))K$ shifts) with $\mu(B) \le 1/3$.

### 1.2 Selberg's RH Short-Interval $L^2$ Variance Elimination of Arbitrary High-Bit Sets

Let $\Lambda_{\mathrm{high}}(y) := \frac{1}{H}\sum_{z \in [0, H)} \Lambda(y H + z)$ with $H = 2^{L-K}$. By **Selberg (1943)** under the **Riemann Hypothesis (RH)**,
$$
\frac{1}{X} \int_0^X \left|\frac{\psi(x + H) - \psi(x)}{H} - 1\right|^2 dx \ll \frac{(\log X)^2}{H} \qquad (H \ge (\log X)^2).
$$
Decomposing the continuous integral by $x = yH + t$ ($t \in [0, H)$) and averaging over the shift $t$ (or embedding the aligned blocks $[yH, (y+1)H)$ into continuous short-interval averages via a discrete Plancherel / explicit-formula bound) passes from all starting points $x$ to the aligned-block variance $\operatorname{Var}_y(\Lambda_{\mathrm{high}}(y)) = \sum_{\xi \neq 0} |\widehat{\Lambda_{\mathrm{high}}}(\xi)|^2 \ll L^2 / H$.

**Corollary 1.3 (RH Elimination of Pure High-Bit Sets, conditional on RH).**
For **any** subset $W_0 \subset U_L$ depending only on the top $K$ bits (no $D$-invariance or low-complexity assumption required), as soon as the unexamined low-bit block has width $L - K \ge 3\log_2 L$ (i.e., $H \ge L^3$),
$$
\left|\mathbb{E}_y\bigl[\Lambda_{\mathrm{high}}(y)\,\mathbf{1}_{W_0}(y)\bigr] - \mu(W_0)\right| \le \sqrt{\operatorname{Var}(\Lambda_{\mathrm{high}})\cdot \mu(W_0)} \ll \frac{L}{\sqrt{H}}\sqrt{\mu(W_0)} = o(1).
$$
In contrast to pointwise RH short-interval PNT (which requires $H \ge X^{1/2+\varepsilon}$), $L^2$-averaged RH variance eliminates every pure high-bit set down to $H \gg L^2 \to \infty$.

---

## Part II. GRH Short-Interval Variance Modulo $2^m q$, Exact $2^m$ Cancellation, and Minor-Arc Hard Walls

Decompose each odd $x \in U_L$ across an arbitrary contiguous bit block $I = [m, m + \Delta)$ ($0 \le m < m + \Delta \le L$, $H = 2^{m+\Delta} \le X = 2^L$):
$$
x = y \cdot 2^{m+\Delta} + u \cdot 2^m + z, \qquad y \in [0, 2^{L-m-\Delta}),\ u \in [0, 2^\Delta),\ z \in (\mathbb{Z}/2^m\mathbb{Z})^\times.
$$
Let $\tilde{\Lambda}(n) = \frac{1}{2}\Lambda(n)$ (so $\mathbb{E}_{U_L}[\tilde{\Lambda}] = 1 + o(1)$). For any odd integer $q \ge 1$, set $Q = 2^m q$ ($\varphi(Q) = 2^{m-1}\varphi(q)$) and define the discrete short-interval AP variance
$$
V(X, H; Q) := \frac{1}{\varphi(Q)} \sum_{a \in (\mathbb{Z}/Q\mathbb{Z})^\times} \frac{1}{X/H} \sum_{y=0}^{X/H - 1} \left|\frac{\varphi(Q)}{H}\bigl(\psi((y+1)H; Q, a) - \psi(yH; Q, a)\bigr) - 1\right|^2.
$$

### 2.1 GRH Short-Interval Variance Modulo $2^m q$ and Monotone Upper-Envelope Lemma

**Theorem 2.1 (GRH Short-Interval Variance mod $2^m q$, conditional on GRH).**
Under GRH, for any odd $q \ge 1$ and $H = 2^{m+\Delta} \le X = 2^L$ with $H \ge L^2$,
$$
V(X, H; 2^m q) \ll \frac{\varphi(q)\bigl(\log(q \cdot 2^{L-\Delta})\bigr)^2}{2^{\Delta + 1}} \ll \frac{\varphi(q)\, L^2}{2^\Delta}.
$$

*Proof outline.* By orthogonality of Dirichlet characters $\chi \bmod Q$,
$$
V(X, H; Q) = \frac{1}{H^2} \sum_{\chi \bmod Q} \left(\frac{1}{X/H} \sum_{y=0}^{X/H - 1} \bigl|\Delta_H \psi(yH, \chi) - \mathbf{1}_{\chi = \chi_0} H\bigr|^2\right),
$$
where $\chi_0$ is the principal character modulo $Q$. Under GRH, the explicit formula and a discrete Plancherel/Hilbert bound directly on the aligned grid $yH$ (equivalently, passing from continuous Selberg-type averages over $x$ to aligned blocks $[yH, (y+1)H)$ via shift averaging $x = yH + t$) give $\frac{1}{X/H}\sum_y |\Delta_H \psi(yH, \chi) - \mathbf{1}_{\chi = \chi_0} H|^2 \ll H(\log(QX/H))^2 + (\log QX)^4$ for each $\chi \bmod Q$. Summing over all $\varphi(Q) = 2^{m-1}\varphi(q)$ characters, the factor $2^m$ cancels identically against $H = 2^{m+\Delta}$. $\square$

**Lemma 2.2 (Monotone Upper-Envelope Lemma, conditional on GRH).**
For any $W_0 \subset U_L$, block $I = [m, m + \Delta)$, and odd $q \ge 1$, define the cylindrical mod-$q$ upper envelope
$$
W_0^{+, I, q} := \left\{(y, u, z) \in U_L : \exists\, u' \in [0, 2^\Delta),\ u' \equiv u \pmod q,\ (y, u', z) \in W_0\right\},
$$
and $W_0^{\times, q} := W_0^{+, I, q} \cap \{x : (x, q) = 1\}$. Since $\tilde{\Lambda} \ge 0$ and $\mathbf{1}_{W_0} \le \mathbf{1}_{W_0^{+, I, q}}$, GRH yields
$$
\mathbb{E}_{x \in U_L}\bigl[\tilde{\Lambda}(x)\,\mathbf{1}_{W_0}(x)\bigr] \le \frac{q}{\varphi(q)}\mu\bigl(W_0^{\times, q}\bigr) + O\!\left(\sqrt{\frac{\varphi(q)\,L^2}{2^\Delta}}\right).
$$
The error term is $o(1)$ whenever $\varphi(q) = o(2^\Delta / L^2)$.

- **Consequences**:
  1. Any set $W_0$ skipping a contiguous bit band of width $\Delta \ge 3\log_2 L$ (with arbitrary nonlinear entanglement between low bits $z$ and high bits $y$) is eliminated under GRH ($q = 1$).
  2. Full-$L$-bit polytope cores $W_0^{\mathrm{polytope}}(\mathrm{full}) = \{x : \max_{r \le R} L^{-1/2}\langle v_r, z(x) \rangle \le t_1\}$ ($R \le 2^{o(L/(\log L)^2)}$) and block-extremal cores $F_{\mathrm{block}}(x) = \max_{b \le B} Z_b(x)$ satisfy $\mu(W_0^{+, I, 1}) = \mu(W_0) + o(1)$ on $I = [0, \lceil 3\log_2 L \rceil)$ and are eliminated under RH alone ($m = 0, q = 1$).
  3. Small-odd-modulus periodic cores such as $W_0 = \{x \equiv g(y, z) \pmod{15}\}$ (which have full $q = 1$ envelope $W_0^{+, I, 1} = U_L$) are eliminated under GRH via $q = 15$ (more generally any $q = o(2^\Delta / L^2)$).

### 2.2 Dual Hard Wall for Block Minor-Arc $L^2$ Cauchy–Schwarz

Expanding $\mathbf{1}_{W_0}(y, u, z) = \sum_{\xi \in \mathbb{Z}/2^\Delta\mathbb{Z}} c_\xi(y, z) e(\xi u / 2^\Delta)$ and setting $S(y, z; \xi) := 2^{-\Delta}\sum_{u=0}^{2^\Delta - 1} \tilde{\Lambda}(yH + u 2^m + z) e(\xi u / 2^\Delta)$, the minor-arc $L^2$ variance $V_{\mathrm{minor}}(\Lambda_\eta^{(\Delta)}) := \sum_{\xi \in \Lambda_\eta^{(\Delta)} \cap \mathfrak{m}} \mathbb{E}_{y,z}[|S(y, z; \xi)|^2]$ satisfies the exact identity
$$
\mathbb{E}_{y, z}\bigl[|S(y, z; \xi)|^2\bigr] = \frac{1}{2^\Delta}\mathbb{E}_{U_L}[\tilde{\Lambda}^2] + \frac{1}{2^\Delta}\sum_{0 < |h| < 2^\Delta}\left(1 - \frac{|h|}{2^\Delta}\right) e\!\left(\frac{\xi h}{2^\Delta}\right) R_2(X; h \cdot 2^m) + O\!\left(\frac{L^2}{2^{L-m-\Delta}}\right),
$$
where $\mathbb{E}_{U_L}[\tilde{\Lambda}^2] = \frac{L\ln 2}{2} + O(1)$ and $R_2(X; d) := \mathbb{E}_{U_L}[\tilde{\Lambda}(x)\tilde{\Lambda}(x+d)]$.

**Theorem 2.3 (Dual Minor-Arc Hard Wall).**
1. **Unconditional diagonal divergence**: There exists an absolute constant $C > 0$ such that $|\Lambda_\eta^{(\Delta)}| \ge 2^{(1 - C\eta^2)\Delta}$ for $\eta \in (0, 1/4)$. Thus the diagonal contribution alone satisfies
   $$
   V_{\mathrm{minor}}^{\mathrm{diag}}\bigl(\Lambda_\eta^{(\Delta)}\bigr) \ge \frac{L\ln 2}{2}\cdot 2^{-C\eta^2\Delta}(1 + o(1)),
   $$
   which diverges as $\Omega(L^{1 - 3C\eta^2})$ at $\Delta = \lceil 3\log_2 L \rceil$.
2. **GRH short-block minor-arc barrier (proof sketch / claim)**: Even after enlarging $\Delta$ (with $2^\Delta \ll X^{1/2}$), pointwise GRH minor-arc bounds $|T(\alpha)| \ll X L^2 / \sqrt{Q}$ ($Q \le X^{1/2}$) give only $\mathbb{E}_{y,z}[|S(y, z; \xi)|^2] \ll \frac{X L^4}{Q \cdot 2^\Delta} \to +\infty$. Proving $\mathbb{E}_{y,z}[|S(y,z;\xi)|^2] = o(1)$ for $2^\Delta \ll X^{1/2}$ is expected to be logically equivalent to cancellation in short-shift prime-pair autocorrelations $R_2(X; h \cdot 2^m)$, beyond GRH.

---

## Part III. Paired Base-4 Difference Quadratic Form Modulo 29: Simultaneous Escape from GRH, Mauduit–Rivat, and Gowers $U^d$

### 3.1 Anatomy of Mauduit–Rivat (2010) on General $D$-Invariant Cores

In the Type II sum $S_{\mathrm{II}} = \sum_{m \sim M}\sum_{n \sim N} a_m b_n f(mn)$ ($MN \asymp 2^L$), Weyl–van der Corput differencing ($|r| < R$, $MR \approx 2^{\lambda L}$) splits into two steps at cut $\mu = \lambda L + \rho$ ($\rho = C\log L$):
1. **Carry Lemma (universally valid)**: For all but $O(2^{-\rho})$ pairs $(m, n)$, $(mn + mr)_{\mathrm{hi}} = (mn)_{\mathrm{hi}}$. This is pure binary arithmetic and holds for arbitrary $f$.
2. **High-bit elimination (exact failure point)**: For $q$-additive functions (Mauduit–Rivat 2010, rank $1$) or finite-automaton extensions (Müllner 2017, low rank), freezing $(mn)_{\mathrm{hi}}$ cancels the high bits in $f(mn)\overline{f(mn+mr)}$. When $f(x_{\mathrm{hi}} 2^\mu + x_{\mathrm{lo}})$ has exponential approximate rank $2^{\Omega(L)}$, high-bit elimination breaks down completely.

### 3.2 Explicit Construction $F_\pi(x) \bmod 29$

Let $L = 4M$ and write the $2M$ base-4 digit differences as
$$
d_t(x) := \epsilon_{2t}(x) - \epsilon_{2t+1}(x) \in \{-1, 0, +1\}, \qquad t = 0, 1, \dots, 2M - 1.
$$
*(Remark: since $x \in U_L$ is odd, $\epsilon_0(x) = 1$ is forced, so $d_0(x) = 1 - \epsilon_1(x) \in \{0, 1\}$; this single boundary digit does not affect any of the asymptotic estimates below.)*
For a fixed-point-free involution $\pi$ on $\{0, \dots, 2M-1\}$ (either the symmetric pairing $\pi(t) = M + t \bmod 2M$ giving $F_{\mathrm{sym}}(x) = \sum_{t=0}^{M-1} d_t(x) d_{M+t}(x) \pmod{29}$, or a fixed pseudorandom involution $\pi$ crossing every macroscopic cut $\mu = \beta L$), define
$$
F_\pi(x) := \frac{1}{2}\sum_{t=0}^{2M-1} d_t(x)\, d_{\pi(t)}(x) \pmod{29},
$$
$$
W_0 := \{x \in U_L : F_\pi(x) \equiv 0 \pmod{29}\}, \qquad W := \{x \in U_L : F_\pi(x) \bmod 29 \in [-4, 4]\}.
$$

**Theorem 3.1 (Deterministic $D$-Invariance and Triple Escape).**
1. **Exception-free $D$-invariance and density (unconditional)**: Adding $2^k$ flips every complete interior base-4 pair $(1, 1) \mapsto (0, 0)$, preserving $d_t = 0$ identically regardless of $d_{\pi(t)}$. Only the start and end pairs of the carry chain can change ($|\Delta d| \le 2$ each), so $|F_\pi(x + 2^k) - F_\pi(x)| \le 4$ for **all** $x \in U_L$ and **all** $k \in [1, L - 1]$, giving $(W_0 + 2^k) \cap U_L \subset W$. Moreover, $\mu(W_0) = \frac{1}{29} + O(e^{-c_0 M})$ and $\mu(W) = \frac{9}{29} + O(e^{-c_0 M}) < \frac{1}{3}$.
2. **Escape from Mauduit–Rivat (2010) and finite-automaton extensions (proof sketch / claim)**: For $s \not\equiv 0 \pmod{29}$, the $3 \times 3$ kernel $K_s(u, v) = e(\frac{s}{29}uv)$ ($u, v \in \{-1, 0, +1\}$) has full rank $3$, so $e(\frac{s}{29}F_\pi)$ has exact rank $3^{\Omega(L)}$ across every macroscopic cut $\mu = \beta L$ (with Frobenius relative approximation error $1 - o(1)$ for any rank $< 2^{cL}$).
3. **Escape from GRH mod $2^m q$ short-interval variance (proof sketch / claim)**: Since $\gcd(29, 3) = 1$, for every active base-4 digit ($d_{\pi(t)} = \pm 1$) the single-digit factor $\frac{1}{4}(1 + e(3\alpha) + e(\alpha + \phi) + e(2\alpha - \phi))$ ($\phi = \pm s/29$) has modulus $\le 1 - c_{29} < 1$ uniformly in $\alpha \in \mathbb{R}/\mathbb{Z}$. Hence $W_0$ has full monotone upper envelope $\frac{q}{\varphi(q)}\mu(W_0^{+, I, q} \cap (\mathbb{Z}/q\mathbb{Z})^\times) = 1 - o(1)$ for every macroscopic block $\Delta = \alpha L$ and every odd $q = o(2^\Delta / L^2)$ (including Mersenne moduli $q = 2^{r'} - 1$).
4. **Escape from fixed-order Gowers $U^d$ norms (proof sketch / claim)**: For every fixed $d \ge 2$, the $d$-fold carry chain forms a constant-state Markov chain and $\gcd(29, 3) = 1$ prevents local polynomial phase resonance, yielding $\| \mathbf{1}_{W_0} - \mu(W_0) \|_{U^d(U_L)} = O_d(2^{-c_d L})$.

The table below compares $F_\pi(x) \bmod 29$ against the **Tier 1** ($w(x) \le \frac{L}{2} - c\sqrt{L}$, Hamming-weight low-tail set) and **Tier 2** ($w_{\mathrm{alt}}(x) \bmod 16$, alternating-digit-sum set) constructions introduced in [`docs/research/ROMANOFF_SIEVE_GL2_BARRIERS.md`](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/blob/main/docs/research/ROMANOFF_SIEVE_GL2_BARRIERS.md) (PR #418).

| Criterion / Tool | Tier 1: $w(x) \le \frac{L}{2} - c\sqrt{L}$ (#418) | Tier 2: $w_{\mathrm{alt}}(x) \bmod 16$ (#418) | $F_\pi(x) \bmod 29$ |
| :--- | :--- | :--- | :--- |
| **GRH mod $2^m q$ variance** | Eliminated by $q = 2^{r'} - 1$ | Escapes | **Escapes** |
| **Global Fourier / fixed $U^d$** | Eliminated by $U^2$ | Escapes | **Escapes** ($O_d(2^{-c_d L})$) |
| **Mauduit–Rivat / finite automata** | Eliminated | Eliminated | **Escapes** (rank $3^{\Omega(L)}$) |
| **Strict $D$-invariance ($\mu(W) < 1/3$)** | Asymptotic ($L \to \infty$); fails at some finite $K$ (e.g. $K = 21$) | Holds ($5/16$) | **Exception-free ($9/29 < 1/3$)** |

---

## Part IV. Hypercube $Q_L$ Second-Order Spectral / SDP No-Go and the $V_6$ Benchmark

Consider the carry-free hypercube model $Q_L = \{0, 1\}^L$ with generator set $D = \{e_1, \dots, e_L\}$ (Walsh eigenvalues $\lambda(S) = 1 - 2|S|/L$), density $\mu(B) = c/L$ ($c = 2/\ln 2 \approx 2.8854$), support bound $\mu(W) = \mu(B + D) \le 1/3$, and pointwise 2-point correlation bound
$$
\rho_B(e_i + e_j) := \frac{\mathbb{E}_{x \in Q_L}[\mathbf{1}_B(x)\mathbf{1}_B(x + e_i + e_j)]}{\mu(B)^2} \le \lambda_0 \qquad (\forall\, 1 \le i < j \le L).
$$

### 4.1 Strict Second-Order Spectral / SDP No-Go Theorem

Let $E(S) := \widehat{\mathbf{1}_B}(S)^2 / \mu(B)^2 \ge 0$ ($E(\emptyset) = 1$). The second-order constraints are: (i) $\sum_{S \neq \emptyset} E(S) = L/c - 1$; (ii) $\sum_{S \neq \emptyset} \lambda(S)^2 E(S) \ge \mu(W)^{-1} - 1 \ge 2$; (iii) $\rho_B(e_i + e_j) = 1 + \sum_{S \neq \emptyset} E(S)(-1)^{\mathbf{1}_{i \in S} + \mathbf{1}_{j \in S}} \le \lambda_0$ for all $i \neq j$.

**Proposition 4.1 (Second-Order / SDP Spectral Escape No-Go, unconditional).**
For every $\lambda_0 > 3 - 1/c \approx 2.6534$ and all sufficiently large $L$, there exists a nonnegative $S_L$-invariant spectral measure $E(S) \ge 0$ satisfying (i)–(iii) with **100% of its nonzero-frequency energy supported on $|\lambda(S)| = \sqrt{2c/L} + O(L^{-1}) = o(1)$**.

*Proof.* Set $k_0 := \lceil L/2 + \sqrt{cL/2} \rceil + 1$ and place total mass $L/c - 1$ uniformly on $\{S \subseteq [L] : |S| = k_0\}$. Then $|\lambda(k_0)| = (2k_0 - L)/L \ge \sqrt{2c/L} + 2/L$ with $\lambda(k_0) = -\sqrt{2c/L} + O(L^{-1})$, so $\lambda(k_0)^2 \ge \frac{2c}{L} + \frac{4\sqrt{2c}}{L^{3/2}}$ and
$$
\sum_{S \neq \emptyset} \lambda(S)^2 E(S) = \left(\frac{L}{c} - 1\right)\lambda(k_0)^2 \ge 2 + \frac{4\sqrt{2}}{\sqrt{cL}} - O(L^{-1}) > 2
$$
for all sufficiently large $L$, so constraint (ii) holds strictly with margin $\Omega(L^{-1/2})$. By $S_L$-invariance, every pair satisfies
$$
\rho(e_i + e_j) = \overline{\rho} = 1 + \left(\frac{L}{c} - 1\right)\frac{L\lambda(k_0)^2 - 1}{L - 1} = 3 - \frac{1}{c} + O(L^{-1/2}) \approx 2.6534 < \lambda_0. \qquad \square
$$
Thus no linear/second-order Fourier inequality or SDP relaxation using only $\mu(B) = c/L$, $\mu(W) \le 1/3$, and pointwise 2-point correlation bounds can rule out spectral escape.

### 4.2 The $V_6$ Benchmark Construction

Set $V_6 := \{x \in Q_L : |x| \equiv 0 \pmod 6\}$ and sample each $x \in V_6$ independently with probability $p = 6c/L$ to form $B \subseteq V_6$. With high probability as $L \to \infty$:
1. $\mu(B) = \frac{c}{L}(1 + o(1))$;
2. $W = B + D \subseteq \{y \in Q_L : |y| \equiv 1 \text{ or } 5 \pmod 6\}$, so $\mu(W) \le \frac{1}{3} + o(1)$;
3. For **all** $1 \le i < j \le L$, flipping bits $i, j$ preserves $|x| \bmod 6$ with probability $1/2$, so $\rho_B(e_i + e_j) = 3.0 + o(1) \le 3.2$.

**Implication**: In $Q_L$, $\mu(W) > 1/3$ is **false** under $\mu(B) = c/L$ and pointwise $\rho_B(e_i + e_j) \le 3.2$. Hence any proof of $d_{\mathrm{odd}}(W) > 1/3$ for Romanoff sets in $U_L$ cannot rely solely on abstract Cayley-graph density and pointwise 2-point correlation bounds—it must use 2-adic carry arithmetic (which rules out $V_6$-type periodic pullbacks via the singular series $\mathfrak{S}(2^r - 1)$) or higher-order prime structure.

---

## Part V. Exact Jensen Ceiling for Local Odd-Modulus Weighted Cauchy–Schwarz on Romanoff Density

Let $W = \{p + 2^k : p \text{ prime},\ k \ge 1\}$ and $r(m) = \#\{(p, k) : p + 2^k = m,\ 1 \le k \le \lfloor \log_2 N \rfloor\}$. Normalize the prime-pair sieve constant $\lambda$ by
$$
\#\{p \le X : p, p + h \text{ prime}\} \le \lambda\,\mathfrak{S}(h)\frac{X}{(\ln X)^2}(1 + o(1)), \qquad \mathfrak{S}(h) = 2C_2 \prod_{\substack{p > 2 \\ p \mid h}} \frac{p - 1}{p - 2},
$$
where $C_2 = \prod_{p > 2}(1 - (p - 1)^{-2}) \approx 0.6601618$ ($\lambda = 1$: Hardy–Littlewood; $\lambda = 4$: Selberg sieve; $\lambda \approx 3.3996$: Wu 2004 twin-prime bound; $\lambda = 3.2$: Pascadi 2025, `arXiv:2505.00653`, Theorem 1.3 / Corollary 1.4, where exponent of distribution $\theta = 5/8$ gives $\lambda = 2/\theta = 3.2$; $\lambda = 3.3464$: large-shift distribution level $\theta = 153/256$, giving $\lambda = 2/(153/256) = 512/153 \approx 3.3464$).

### 5.1 Local Residue-Class Cauchy–Schwarz Formula

For a squarefree odd modulus $q$ with $t = \operatorname{ord}_q(2)$, partition odd $m \le N$ into $m \equiv r \pmod q$ (Elsholtz–Schlage-Puchta 2018). Let $A_q(r) = \{j \in \{0, \dots, t-1\} : \gcd(r - 2^j, q) = 1\}$, $\alpha_q(r) = |A_q(r)|/t$, and $c_q(r; s) = \frac{1}{t}\#\{j \in A_q(r) : (j + s) \bmod t \in A_q(r)\}$. Define
$$
C_2^{(q)} = C_2 \prod_{p \mid q}\frac{(p - 1)^2}{p(p - 2)}, \qquad \bar{g}_q(s) = \lim_{M \to \infty}\frac{1}{M}\sum_{m=0}^{M-1}\prod_{\substack{p > 2,\, p \nmid q \\ p \mid 2^{mt+s} - 1}} \frac{p - 1}{p - 2}, \qquad B_q(r) = \frac{1}{t}\sum_{s=0}^{t-1} c_q(r; s)\bar{g}_q(s).
$$
Then the conditional first moment is $E_1(r) = \frac{2}{\ln 2}\frac{q}{\varphi(q)}\alpha_q(r)$, and applying Cauchy–Schwarz on each residue class $r \pmod q$ gives the asymptotic lower bound
$$
d_{\mathrm{odd}}(W) \ge D(q; \lambda) := \frac{1}{q}\sum_{\substack{r \pmod q \\ \alpha_q(r) > 0}} \frac{\alpha_q(r)^2}{\frac{\ln 2}{2}\frac{\varphi(q)}{q}\alpha_q(r) + \lambda C_2^{(q)} B_q(r)}.
$$

### 5.2 Exact $q \to \infty$ Jensen Ceiling

**Theorem 5.1 (Exact Jensen Ceiling, unconditional).**
As $q$ ranges over products of all odd primes, $C_2^{(q)} \to 1$, $\bar{g}_q(s) \to 1$, and $B_q(r) \to \alpha_q(r)^2$. Since $f(x) = \frac{x}{\lambda x + 1}$ is strictly concave on $x \ge 0$ and $\mathbb{E}_r[E_1(r)] = \frac{2}{\ln 2}$ is independent of $q$, Jensen's inequality gives
$$
\lim_{q \to \infty} D(q; \lambda) = \mathbb{E}\!\left[\frac{E_1(r)}{\lambda E_1(r) + 1}\right] \le \frac{\mathbb{E}[E_1(r)]}{\lambda\,\mathbb{E}[E_1(r)] + 1} = \frac{1}{\lambda + \frac{\ln 2}{2}},
$$
and even if the diagonal term $E_1(r)$ is omitted, $\lim_{q \to \infty} D_{\mathrm{no\text{-}diag}}(q; \lambda) \le \frac{1}{\lambda}$.

Consequently, **in the limit $q \to \infty$**, crossing $d_{\mathrm{odd}}(W) > 1/3$ via local odd-modulus weighted Cauchy–Schwarz **necessarily requires** $\lambda < 3 - \frac{\ln 2}{2} \approx \mathbf{2.6534}$ (or $\lambda < 3$ even without the diagonal term)—deriving the $\lambda < 2.6534$ threshold referenced in [`docs/research/ROMANOFF_SIEVE_GL2_BARRIERS.md`](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/blob/main/docs/research/ROMANOFF_SIEVE_GL2_BARRIERS.md) (PR #418).

### 5.3 Numerical Verification Table (Python Sieve Verification)

*Status: numerical verification* (primes up to $10^5$, $\Delta$ up to $1.2 \times 10^5$, exact residue-class compression).

| Modulus $q$ | $t = \operatorname{ord}_q(2)$ | $\lambda = 1.0$ (HL) | $\lambda = 3.2$ | $\lambda = 3.3464$ | $\lambda = 4.0$ |
| :--- | ---: | ---: | ---: | ---: | ---: |
| $1$ | $1$ | $0.615364$ | $0.225341$ | $0.216222$ | $0.183134$ |
| $3$ | $2$ | $0.646915$ | $0.241516$ | $0.231856$ | $0.196730$ |
| $3 \cdot 5 = 15$ | $4$ | $0.664152$ | $0.251977$ | $0.242012$ | $0.205704$ |
| $3 \cdot 5 \cdot 7 = 105$ | $12$ | $0.676536$ | $0.258852$ | $0.248674$ | $0.211554$ |
| $3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 31 = 7{,}912{,}905$ | $120$ | $0.688813$ | $0.266701$ | $0.256313$ | $0.218371$ |
| **$q \to \infty$ Jensen ceiling $\frac{1}{\lambda + (\ln 2)/2}$** | $\infty$ | **$0.742626$** | **$0.281962$** | **$0.270784$** | **$0.230066$** |
| **$q \to \infty$ no-diagonal ceiling $\frac{1}{\lambda}$** | $\infty$ | **$1.000000$** | **$0.312500$** | **$0.298829$** | **$0.250000$** |

---

## References

- A. Selberg (1943), *On the normal density of primes in small intervals, and the difference between consecutive primes*, Arch. Math. Naturvid. 47 (6), 87–105.
- J. Wu (2004), *Chen's double sieve, Goldbach's conjecture and the twin prime problem*, Acta Arith. 114, 215–273.
- C. Mauduit & J. Rivat (2010), *Sur un problème de Gelfond: la somme des chiffres des nombres premiers*, Ann. of Math. 171, 1591–1646.
- C. Müllner (2017), *Automatic sequences fulfill the Sarnak conjecture*, Duke Math. J. 166 (17), 3219–3290.
- C. Elsholtz & J.-C. Schlage-Puchta (2018), *On Romanov's constant*, Math. Z. 288 (3), 713–724.
- A. Pascadi (2025), *On the exponents of distribution of primes and smooth numbers*, arXiv:2505.00653.
