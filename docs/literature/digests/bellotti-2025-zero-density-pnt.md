# A new zero-density estimate for $\zeta(s)$ and the error term in the Prime Number Theorem (`bellotti-2025-zero-density-pnt`)

## 1. 元信息与适用定位

- **规范 ID**：`bellotti-2025-zero-density-pnt`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Chiara Bellotti，[`arXiv:2508.02041v1`](https://arxiv.org/abs/2508.02041)（2025-08-04，未同行评审预印本）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（提出紧贴 Korobov–Vinogradov 无零点区边界处的常数型零点密度新界 $N(\sigma, T) \ll e^{55A} = O(1)$，从而首次在无条件素数定理误差项中将 $(1-\varepsilon)$ 推进至最优 $\varepsilon = 0$；纸笔全文 HTML 核查抓出 4 处 v1 文本/符号笔误，且全文为渐近非显式界，尚待同行评审）
- **核心假设**：无条件（`unconditional`）；隐含常数**非显式**（`constants_effective: false`，大 $T$ / 大 $x$ 渐近界）
- **关联本仓模块与文献**：模块 `ZetaZeroDensityKit`、`ZeroFreeLogDerivBoundKit`、`ExplicitChebyshevMertensKit`；直接上游 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)，对比显式版本 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) 与 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md)

## 2. 核心问题与一页导读

经典零点密度估计（Ingham、Huxley、Kadiri–Lumley–Ng 等）通常具有形态 $N(\sigma, T) \ll T^{f(\sigma)} (\log T)^D$，哪怕 $\sigma$ 极其贴近 $1$ 仍保留对数幂 $(\log T)^D$。而在由无零点区 $\sigma \ge 1 - \nu(t)$ 推导素数定理误差项 $\Delta(x) := |\psi(x)-x|/x$ 的经典理论中，Ingham (1932) 给出 $\exp(-\frac{1}{2}(1-\varepsilon)\omega(x))$，Pintz (1980) 翻倍为 $\exp(-(1-\varepsilon)\omega(x))$，其中 $\omega(x) := \min_{t \ge 1}\{\nu(t)\log x + \log t\}$。对于经典无零点区，Johnston (2024) 已证明可取 $\varepsilon = 0$；但对渐近最强的 Korobov–Vinogradov 无零点区 $\nu(t) = A_0 (\log t)^{-2/3} (\log\log t)^{-1/3}$，能否消除 $\varepsilon$ 损失（即达成 $\varepsilon = 0$）一直是公开问题。

Bellotti (2025) 借助 Barban–Vehov 双权重 $(\psi_d, \theta_d)$、Halász–Montgomery 不等式以及自身 2024 年论文（[`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)）的显式指数和界 $D = 132.94357$，证明了令人耳目一新的**近边界零点密度定理**：只要 $1 - \sigma \asymp (\log T)^{-2/3}(\log\log T)^{-1/3}$ 紧邻 KV 无零点区左缘，高至 $T$ 的零点总数竟受**与 $T$ 无关的绝对常数 $O(e^{55 A})$ 控制**！由此顺理成章地消除了全部对数堆积，证得最优 $\varepsilon = 0$ 素数定理误差项 $\Delta(x) \ll \exp(55 A_0)\exp(-\omega(x))$。

## 3. 核心定理、边界与定量结果

- **Theorem 1.1（次对数近 1-线零点密度界）**：对大 $T$ 与 $\sigma \ge 1 - \frac{K(T)}{(\log T)^{2/3}(\log\log T)^{1/3}}$，只要 $K(T) \ll (\log\log T)^\alpha$（$\alpha < 1$），即有有效可算常数 $B > 0$ 使
  $$N(\sigma, T) \ll \exp\!\left(B(\log\log T)^\alpha\right) K(T) = o(\log T).$$
- **Theorems 1.2, 1.3 & Corollary 1.4（KV 边缘处常数型零点密度界）**：设 $S(N, t) \ll N^{1 - 1/(D\lambda^2)}$（$\lambda = \log t/\log N$），对任意固定 $A > A_0$ 及 $\sigma \ge 1 - A(\log T)^{-2/3}(\log\log T)^{-1/3}$，当 $T$ 充分大时
  $$N(\sigma, T) \ll e^{c A} = O(1), \qquad c = 6\left(\frac{8D}{3}\right)^{1/3} + 12.$$
  代入 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md) 的最新值 $A_0 = 1/48.0718$ 与 $D = 132.94357$，得 $c = 54.4649 < 55$，故有 **$N(\sigma, T) \ll e^{55 A}$**。
- **Theorem 1.5 & Corollary 1.6（最优 $\varepsilon = 0$ 素数定理误差项）**：对 $\Delta(x) = |\psi(x)-x|/x$（以及 Corollary 1.6 中的 $|\theta(x)-x|/x$ 与 $|\pi(x)-\operatorname{li}(x)|/(x/\log x)$），
  $$\Delta(x) \ll \exp(55 A_0)\exp(-\omega(x)) \ll \exp(55 A_0)\exp\!\left(-d\,(\log x)^{3/5}(\log\log x)^{-1/5}\right),$$
  其中 $d = \left(\frac{5^6 A_0^3}{2^2 \cdot 3^4}\right)^{1/5} = 0.212579$（当 $A_0 = 1/48.0718$），彻底去掉了 Pintz (1980) 式 (1.5) 中的 $(1-\varepsilon)$ 损失因子。

## 4. 关键方法机制与本仓工具库衔接

1. **三段协同论证**：
   - **极小圆盘零点密度（Lemma 2.4）**：在 $1+it$ 处取半径 $K (\log t)^{-2/3}(\log\log t)^{-1/3}$ 的小圆盘，借 Richert 增长界与 Titchmarsh Lemmas $\alpha, \beta$ 证得圆盘内零点数 $\ll K$（避免传统 $\log t$ 损失）；
   - **Barban–Vehov 卷积零点探测器（§3.1.1）**：构造 $M(s) = \sum_{n \le Y} (\psi * \theta)(n) n^{-s}$，使 $\zeta(s)M(s)$ 截断出 $\sum_{U < n \le XY} \Psi(n)\Theta(n) n^{-\rho_r}$，借 Bellotti (2024) 指数和界 Lemma 2.5 压制长尾，得下界 $\sum_{r=1}^{|J|} |\cdots| = |J|(1-o(1))$；
   - **Halász–Montgomery 对角与非对角分解（§3.1.2）**：应用 Lemma 2.7 将和平方化为 $\sum \Psi^2(n)/n = O(1)$ 与 $\sum_{r,k} \sum \Theta^2(n) n^{1-\rho_r-\overline{\rho_k}}$；对非对角按 $|t| = |\gamma_r - \gamma_k|$ 切分为 $(\delta, U^{1-\varepsilon})$、$(U^{1-\varepsilon}, N/[d,e])$（van der Corput 二阶导数检验 Lemma 2.6）与 $\ge N/[d,e]$（Korobov–Vinogradov 指数和 Lemma 2.5），导出 $|J| \ll \exp(2(c_x+c_y)(1+o(1))(\log\log T)^\alpha)$，取 $\alpha = 0$ 即得 $O(e^{cA})$。
2. **与本仓工具库衔接**：为本仓 `ZetaZeroDensityKit` 与 `ZeroFreeLogDerivBoundKit` 提供了在 $\sigma \to 1^-$ 极限窄带突破「对数幂底板」的新范式；但在具体显式化落地前（本文系渐近理论稿），实际数值计算仍须采用 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) 与 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)。

## 5. 已知勘误、边界局限与排雷警示

1. **【全文 HTML 纸笔抓获 4 处 v1 笔误】**：
   - **Lemma 3.3 证明分母反号**：对 $\sigma < 1$ 积分 $\int_U^{XY} u^{-(2\sigma-1)}\,du$ 时误写成 $\frac{d_1(XY)^{2-2\sigma}}{\log W (2\sigma - 2)}$（由于 $2\sigma - 2 < 0$，分母应为正数 **$2 - 2\sigma$**；紧接下一行自动写回正分母 $(1-\sigma)\log W$，不毁结论但形式化须修正）；
   - **定理编号笔误**：Theorem 1.5 紧接的注释 *"Note that Theorem 1.3 is equivalent to (1.5) with $\varepsilon = 0$. Theorem 1.3 has an immediate corollary"* 两处均将 **Theorem 1.5** 误写成 `Theorem 1.3`；
   - **引言引用 `[Joh24]` 缺负号**：正文写 `with \varepsilon = (\log x)^9 (\log\log x)^{-3}`（随 $x \to \infty$ 发散，显然漏印负号或误写次序）；
   - **式 (1.4) 将渐近关系 $\sim$ 写作等号 `=`**：[`verify_batch_9b.py`](../checks/verify_batch_9b.py) 直接数值极小化 $\omega(x) = \min_{u \ge 2}\{A_0 L u^{-2/3}(\log u)^{-1/3} + u\}$ 显示，即便高达 $\log x = 10^{15}$，$\omega(x) / (d (\log x)^{3/5}(\log\log x)^{-1/5})$ 仍为 `1.03331`（以慢速 $O(\frac{\log\log\log x}{\log\log x})$ 从上方收敛至 $1$）。**所幸偏离方向严格安全**：$\omega(x) > d (\log x)^{3/5}(\log\log x)^{-1/5} \implies \exp(-\omega(x)) < \exp(-d(\log x)^{3/5}(\log\log x)^{-1/5})$，故 Theorem 1.5 推 Corollary 1.6 不等式方向依然完全成立！
2. **未同行评审与非显式边界**：本稿为 2025-08 v1 预印本，作者明确标注虽原则上可完全显式化但本文聚焦理论框架，隐含常数与充分大阈值均未显式计算（`constants_effective: false`），且需持续追踪修订版与期刊发表进展。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`arXiv:2508.02041v1` 全文 HTML §§1–4 逐式审计 + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3C 独立复算）
- **核查范围声明**：本次核查完整审读了 `arXiv:2508.02041v1` HTML 正文 §§1–3 及 §4 起始处（约 48.7 KB，覆盖全部主定理陈述、Lemma 2.1–2.8 与 Theorem 1.1 完整证明），并用 Python 独立验算了 Corollary 1.4 常数 $c$ 与 $\omega(x)$ 的精确数值极小化；**HTML 文本在 §4 起始处截断，未审读 §4 后半段与 §5 Theorem 1.5 完整细节**。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3C）**：
  - Corollary 1.4 常数校验：$c = 6(8\times 132.94357/3)^{1/3} + 12 = 54.46486 < 55$（精确确认 $e^{55 A}$ 为保守上界）；
  - $\omega(x)$ 极小化渐近检验（$A_0 = 1/48.0718$）：在 $\log x \in \{10^6, 10^9, 10^{12}, 10^{15}\}$ 处，$\omega(x) / (d (\log x)^{3/5}(\log\log x)^{-1/5})$ 依次单调递减为 `1.08904, 1.05678, 1.04191, 1.03331`，证实式 (1.4) 系缓慢收敛的渐近式而非恒等式，且始终严格 $> 1$（对上界 $\exp(-\omega(x))$ 处于安全一侧）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\sigma$ 区间、$K(T) \ll (\log\log T)^\alpha$ 及固定 $A > A_0$ 的大 $T$ 量化清晰；
  - `log_and_boundary_terms`: `CAVEAT` — 式 (1.4) 将渐近 $\sim$ 写作 `=`，且引言引用 `[Joh24]` 处 $\varepsilon$ 表达式缺负号；
  - `sign_and_parity`: `CAVEAT` — Lemma 3.3 证明中积分分母误写为 $2\sigma - 2$（实为 $2 - 2\sigma > 0$）；
  - `effectiveness_clarity`: `CAVEAT` — 全文为渐近非显式常数（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `PASS` — 清晰引用 Bellotti (2024) 显式界与 Titchmarsh/Jutila 经典工具，无循环论证；
  - `scaling_edge_cases`: `CAVEAT` — $\omega(x)$ 慢收敛至主项（$\log x = 10^{15}$ 时仍有 $3.3\%$ 差异），虽方向安全但须明示非恒等；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 v1 预印本，Theorem 1.5 后两处误写为 Theorem 1.3；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3C 全部常数与数值极小化断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2508.02041` · `https://arxiv.org/e-print/2508.02041` · `https://arxiv.org/pdf/2508.02041.pdf`
- 上游关联论文：[`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)
- **版权红线说明**：arXiv 开放获取预印本；本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、纸笔排雷与独立验算记录。
