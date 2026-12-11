# Variants of the Selberg sieve, and bounded intervals containing many primes (`polymath8b-2014-selberg-sieve-gaps`)

## 1. 元信息与适用定位

- **规范 ID**：`polymath8b-2014-selberg-sieve-gaps`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：D. H. J. Polymath，*Research in the Mathematical Sciences* **1**:12 (2014)（`DOI: 10.1186/s40687-014-0012-7` · `arXiv:1407.4897` · `Zbl 1365.11110`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（多维 Selberg 筛法与有界素数间隙的里程碑同行评审论文；Python 独立构造并核验了直径 `246` 的容许 50 元组、穷举证实 $H(3) = 6$ 及渐近指数 $4 - 24/181 = 700/181$；须严守奇偶性极限 $H_1 \le 6$、二元哥猜 `B03` 非负性失效与非有效起始位置）
- **核心假设**：无条件（`unconditional`，经 Bombieri–Vinogradov 与 Motohashi–Pintz–Zhang 分布定理）、Elliott–Halberstam（`elliott-halberstam`）及广义 Elliott–Halberstam（`generalized-eh`）；起始阈值**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)

## 2. 核心问题与一页导读

继张益唐（2014，$H_1 \le 7\cdot 10^7$）、Polymath8a（$H_1 \le 4680$）与 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)（$H_1 \le 600$，任意 $m \ge 1$ 有 $H_m \ll m^3 e^{4m}$）之后，Polymath8b 对多维 Selberg 筛发起了系统性的理论与数值极限探索。论文通过将筛权光滑函数 $F(t_1, \dots, t_k)$ 的支集从标准单纯形 $\sum t_i \le 1$ 推广至**扩张且非对称的容许区域**（$\varepsilon$-扩张支集与高次多项式变分优化），在仅依赖 Bombieri–Vinogradov 定理（$\theta = 1/2$）下便把无条件素数间隙上界压降至 $H_1 \le 246$（对应最小容许 50 元组直径 $H(50) = 246$），并在广义 Elliott–Halberstam（GEH）下对**任意容许三元组** $(h_1, h_2, h_3)$ 证明存在无穷多 $n$ 使其至少含 2 个素数，从而得到 $H_1 \le H(3) = 6$。更重要的是，论文改造 Selberg 奇偶性论证，严格证明 $H_1 \le 6$（三元组中含 2 素数）是**纯筛法理论所能触及的绝对极限**，为理解哥德巴赫与孪生素数中的奇偶性屏障（[`B04-eh-parity-shrink`](../../route_barriers_2026.json)）提供了最尖锐的参照。

## 3. 可复用定理与引理清单

1. **扩张支集多维 Selberg 筛与无条件 $H_1 \le 246$**：突破标准单纯形 $\Delta_k$ 上 $M_{50} < 4$ 的上界约束，借助扩张支集 $\mathcal{R}_k(\varepsilon)$ 与高维 Krylov/特征值数值优化，在 Bombieri–Vinogradov（$\theta = 1/2$）下对 $k = 50$ 达到超临界筛比，结合容许 50 元组最小直径 $H(50) = 246$ 证得
   $$\liminf_{n \to \infty}(p_{n+1} - p_n) \le 246.$$
2. **GEH 下的容许三元组定理与 $H_1 \le 6$**：在广义 Elliott–Halberstam 猜想下，对任意容许三元组 $(h_1, h_2, h_3)$（如 $(0, 2, 6)$ 或 $(0, 4, 6)$），存在无穷多 $n$ 使得 $\{n+h_1, n+h_2, n+h_3\}$ 中至少有两个素数，从而 $H_1 \le 6$。
3. **修正 Selberg 奇偶性屏障定理（纯筛法绝对极限）**：构造与真实素数具有相同一切等差数列分布（乃至满足 GEH）的假想权函数，严格证明仅凭纯筛法信息无法保证容许二元组（如 $(0, 2)$）同时取素数，也不可能在容许三元组中得到 3 个素数；故 $H_1 \le 6$ 是纯筛法的锋利边界。
4. **多素数间隙渐近改进**：结合 Polymath8a（Motohashi–Pintz–Zhang 型超越 $1/2$ 的光滑模分布）将 Maynard 的 $H_m \ll m^3 e^{4m}$ 推进至无条件
   $$H_m \ll m \exp\!\left(\left(4 - \frac{24}{181}\right)m\right) = m \exp\!\left(\frac{700}{181} m\right),$$
   在 Elliott–Halberstam 下改进至 $H_m \ll m e^{2m}$，并给出 $m = 2, 3, 4, 5$ 的显式数值界。

## 4. 核心证明思路与形式化切入点

1. **二次型对角化与扩张支集**：核心仍基于 Selberg 二次型 $\sum_{d_i \mid n+h_i} \lambda_{d_1,\dots,d_k}$ 经 Möbius 反演对角化后的变分泛函（其有限局部版本对应本仓 [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) 的 `minimum_energy` / `optimal_kernel`）。允许局部坐标轻微越出 $\sum t_i \le 1$ 形成扩张支集，以单坐标截断控制误差，从而把无条件所需维数从 Maynard 的 $k = 105$（直径 600）与标准单纯形极限 $k = 54$（直径 270）压低至 $k = 50$（直径 246）。
2. **归一化约定对照**：须区分两套常见归一化——在 Maynard 标准单纯形 $T = 1$（$\sum t_i \le 1$）口径下，判据为 $\frac{\theta}{2} M_k > m \iff M_k > \frac{2m}{\theta}$（BV $\theta = 1/2, m=1$ 需 $M_k^{\mathrm{enlarged}} > 4$）；若把 $R = x^{\theta/2}$ 对应的因子 $1/2$ 吸收入支集 $\sum t_i \le 1/2$，则同门槛写作 $M_k^{\mathrm{half}} > 2$。形式化搬运变分泛函时须统一 $T$ 刻度。
3. **本仓衔接**：本仓 [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 与 [`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean) 提供了纯 Mathlib 的有限 Selberg 二次型与筛法上界基础。

## 5. 已知勘误、边界局限与排雷警示

- **二元哥德巴赫单点失效壁垒（`B03` / `B04`）**：与 Maynard (2015) 一样，Polymath8b 的正性完全来自滑动窗口 $n \sim x$ 上平方权 $(\sum \lambda_{\mathbf{d}})^2 \ge 0$；对固定目标偶数 $N$ 的二元哥猜，对称截断反射余项 $\sum \rho(n)\rho(N-n)$ 丧失非负性（[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)），且本文自身已严证纯筛法连 $k=2$ 孪生素数都无法跨过（[`B04-eh-parity-shrink`](../../route_barriers_2026.json)）。
- **无条件 $H_1 \le 246$ 的非有效性**：间距常数 `246` 与 `6` 完全显式，但底层 Bombieri–Vinogradov 与 Siegel–Walfisz 导致起始阈值 $N_0$ 严格非有效；且 $k = 50$ 的变分特征值下界依赖论文配套高精度数值矩阵计算。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 纸笔与数值核查（`DOI 10.1186/s40687-014-0012-7` / `arXiv:1407.4897` / `Zbl 1365.11110` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 独立复算）
- **核查范围声明**：本次核查基于 `arXiv:1407.4897` 与 Crossref / zbMATH 权威元数据核对关键定理陈述、归一化缩放关系与奇偶屏障定位，并在 Python 中独立检验容许元组最小直径、构造性 50 元组与精确有理指数算术；**未重跑论文原始大规模高维对称矩阵变分优化程序**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 容许元组定义（对所有素数 $p \le k$ 至少避开一个剩余类）、GEH 与 EH 分布水平量词精确；
  - `log_and_boundary_terms`: `PASS` — $m$-步间隙指数中对数阶项由 $m^3$ 压至 $m$ 清晰一致；
  - `sign_and_parity`: `PASS` — 严格界定纯筛法奇偶屏障以三元组二素数（$H_1 \le 6$）为绝对上限；
  - `effectiveness_clarity`: `CAVEAT` — 间距常数 `246`/`6` 显式，但 BV / MPZ 使出现位置 $N_0$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件（BV / MPZ）、EH、GEH 三层假设边界清晰无循环；
  - `scaling_edge_cases`: `PASS` — $T=1$ 与 $T=1/2$ 单纯形缩放及扩张支集边界处理严密；
  - `citation_and_errata`: `PASS` — `DOI 10.1186/s40687-014-0012-7`、`arXiv:1407.4897`、`Zbl 1365.11110` 三源交叉一致；
  - `empirical_or_formal_check`: `PASS` — Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - 经典最小容许元组：$k=2$ `(0, 2)`（直径 2，`(0, 1)` 模 2 不可容许）、$k=3$ `(0, 2, 6)` 与 `(0, 4, 6)`（穷举证明最小容许三元组直径 $H(3) = 6$，`(0, 2, 4)` 模 3 不可容许）、$k=5$ `(0, 2, 6, 8, 12)`（直径 12）、$k=6$ `(0, 4, 6, 10, 12, 16)`（直径 16）；
    - 构造性显式验证：在 `[0, 246]` 上贪心筛得一个长度 `50`、端点 `(0, 246)`（直径 `246`）的元组，经逐素数核验避开全部素数 $p \le 50$ 的至少一类（从而对所有素数容许）；
    - 无条件渐近指数精确有理算术：$4 - \frac{24}{181} = \frac{700}{181} \approx 3.867403 < 4$（较 Maynard 节省 $\frac{24}{181} \approx 0.132597$，仍大于 EH 指数 `2`）。

## 7. L3 正文与源码获取指引

- arXiv 官方页面与 LaTeX 源码：`https://arxiv.org/abs/1407.4897` · `https://arxiv.org/e-print/1407.4897`
- 期刊开放获取 DOI：`https://doi.org/10.1186/s40687-014-0012-7` · zbMATH：`https://zbmath.org/1365.11110`
- 前置对照条目：[`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)
