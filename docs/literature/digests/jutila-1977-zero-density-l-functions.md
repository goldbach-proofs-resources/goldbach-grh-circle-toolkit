# Zero-density estimates for $L$-functions (`jutila-1977-zero-density-l-functions`)

## 1. 元信息与适用定位

- **规范 ID**：`jutila-1977-zero-density-l-functions`（L1 索引：[`jutila-1977-zero-density-l-functions.json`](../index.d/jutila-1977-zero-density-l-functions.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（8 页精悍零点密度经典）
- **作者与出处**：Matti Jutila，*Acta Arithmetica* 32 (1977), no. 1, 55–62（`DOI: 10.4064/aa-32-1-55-62` · `OpenAlex: W343820166`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（将黎曼 $\zeta$ 函数密度猜想 $N(\sigma, T) \ll T^{(2+\varepsilon)(1-\sigma)}$ 的无条件成立区间从 Huxley 的 $5/6$ 与 $4/5$ 推进至 $\sigma \ge 11/14$，并给出 Dirichlet $L$-函数对应密度界；须明确区分其主攻的近 $\sigma=1$ 区间与 Guth–Maynard 2024 主攻的 $\sigma \approx 3/4$ 全局峰值区间，且常数非显式）
- **核心假设**：无条件（`unconditional`）；含 $T^\varepsilon$ 损失与非显式隐含常数（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `ZetaZeroDensityKit`、`LargeValuesRankinSieveKit`、`ZetaHadamardClosureKit`

## 2. 核心问题与一页导读

零点密度猜想（Density Hypothesis, DH）断言对一切 $1/2 \le \sigma \le 1$ 成立 $N(\sigma, T) \ll T^{(2+\varepsilon)(1-\sigma)}$（即密度指数函数 $A(\sigma) \le 2$），它在诸多素数分布与短区间问题中几乎可替代黎曼猜想。在 [`ingham-1940-zero-density`](./ingham-1940-zero-density.md) 给出 $A_{\mathrm{Ingham}}(\sigma) = \frac{3}{2-\sigma}$（仅在 $\sigma = 1/2$ 处取到 $2$，靠近 $1$ 时攀升至 $3$）以及 [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) 在 $\sigma > 3/4$ 给出 $A_{\mathrm{Huxley}}(\sigma) = \frac{3}{3\sigma-1}$ 之后，Huxley 曲线直到
$$\frac{3}{3\sigma - 1} = 2 \iff \sigma = \frac{5}{6} \approx 0.8333$$
才落回密度猜想线 $A(\sigma) = 2$。

Matti Jutila 在 1977 年的这篇 8 页经典中，通过对零点检测 Dirichlet 多项式取高次幂（$k$ 次幂提升，典型 $k = 2, 3$）并结合 Halász–Montgomery 大值不等式与 Huxley 反射细分法，成功把无条件密度猜想 $N(\sigma, T) \ll T^{(2+\varepsilon)(1-\sigma)}$ 的左端点向左大幅推至 $\sigma \ge \frac{11}{14} \approx 0.7857$，并同步建立了 Dirichlet $L$-函数在特征平均 / $q$-方面的对应零点密度定理。此后二十余年间 $\frac{11}{14}$ 一直稳坐密度猜想边界纪录，直到 Bourgain (2000) 才以 $1/224$ 的微小余量推进至 $25/32 = 0.78125$。

## 3. 核心定理、边界与定量结果

- **黎曼 $\zeta$ 函数密度猜想突破（$\sigma \ge 11/14$）**：对任意 $\varepsilon > 0$ 及 $\sigma \ge \frac{11}{14}$，无条件成立
  $$N(\sigma, T) \ll_\varepsilon T^{(2 + \varepsilon)(1 - \sigma)}.$$
  在区间 $\bigl[\frac{11}{14}, \frac{5}{6}\bigr)$（精确宽度 $\frac{5}{6} - \frac{11}{14} = \frac{1}{21}$）上，Jutila 严格击败 Huxley 的 $\frac{3}{3\sigma-1}$；尤其在左端点 $\sigma = \frac{11}{14}$ 处，Huxley 仅给出 $\frac{42}{19} \approx 2.2105$，本文净节省高达 $\frac{4}{19} \approx 0.2105$。
- **Dirichlet $L$-函数 $q$-方面与混合零点密度界**：借助同一套高次幂 Halász–Montgomery 大值框架，给出单个模 $q$ 全部特征和及 $q \le Q$ 本原特征和的零点密度改进（在近 $\sigma = 1$ 区间如 $\sigma \ge 4/5$ 达成密度猜想形态 $(qT)^{(2+\varepsilon)(1-\sigma)}$ / $(Q^2 T)^{(2+\varepsilon)(1-\sigma)}$）。
- **临界带 $[1/2, 1)$ 四段最优零点密度拼图（与当代 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 精准互补）**：
  1. $\sigma \in \bigl[\frac{1}{2}, \frac{7}{10}\bigr]$：Ingham $\frac{3}{2-\sigma} \le \frac{30}{13}$；
  2. $\sigma \in \bigl(\frac{7}{10}, \frac{23}{30}\bigr)$：Guth–Maynard (2024) $\frac{30}{13} \approx 2.3077$（削平 Ingham–Huxley 在 $\sigma = 3/4$ 处的 $12/5 = 2.4$ 峰值）；
  3. $\sigma \in \bigl[\frac{23}{30}, \frac{11}{14}\bigr)$：Huxley $\frac{3}{3\sigma-1} \le \frac{30}{13}$（及 Ivić/Jutila 中间曲线）；
  4. $\sigma \in \bigl[\frac{11}{14}, 1\bigr)$：**Jutila (1977)** 达成精确密度猜想 $A(\sigma) = 2$（Bourgain 2000 略微左移 $1/224$ 至 $25/32$）。

## 4. 关键方法机制与本仓工具库衔接

1. **高次幂 Dirichlet 多项式 + Halász–Montgomery 对偶**：
   - 将零点检测多项式 $M(s) = \sum_{N < n \le 2N} a_n n^{-s}$ 升至整数 $k$ 次幂 $M(s)^k$（长度 $N^k$），使其长度恰好落入大筛法 / 四阶矩 / Huxley 反射最敏锐的匹配区间；
   - 利用 Halász–Montgomery 不等式把 $\sum_{r \le R} |M(s_r)^k|$ 的大值计数 $R$ 归约到 $\zeta(\frac{1}{2} + i(t_r - t_{r'}))$ 的均值或高阶矩，对 $k = 2, 3$ 权衡 $N$ 的二进区间后直接压出 $\sigma \ge 11/14$ 的 $A(\sigma) = 2$ 界；
   - 同法对特征平均 $\sum_{\chi}$ 替换以乘法大筛法（[`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md)），得到 $L$-函数版本。
2. **与本仓工具库的衔接**：
   - `ZetaZeroDensityKit` 与 `LargeValuesRankinSieveKit` 承接临界带分段零点密度包络与大值离散化工具；
   - `ZetaHadamardClosureKit` 提供零点局部重数与计数基础。

## 5. 已知勘误、边界局限与排雷警示

- **不能直接改善全局最坏密度指数 $A_{\max}$**：短区间素数定理（$\theta = 1 - 1/A_{\max}$）由临界带上的最大密度指数 $\sup_{\sigma} A(\sigma)$ 决定，瓶颈在 $\sigma = 3/4$（不在 $[11/14, 1)$）；因此 Jutila (1977) 虽然在 $\sigma \ge 11/14$ 彻底证出密度猜想，但并未改变 Huxley 的 $12/5$ 全局最坏界（直到 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 在 $(7/10, 23/30)$ 降至 $30/13$）。
- **后续边界微调**：Bourgain (2000) 将 $\zeta(s)$ 密度猜想边界由 $11/14$ 推进至 $25/32$（净推进 $1/224 \approx 0.00446$）；在极接近 $\sigma = 1$ 处（如短区间 PNT 误差指数），Vinogradov–Korobov 型零点密度（见 [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md)）渐近更强。
- **非显式常数与 $\varepsilon$ 损失**：本文采用非有效渐近记号 $T^{(2+\varepsilon)(1-\sigma)}$（`constants_effective: false`），有限高度显式计算请使用 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) 或 [`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.4064/aa-32-1-55-62` · `OpenAlex: W343820166` + 与 [`ingham-1940-zero-density`](./ingham-1940-zero-density.md)、[`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) 及 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 交叉核对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §3 精确有理数断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W343820166`，被引 76 次）、与 Ivić *The Riemann Zeta-Function* Ch. 11 及本库已有零点密度条目（Ingham / Huxley / Guth–Maynard）的交叉校对，以及纯标准库 Python 对全部临界带分段密度曲线与精确有理交点的符号复算；未对 1977 年原刊 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 3]`）**：
  - **精确交点断言**：验证 `A_Ingham(3/4) == A_Huxley(3/4) == 12/5`、`A_Ingham(7/10) == 30/13`、`A_Huxley(23/30) == 30/13` 以及 Huxley 触达密度猜想的精确交点 `A_Huxley(5/6) == 2`；
  - **严格阈值全序断言**：精确验证 `1/2 < 7/10 < 3/4 < 23/30 < 25/32 < 11/14 < 4/5 < 5/6 < 9/10 < 1`；
  - **Jutila 严格胜出区间与净节省**：在 $[11/14, 5/6)$（精确宽度 `Fraction(1, 21)`）的全部有理采样点上验证 `2 < A_Huxley(sigma) < 30/13 < 12/5`，左端点 $\sigma = 11/14$ 处精确净节省 `42/19 - 2 = 4/19 = 0.2105`，并核对 Bourgain (2000) 后续推进量 `11/14 - 25/32 = 1/224`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 临界带分段区间与 $\sigma \ge 11/14$ 条件清晰无误；
  - `log_and_boundary_terms`: `PASS` — $T^{(2+\varepsilon)(1-\sigma)}$ 边界与 $5/6$ 交点精确核验；
  - `sign_and_parity`: `PASS` — 零点计数与正指数单调性无符号问题；
  - `effectiveness_clarity`: `CAVEAT` — 含非显式 $T^\varepsilon$ 常数，不可直接代入有限区间显式界；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件 Halász–Montgomery 大值法，无循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 仅覆盖近 1 区间 $\sigma \ge 11/14$，不覆盖决定 $A_{\max}$ 的 $\sigma \approx 3/4$ 核心峰值带；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确核验无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 3]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（IMPAN *Acta Arithmetica*）：`https://doi.org/10.4064/aa-32-1-55-62`
- OpenAlex 书目记录：`https://openalex.org/W343820166`
- 关联零点密度谱系：[`ingham-1940-zero-density`](./ingham-1940-zero-density.md) · [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) · [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) · [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) · [`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md)
- 版权提示：1977 年 *Acta Arithmetica* 版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
