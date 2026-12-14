# An explicit form of Ingham's zero density estimate (`chourasiya-simonic-2025-explicit-ingham`)

## 1. 元信息与适用定位

- **规范 ID**：`chourasiya-simonic-2025-explicit-ingham`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Shashi Chourasiya, Aleksander Simonič，`arXiv:2507.15184v2`（2025-09-30，31 pp.；v1 于 2025-07-21 发布）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次完成 Ingham 1940 零点密度定理与临界线四阶矩含正确渐近主项 $\frac{1}{2\pi^2}T\log^4 T$ 的双项全显式化，并将对数指数一举压低至 $\frac{7-5\sigma}{2-\sigma} \in [2, 3]$；须注意系未评审 v2 预印本、仅限 $\zeta(s)$ 尚未涵盖 $L(s, \chi)$、数值寻优依赖 Mathematica 且 $\sigma > 7/8$ 超大 $T$ 处须切换至 KLN / Bellotti 无对数界）
- **核心假设**：无条件（`unconditional`）+ Platt–Trudgian 有限高度 RH 证书 $H_{\mathrm{RH}} = 3\cdot 10^{12}$（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `ZetaZeroDensityKit`、`ZetaGlobalZerosGrowthKit`、`LargeValuesRankinSieveKit`；直接对照 [`ingham-1940-zero-density`](./ingham-1940-zero-density.md)、[`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md)、[`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md) 与 [`harper-2013-sharp-zeta-moments`](./harper-2013-sharp-zeta-moments.md)

## 2. 核心问题与一页导读

自 [`ingham-1940-zero-density`](./ingham-1940-zero-density.md) 证明 $N(\sigma, T) \ll T^{\frac{3(1-\sigma)}{2-\sigma}}(\log T)^5$ 以来，在中低实部区间 $\sigma \in [\frac{1}{2}, \frac{7}{10}]$ 上（即便在 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 突破之后）Ingham 指数 $\frac{3}{2-\sigma}$ 至今仍是最优基准（并在整个 $[\frac{1}{2}, \frac{7}{8}]$ 上严格优于 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) 所显式化的 Ingham 1937 指数 $\frac{8}{3}$）。然而，85 年来文献中一直缺失 Ingham (1940) 定理的**全显式版本**——核心卡脖子障碍在于，Ingham (1940) 强依赖临界线四阶矩 $\mathcal{M}_2(T) = \int_0^T |\zeta(\frac{1}{2}+it)|^4\,dt$ 的上界，而此前文献甚至从未给出过 $\mathcal{M}_2(T)$ 的显式界！

Chourasiya 与 Simonič (2025, `arXiv:2507.15184v2`) 一举打通两大缺口：一方面基于 Ramachandra (1975) 方法首次证明了**带正确渐近主项 $\frac{1}{2\pi^2} T\log^4(T/2)$ 的全显式四阶矩双边估计（Theorem 2 & Corollary 2）**（并顺带给出显式三阶矩 Corollary 3）；另一方面结合 Gabriel 凸性定理（Theorem 4）与 Littlewood 引理，首次建立了 **Ingham (1940) 零点密度定理的全显式版本（Theorem 1 & Corollary 1）**，更将对数幂次由 Ingham 的 $5$（及 Huxley 1972 的 $\frac{6}{2-\sigma} \in [4,6]$、KLN 的 $5 - 2\sigma \in [3,4]$）一举锐化至 **$\frac{7-5\sigma}{2-\sigma} \in [2, 3]$**，同时彻底消除了 Huxley 界在 $\sigma \to \frac{1}{2}^+$ 处的奇异性 $(\sigma - \frac{1}{2})^{-1/3}$！

## 3. 核心定理、边界与定量结果

以下全部定理与常数均直接核验自 `arXiv:2507.15184v2` HTML 原文 §§1–2.2：

- **Corollary 1 & Table 1（显式 Ingham 零点密度界，覆盖 $T \ge H_{\mathrm{RH}} = 3\cdot 10^{12}$ 全 $[1/2, 1]$ 区间）**：
  将 $[1/2, 1]$ 等分为 16 个宽 $1/32$ 的子区间 $[\sigma_1, \sigma_2] = [n/32, (n+1)/32]$（$n = 16, \dots, 31$），成立
  $$N(\sigma, T) \le \mathfrak{B}_1\, T^{\frac{3(1-\sigma)}{2-\sigma}} (\log T)^{\frac{7-5\sigma}{2-\sigma}} + \mathfrak{B}_2 \log^2 T + \mathfrak{B}_3 \log T,$$
  其中对数指数 $\frac{7-5\sigma}{2-\sigma}$ 在 $[1/2, 1]$ 上严格递减，值域为 $[2, 3]$（$\sigma=\frac{1}{2}\mapsto 3,\ \frac{3}{4}\mapsto\frac{13}{5},\ \frac{7}{8}\mapsto\frac{7}{3},\ 1\mapsto 2$）。两条最实用的合并一致界为：
  - $\sigma \in [0.500, 0.625]$：$N(\sigma, T) \le 8.185\, T^{\frac{3(1-\sigma)}{2-\sigma}}(\log T)^{\frac{7-5\sigma}{2-\sigma}} + 9.461\log^2 T + 167.8\log T$；
  - $\sigma \in [0.625, 0.875]$：$N(\sigma, T) \le 21.77\, T^{\frac{3(1-\sigma)}{2-\sigma}}(\log T)^{\frac{7-5\sigma}{2-\sigma}} + 8.290\log^2 T + 147.0\log T$；
  - Table 1 细分区间首末行：$[0.50000, 0.53125]$ 处 $(\mathfrak{B}_1, \mathfrak{B}_2, \mathfrak{B}_3) = (5.069, 9.461, 167.8)$；$[0.96875, 1.00000]$ 处为 $(46.06, 4.897, 86.84)$。
  - 原文定位对比：全面改进 Chourasiya (2024) 在 $\sigma \in [0.5, 0.667]$ 上的结果，并改进强化版 KLN (Section 6) 在 $\sigma \in [0.625, 0.8575]$（全体 $T \ge 3\cdot 10^{12}$）及 $\sigma \in (0.8575, 0.875]$（$T \ge 10^{61.3}$）上的上界。
- **Corollary 2 & Table 2（首个全显式临界线四阶矩界 $\mathcal{M}_2(T) = \int_0^T |\zeta(\frac{1}{2}+it)|^4\,dt$）**：
  - 全域简洁上界（式 (8)，$T \ge 3\cdot 10^3$）：
    $$\mathcal{M}_2(T) \le \frac{1}{\pi^2} T \log^4\frac{T}{2} + 20.7225\, T \log^{7/2}\frac{T}{2} + 1.9532 \cdot 10^6$$
    （其中 $1.9532\cdot 10^6 = 7.032\cdot 10^5 + 1.25\cdot 10^6$ 来自数值积分 $\mathcal{M}_2(3000)$ 与 $\mathcal{M}_2(3000, 6000)$）；
  - 渐近精确主项双边界（式 (9)，$T \ge T_0$，Table 2 覆盖 $T_0 \in \{10^4, 10^5, \dots, 10^{10}, 10^{15}, 10^{20}\}$）：
    $$-\!\left(\mathfrak{M}_1(T_0) + \frac{2\log 2}{\pi^2} + \frac{T_0\log(T/2)}{\pi^2 T}\right) T\log^3\frac{T}{2} \le \mathcal{M}_2(T) - \frac{1}{2\pi^2} T\log^4\frac{T}{2} \le \mathfrak{M}_1(T_0)\, T\log^3\frac{T}{2} + \mathfrak{M}_2(T_0),$$
    典型行：$T_0 = 10^4 \Rightarrow (\mathfrak{M}_1, \mathfrak{M}_2) = (59.300, 1.3796\cdot 10^9)$；$T_0 = 10^{10} \Rightarrow (34.842, 1.3897\cdot 10^{16})$；$T_0 = 10^{20} \Rightarrow (29.364, 9.6675\cdot 10^{26})$。
- **Corollary 3（显式无条件三阶矩 $\mathcal{M}_{3/2}(T)$）**：结合 Dona–Zuniga-Alterman (2022) 显式二阶矩与 Cauchy–Schwarz，对 $T \ge T_0 \ge 10^6$：
  $$\mathcal{M}_{3/2}(T) \le \left(\frac{1}{2\pi^2} + \frac{\mathfrak{M}_1(T_0)}{\log T} + \frac{\mathfrak{M}_2(T_0)}{T\log^4 T}\right)^{1/2} T \log^{5/2} T$$
  （对数指数 $5/2$ 仅比 [`harper-2013-sharp-zeta-moments`](./harper-2013-sharp-zeta-moments.md) RH 尖锐值 $k^2 = 9/4$ 高 $1/4$，系当前最佳无条件显式结果）。

## 4. 关键方法机制与本仓工具库衔接

1. **三支柱显式架构**：
   - **四阶矩引擎（Theorem 2 / §5）**：沿用 Ramachandra (1975) 对 $\zeta(s)^2$ 的二进分块积分法（避免 Heath-Brown 1979 移位除数卷积或 Motohashi 谱理论的巨额显式常数），经二进求和（Corollary 4）直接得到带精确主项 $\frac{1}{2\pi^2}$ 的显式上/下界；
   - **Gabriel 凸性定理（Theorem 4 / §3）**：在临界线 $\operatorname{Re}(s)=1/2$（四阶矩）与右侧竖线 $\operatorname{Re}(s)=1+\delta$（二阶矩）之间插值得到任意 $\sigma$ 处 $\zeta M_X$ 的显式 $L^p$ 凸性均值界，比传统 Hölder 分拆显著压低了对数幂次；
   - **Littlewood 引理 + 参数优化（Theorem 1 / §4）**：对每个 $1/32$ 宽子区间独立寻优 $(d, \kappa, \delta, A_0)$，并在极近临界线带 $[1/2, 1/2 + 0.28/\log T]$ 用最新显式全局零点计数 $N(T)$（式 (11)）无缝封口，彻底避免 $(\sigma - 1/2)^{-1/3}$ 发散。
2. **与本仓工具库衔接**：
   - 本仓 `ZetaZeroDensityKit` 与 `ZetaGlobalZerosGrowthKit` 由此获得中低实部 $\sigma \in [0.5, 0.875]$ 全域最强显式无条件零点密度公式，与高位 $\sigma > 0.875$ 的 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) 及 $\sigma \ge 0.985$ 的 [`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md) 完美拼接；
   - `LargeValuesRankinSieveKit` 所需的临界线四阶矩输入首次具备了纯显式双边常数支持。

## 5. 已知勘误、边界局限与排雷警示

1. **与 KLN $8/3$ 及 Bellotti 无对数界的精确分工（实测反直觉发现！）**：
   - 在 $\sigma \in [0.5, 0.875)$ 上，本文的 $T$ 幂次 $\frac{3(1-\sigma)}{2-\sigma}$ 与对数幂次 $\frac{7-5\sigma}{2-\sigma}$ **双双严格优于** KLN，全面胜出；
   - 有趣的是，即使在 $\sigma = 0.95 > 7/8$（渐近上 KLN 占优），如 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5 实证，由于本文对数指数仅为 `2.143`（较 KLN 的 `3.10` 低近整整一阶 $\log T$），在 $T = 10^{50}$ 处本文竟然仍优于 KLN（$C_1=10$），直到 $\log T^* \approx 489.9$（约 $T \approx 10^{213}$）KLN 才反超！但在贴近 $1$ 的极大高度（如 $\sigma = 0.993,\ \log T > 535.7$）应切换至 [`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md)。
2. **Mathematica 数值寻优与初段数值积分**：正文注脚 8 与 §2.2 说明全部参数优化（含 11 维随机化搜索 Table 3）和低高度积分 $7.031\cdot 10^5 < \mathcal{M}_2(3000) < 7.032\cdot 10^5$、$1.249\cdot 10^6 < \mathcal{M}_2(3000, 6000) < 1.25\cdot 10^6$ 均在 Mathematica 中完成；注意任何可行参数组均给出严格上界，但若将 Corollary 2 形式化入 Lean 4，仍须对 $T \le 6000$ 的初始积分做严格区间算术认证。
3. **四阶矩下界的非平凡起步高度**：在式 (9) 中即便取 $T_0 = 10^{20}$（$\mathfrak{M}_1 = 29.364$），因主项系数仅 $\frac{1}{2\pi^2} \approx 0.05066$，显式下界要到 $\log(T/2) > 582.4$（即 $T \gtrsim 10^{253}$）后才变为严格正值；中等高度只能使用其显式上界。
4. **仅限 $\zeta(s)$ 与未评审状态**：本文为 `arXiv:2507.15184v2` 预印本，Dirichlet $L$-函数推广尚在后续研究中。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 前沿核查（`arXiv:2507.15184v2` 全文 HTML §§1–2.2 逐式审计 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5 独立复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2507.15184v2` HTML 原文 §§1–2.2（约 48.0 KB，含 Corollaries 1–5、Theorems 1–2 以及完整的 Table 1、Table 2 与 Table 3），并用纯标准库 Python 验证了全部 16 行 Table 1 单调性、有理对数指数严格优势、跨模型穿越点与四阶矩常数拼接；**未读取截断后的 §§3–6（含 Gabriel 凸性定理详细证明、§5 四阶矩六段拆解与 §6 强化版 KLN 附表）**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5B–§5D）**：
  - 精确 `Fraction` 核验 $\frac{7-5\sigma}{2-\sigma}$ 在全部节点 $n/32$（$16 \le n \le 32$）严格递减于 $[2, 3]$，且处处严格小于 KLN 的 $5 - 2\sigma$、Huxley 的 $\frac{6}{2-\sigma}$ 与 Ingham 的 $5$；
  - 验证 Table 1 全部 16 行区间无缝拼接、$\mathfrak{B}_1$ 严格递增（$5.069 \to 46.06$）、$\mathfrak{B}_2, \mathfrak{B}_3$ 严格递减，且两条合并一致界 $(8.185, 9.461, 167.8)$ 与 $(21.77, 8.290, 147.0)$ 精确等于对应子表的逐列最大值；
  - 跨模型实测：$T = 10^{10} < 3\cdot 10^{12}$ 由 Platt–Trudgian 给出 $N(\sigma, T)=0$；$T \in \{10^{20}, 10^{50}\}$ 时在 $\sigma \in \{0.75, 0.80, 0.85\}$ 本文严格胜过 KLN；在 $\sigma = 0.95$ 处 KLN 直到 $\log T^* = 489.9$ 才反超本文；
  - 四阶矩核验：精确验证式 (8) 常数项 $7.032\cdot 10^5 + 1.25\cdot 10^6 = 1.9532\cdot 10^6$ 及式 (9) 下界在 $T_0 = 10^{20}$ 处的正值门槛 $\log(T/2) \approx 582.4$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确限定 $T \ge 3\cdot 10^{12}$、16 段 $[\sigma_1, \sigma_2]$ 及 $T \ge T_0$ 范围；
  - `log_and_boundary_terms`: `PASS` — $\frac{7-5\sigma}{2-\sigma}$ 锐化及 $\sigma = 1/2$ 处 $N(T)$ 封口严谨无奇点；
  - `sign_and_parity`: `N/A` — 零点密度与临界线解析矩问题；
  - `effectiveness_clarity`: `PASS` — 全常数显式可算（含 Table 1–3 参数完整公开）；
  - `circularity_hidden_assumptions`: `PASS` — 清晰承接 Platt–Trudgian (2021)、Dona–Zuniga-Alterman (2022) 与 Ramachandra (1975)；
  - `scaling_edge_cases`: `PASS` — $\sigma = 1/2$ 端点、$\sigma = 7/8$ 交叉点与四阶矩下界起步高度均核验一致；
  - `citation_and_errata`: `CAVEAT` — 未评审 v2 预印本，初段积分依赖 Mathematica 数值积分（无已知数学错误，且注脚与表格高度自洽）；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2507.15184` · `https://arxiv.org/e-print/2507.15184` · `https://arxiv.org/pdf/2507.15184.pdf`
- 上下游关联文献：[`ingham-1940-zero-density`](./ingham-1940-zero-density.md) · [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) · [`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md) · [`harper-2013-sharp-zeta-moments`](./harper-2013-sharp-zeta-moments.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算脚本。
