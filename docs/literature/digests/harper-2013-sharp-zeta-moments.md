# Sharp conditional bounds for moments of the Riemann zeta function (`harper-2013-sharp-zeta-moments`)

## 1. 元信息与适用定位

- **规范 ID**：`harper-2013-sharp-zeta-moments`
- **轨道 / 类型**：`classic` / `preprint`（虽从未正式刊载于期刊，却是解析数论公认的里程碑经典文献）
- **作者与出处**：Adam J. Harper，`arXiv:1305.4618v1`（2013-05-20，20 pp.）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（在 RH 下彻底去除 Soundararajan 2009 的 $+\varepsilon$ 损失，建立全部 $k \ge 0$ 尖锐矩上界 $\ll_k T(\log T)^{k^2}$；须注意为未正式刊载预印本、强依赖 RH 且隐含常数与起始高度门槛极高且非有效）
- **核心假设**：黎曼猜想（`rh`）；常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B11-beyond-grh-zero-conjectures`、`B12-green-tao-and-moments` · `ZetaGlobalZerosGrowthKit`、`LargeValuesRankinSieveKit`、`GRH_EXPLICIT_BOUNDS`；关联文献 [`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md)、[`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md)

## 2. 核心问题与一页导读

临界线高阶矩 $\mathcal{M}_k(T) := \int_0^T |\zeta(\frac{1}{2}+it)|^{2k}\,dt$ 是解析数论的核心对象之一：经典无条件渐近公式仅知 $k=1$（Hardy–Littlewood 1918 / Ingham 1926，$\sim T\log T$）与 $k=2$（Ingham 1926，$\sim \frac{1}{2\pi^2}T\log^4 T$），随机矩阵理论（Keating–Snaith）预言对一切实数 $k \ge 0$ 有 $\mathcal{M}_k(T) \asymp_k T(\log T)^{k^2}$。2009 年 Soundararajan 在 RH 下用单个 Dirichlet 多项式控制 $\log|\zeta(\frac{1}{2}+it)|$ 并经大值频率估计证得几乎尖锐的上界 $\ll_{k,\varepsilon} T(\log T)^{k^2+\varepsilon}$，但距离消除 $+\varepsilon$ 仍差临门一脚。

Adam J. Harper (2013) 在这篇仅 20 页的传奇预印本中完成了这一关键跨越：他不再只用一个截断 Dirichlet 多项式并经大值分布中转，而是**将 $\log|\zeta(\frac{1}{2}+it)|$ 切分为许多按超指数尺度增长的素数区间 Dirichlet 多项式之和，直接分析它们的联合矩分布**，从而在 RH 下对任意固定 $k \ge 0$ 证明了完全尖锐的阶上界 $\int_T^{2T} |\zeta(\frac{1}{2}+it)|^{2k}\,dt \ll_k T(\log T)^{k^2}$。这一「迭代频率切分 + 直接截断矩」范式（Soundararajan–Harper 方法）已成为现代 $L$-函数矩与随机乘性函数理论的基石工具。

## 3. 核心定理、边界与定量结果

- **主定理（Harper 2013，RH 下尖锐矩上界）**：假设黎曼猜想（RH）成立。对任意固定实数 $k \ge 0$ 及所有充分大的 $T$，
  $$\int_T^{2T} \left|\zeta\!\left(\tfrac{1}{2} + it\right)\right|^{2k} dt \ll_k T\,(\log T)^{k^2}.$$
  结合 Radziwiłł–Soundararajan (2013)（$k \ge 1$）与 Heath-Brown (1981)（$0 < k < 1$，RH 下）的匹配下界，该估计在增长阶上完全尖锐（仅差依赖于 $k$ 的隐含首项常数）。
- **关键特殊阶数对照**：
  - $k = 1 \implies k^2 = 1$（追平 Hardy–Littlewood / Ingham 二阶矩阶数）；
  - $k = 3/2 \implies k^2 = 9/4 = 2.25$（对比无条件最佳三阶矩上界 $\log^{5/2} T$ 如 [`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) Corollary 3，省下精确指数 $1/4$）；
  - $k = 2 \implies k^2 = 4$（追平 Ingham 四阶矩阶数）；
  - $k = 3, 4 \implies k^2 = 9, 16$（无条件上界至今仍完全开放）。
- **相对 Soundararajan (2009) 的定量提升**：Soundararajan 界比 Harper 界多出因子 $(\log T)^\varepsilon$（当 $T \to \infty$ 时发散至 $+\infty$，如在 $\log T = 10^6,\ \varepsilon = 0.1$ 处即多出 $10^{0.6} \approx 3.98$ 倍），而 Harper 将额外损失压缩至纯常数 $O_k(1)$。

## 4. 关键方法机制与本仓工具库衔接

1. **多尺度迭代频率切分（Iterative Frequency Splitting）**：
   - 依据 RH 下 Soundararajan 的基本不等式，$\log|\zeta(\frac{1}{2}+it)| \le \operatorname{Re}\sum_{p \le x}\frac{1}{p^{1/2+1/\log x+it}}\frac{\log(x/p)}{\log x} + \frac{\log T}{\log x} + O(1)$，若仅取单个截断长度 $x = T^{\beta}$ 并在大值集合上做切分，误差项 $\frac{\log T}{\log x} = \beta^{-1}$ 与截断多项式的短尾无法同时消除 $(\log T)^\varepsilon$；
   - Harper 构造超指数增长的指数网格 $0 = \beta_0 < \beta_1 < \cdots < \beta_{\mathcal{J}}$（典型模型如 $\beta_j = \frac{20^{j-1}}{(\log\log T)^2}$ 直至 $\beta_{\mathcal{J}} \asymp \frac{1}{100k}$），使相邻素数区间 $I_j = (T^{\beta_{j-1}}, T^{\beta_j}]$ 的 Mertens 方差 $\sum_{p \in I_j} \frac{1}{p} \approx \log(\beta_j/\beta_{j-1}) = \log 20 = O(1)$ 与 $T$ 无关，且总切分层数仅 $\mathcal{J} = O(\log\log\log T)$；
   - 将 $[T, 2T]$ 按首个越界层级 $j$ 划分为好/坏子集：在好集上用截断 Taylor 级数直接展开 $\exp(2k \sum_{l \le j} G_l(t))$ 并借不同素数区间高阶矩近似独立性（正交性）精确收回 $\prod_l \exp(k^2 \sum_{p \in I_l} p^{-1}) \asymp (\log T)^{k^2}$；在坏集上利用后续短区间的超指数尾部概率抵消 $\beta_j^{-1}$ 惩罚。
2. **与本仓工具库衔接**：
   - `ZetaGlobalZerosGrowthKit` 与 `GRH_EXPLICIT_BOUNDS` 构成本仓临界线与零点全局控制基础；
   - 本文与 `LargeValuesRankinSieveKit` 共享「用长/短 Dirichlet 多项式大值与正交高阶矩交互平衡」的核心思想，并在 `B11-beyond-grh-zero-conjectures` / `B12-green-tao-and-moments` 语境下标明了 RH 下临界线矩上界的精确天花板。

## 5. 已知勘误、边界局限与排雷警示

1. **未正式刊载于期刊的特殊状态**：尽管 `arXiv:1305.4618v1` 自 2013 年发布以来未正式提交期刊出版（`unrefereed: true`），但该证明结构简洁严密，已被后续十余年大量顶级期刊论文（包括 [`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) 引述的 `[Har13]` 以及各类 $L$-函数族推广）反复验证并视为标准定理。
2. **极高的渐近起始阈值与非有效常数**：为了使首层切分满足 $\beta_1 = \frac{1}{(\log\log T)^2} < \beta_{\mathcal{J}} \sim \frac{1}{100k}$，即使在简化模型下也要求 $\log\log T > \sqrt{100k}$（$k=3$ 时需 $\log\log T > 17.32$，即 $T > \exp(e^{17.3})$！）。因此本文的隐含常数 $\ll_k$ 仅具渐近理论意义，**绝不可当作中等高度 $T$ 的显式数值界使用**；显式二/三/四阶矩请改用 [`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md)。
3. **仅得阶上界，未得精确首项常数**：本文给出 $\ll_k T(\log T)^{k^2}$，无法确定 Keating–Snaith 随机矩阵理论预测的精确首项系数 $g_k a_k / \Gamma(k^2+1)$，且对 $k > 2$ 严格依赖 RH（不可误作无条件定理引用）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 审计（`arXiv:1305.4618v1` 元数据与摘要核验 + `arXiv:2507.15184v2` 跨文献引述核对 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §2 独立复算）
- **核查范围声明**：本次核查基于实时校验的 `arXiv:1305.4618v1` 摘要/元数据、[`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) 原文 §1 对 `[Har13]` 的交叉引述，以及 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §2 对 $k^2$ 指数链、迭代频率切分网格方差叠缩与高精度 `Decimal` 比值的独立复算；**未下载并逐引理审读 20 页 PDF 中的全部局部矩组合细节**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §2）**：
  - 精确有理指数核验：$k \in \{1, 3/2, 2, 3, 4\} \implies k^2 \in \{1, 9/4, 4, 9, 16\}$，确认三阶矩无条件最佳指数 $5/2$ 与 RH 尖锐指数 $9/4$ 之差精确为 $1/4$；
  - 迭代网格 $\beta_j = 20^{j-1}/(\log\log T)^2$（$\beta_{\mathcal{J}} \le 1/(100k),\ k=3$）：验证每步对数比恒为 $\log 20$（Mertens 方差有界）、总方差精确叠缩，且在 $\log\log T \in \{20, 200, 2000\}$ 时层数仅缓慢增长为 $\mathcal{J} = [1, 2, 4]$（同时印证 $\log\log T = 10$ 时 $\beta_1 > \beta_{\mathrm{cap}}$ 尚无法启动切分）；
  - 50 位十进制精度 `Decimal` 验证 Soundararajan 与 Harper 因子之比严格等于 $(\log T)^\varepsilon$ 并随 $T$ 严格发散（$\log T = 10^6,\ \varepsilon = 0.1$ 时 $> 3.98$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确限定固定 $k \ge 0$ 与充分大 $T$；
  - `log_and_boundary_terms`: `PASS` — $(\log T)^{k^2}$ 与随机矩阵理论及下界阶数完全匹配；
  - `sign_and_parity`: `N/A` — 临界线解析矩积分估计，不涉及筛法奇偶性；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数 $\ll_k$ 与起始高度门槛极大且非有效；
  - `circularity_hidden_assumptions`: `PASS` — RH 依赖声明清晰无循环；
  - `scaling_edge_cases`: `CAVEAT` — 迭代切分需要极大 $\log\log T$ 阈值方能展开多层结构，已在 §5 提示；
  - `citation_and_errata`: `CAVEAT` — 未正式刊载于期刊的经典 arXiv 预印本（`unrefereed: true`）；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §2 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/1305.4618` · `https://arxiv.org/e-print/1305.4618` · `https://arxiv.org/pdf/1305.4618.pdf`
- 显式无条件矩对照：[`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) · [`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算记录。
