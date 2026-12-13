# Dense clusters of primes in subsets (`maynard-2016-dense-clusters-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`maynard-2016-dense-clusters-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：James Maynard，*Compositio Mathematica* **152** (2016), no. 7, 1517–1554（`DOI: 10.1112/s0010437x16007296` · `arXiv:1405.2593v2` · `OpenAlex: W1554274636`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（将 Maynard 2015 多维 Selberg 筛系统推广至算术级数良分布素数子集并建立参数一致性，直接驱动大素数间隙与稠密素数簇应用；与姊妹篇同受 `B03` 平方非负性壁垒制约且隐含常数非有效）
- **核心假设**：无条件（`unconditional`，依赖对应素数子集的 Bombieri–Vinogradov 型等差分布水平 $\theta > 0$）；常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B03-gpy-symmetric-truncation` · `SelbergSieveKit`、`PARITY_BARRIERS_AND_2026_ROUTES`；直连姊妹篇 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 与下游突破 [`fgkmt-2018-long-gaps-primes`](./fgkmt-2018-long-gaps-primes.md)

## 2. 核心问题与一页导读

在 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 以多维 Selberg 筛一举突破 GPY 一维天花板 $M_k \le 4$ 并证得固定维度有界素数间隙后，自然而深刻的问题随之浮现：第一，这一筛法能否**保持关于元组维度 $k$、尺度 $x$ 与子集密度的一致性**（使 $k$ 可随 $x$ 增长从而得到增长的稠密素数簇）？第二，它能否从全体素数推广至**任意在算术级数中「良分布（well-distributed）」的素数子集 $\mathcal{P}$**（例如 Chebotarev 素数、特定同余类素数或筛除特定集合后的正密度素数子集）？

Maynard (2016) 在这篇 38 页长文中给出了完整而极具威力的肯定回答。他建立了公理化的良分布素数子集框架与一致多维 Selberg 筛权重估计，不仅将 $m$ 个素数落入有界簇的门槛统一刻画为 $k \gg \exp(cm)$，而且立刻收获了一批此前遥不可及的推论：例如存在无穷多个长度仅 $(\log x)^\varepsilon$ 的短区间包含 $\gg_\varepsilon \log\log x$ 个素数，以及连续同余素数串的正确量级下界；更重要的是，这套子集一致筛框架正是 Maynard (2016 *Annals*) 与 [`fgkmt-2018-long-gaps-primes`](./fgkmt-2018-long-gaps-primes.md) 破解 Erdős 大素数间隙悬赏问题的关键算术引擎。

## 3. 核心定理、边界与定量结果

- **良分布素数子集的一致多维 Selberg 筛定理**：设素数子集 $\mathcal{P}$ 在模 $q \le x^\theta$（$\theta > 0$）的算术级数中满足一致 Bombieri–Vinogradov 型分布条件且相对密度受控。对容许 $k$-元组 $\mathcal{H} = \{h_1, \dots, h_k\}$（允许 $k$ 随 $x$ 缓慢增长并保持参数一致），通过优化多维单纯形 $\Delta_k$ 上的对称光滑权重，筛法比值 $M_k$ 满足一致下界
  $$M_k > \log k - 2\log\log k - O(1),$$
  从而当 $\frac{\theta}{2} M_k > m$（即元组规模满足指数标度 $k \gg \exp(c m / \theta)$）时，存在大量整数 $n \sim x$ 使平移集合 $\{n+h_1, \dots, n+h_k\}$ 中至少包含 $m + 1$ 个属于 $\mathcal{P}$ 的素数。
- **极短区间上的超对数稠密素数簇**：对任意固定 $\varepsilon > 0$，存在无穷多个长度不超过 $(\log x)^\varepsilon$ 的区间 $[x, x + (\log x)^\varepsilon]$ 包含至少 $\gg_\varepsilon \log\log x$ 个素数（远超素数定理平均期望 $(\log x)^{\varepsilon - 1} \to 0$！）。
- **同余连续素数串的正确量级下界**：对任意固定 $m \ge 1$ 与 $\varepsilon > 0$，给出满足 $p_{n+m} - p_n \le \varepsilon \log x$ 且 $p_n \equiv p_{n+1} \equiv \cdots \equiv p_{n+m} \pmod q$ 的连续同余素数串计数的正确量级下界；并在广义设定下覆盖正相对密度素数子集与大间隙所需的线性形式筛权重。

## 4. 关键方法机制与本仓工具库衔接

1. **大 $k$ 变分构造与集中度控制**：与 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 小 $k$ 处靠多项式基数值求解最大特征值不同，要使结果对随 $x$ 增长的 $k$（例如 $k \asymp (\log x)^\delta$）保持一致，本文在单纯形 $\Delta_k = \{t_i \ge 0 : \sum_{i=1}^k t_i \le 1\}$ 上采用近似乘积型变分测试函数 $F(t_1, \dots, t_k) \approx \prod_{i=1}^k g(k t_i)$（配合截断支撑），借概率大偏差/中心极限定理精准控制 $k$ 维积分比值，证明了 $\log k$ 主阶下界且显式追踪误差项对 $k$ 的依赖。
2. **公理化良分布接口**：将素数集合替换为满足 Bombieri–Vinogradov 均值条件、小素因子粗糙性及上界筛假设的抽象子集 $\mathcal{P}$，使后续文献（包括 [`fgkmt-2018-long-gaps-primes`](./fgkmt-2018-long-gaps-primes.md) 所需的带模筛除素数集）可以直接将本文当作黑盒模块调用。
3. **与本仓工具库衔接**：
   - 本仓 `SelbergSieveKit` 形式化了经典 Selberg 二次型筛权基础，可作为理解多维 Selberg 筛矩阵对角化（Möbius 反演变为变量 $y_{r_1,\dots,r_k}$）的入门起点；
   - `PARITY_BARRIERS_AND_2026_ROUTES` 与 `B03-gpy-symmetric-truncation` 严格界定了多维 Selberg 筛的适用边界：它极其擅长在滑动窗口 $n \sim x$ 上发现高密度素数簇或同余簇，但无法绕开二元哥德巴赫单点奇偶屏障。

## 5. 已知勘误、边界局限与排雷警示

1. **【核心壁垒排雷】`B03-gpy-symmetric-truncation` 阻止向单点二元哥猜移植**：无论多维筛权重如何在大 $k$ 下实现 $M_k \asymp \log k \to \infty$，其非负性前提完全系于对滑动整数 $n \in [x, 2x]$ 求和的平方权重 $\left(\sum_{d_i \mid n+h_i} \lambda_{d_1,\dots,d_k}\right)^2 \ge 0$。在固定偶数 $N$ 的二元哥猜卷积 $\sum_{n < N} \Lambda(n)\Lambda(N-n)$ 中，对称截断反射项丧失平方结构，故多维 Selberg 筛无法直接用于固定 $N$ 的二元哥猜。
2. **元组维数的指数膨胀（无法逼近孪生素数 $k=2$）**：按判据 $\frac{\theta}{2}M_k > m$ 与 $M_k \sim \log k$，在无条件 BV 水平 $\theta = 1/2$ 下，要确保 $m+1$ 个素数须取 $\log k \gtrsim 4m$（即 $k \gg \exp(4m)$）。如 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 数值求解所见，每增加 1 个素数，所需 $\log k$ 至少净增 $> 4$（$m=1..4$ 时 $\log k_{\min} \approx 10.75, 15.48, 19.99, 24.39$）。
3. **非有效常数与起始尺度**：底层良分布假设依赖 Bombieri–Vinogradov（受 Siegel 零点影响），故全部下界常数与起始阈值 $x_0(\varepsilon, m)$ 均非有效。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 审计（`DOI: 10.1112/s0010437x16007296` · `arXiv:1405.2593v2` · `OpenAlex: W1554274636` + 与 `maynard-2015-small-gaps-primes` 交叉核验 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 独立复算）
- **核查范围声明**：本次核查基于实时校验的 Compositio Math. 2016 / OpenAlex `W1554274636` 与 `arXiv:1405.2593v2` 元数据及摘要，结合本仓已审计的 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 核对了多维 Selberg 筛一致判据，并用 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 独立求解了 $M_k > \log k - 2\log\log k - 2$ 下的稠密素数簇指数标度；**未逐页审读 38 页期刊正文中的全部良分布技术引理**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4C）**：
  - 对 BV 水平 $\theta = 1/2$ 求解 $\log k - 2\log\log k - 2 = 4m$（$m=1,2,3,4$），精确解得 $\log k_{\min}(m) = 10.75,\ 15.48,\ 19.99,\ 24.39$，验证相邻步长严格落在 $(4, 6)$ 内，定量确认 $k \gg \exp(4m)$ 指数标度。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 本文核心贡献即建立参数 $k, x$ 与子集密度的一致性；
  - `log_and_boundary_terms`: `PASS` — $(\log x)^\varepsilon$ 区间内 $\gg_\varepsilon \log\log x$ 个素数及 $\log k - 2\log\log k - O(1)$ 阶数清晰；
  - `sign_and_parity`: `CAVEAT` — 严格依赖平方筛权非负性，已标注 `B03` 单点哥猜不可移植排雷；
  - `effectiveness_clarity`: `CAVEAT` — 依赖 Bombieri–Vinogradov 均值定理故常数与阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 公理化良分布前提陈述透明无循环；
  - `scaling_edge_cases`: `PASS` — 指数标度 $k \gg \exp(cm)$ 已独立数值复验；
  - `citation_and_errata`: `PASS` — Compositio Math. 152 (2016) 正式发表版与 `arXiv:1405.2593v2` 元数据一致；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/1405.2593` · `https://arxiv.org/e-print/1405.2593` · `https://arxiv.org/pdf/1405.2593.pdf`
- Compositio Mathematica 正式出版页：`https://doi.org/10.1112/s0010437x16007296`
- 上下游关联文献：[`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) · [`fgkmt-2018-long-gaps-primes`](./fgkmt-2018-long-gaps-primes.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算记录。
