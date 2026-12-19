# Partial sums of the Möbius function (`soundararajan-2009-mobius-partial`)

## 1. 元信息与适用定位

- **规范 ID**：`soundararajan-2009-mobius-partial`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Kannan Soundararajan，*Journal für die reine und angewandte Mathematik (Crelle's Journal)* 631 (2009), 141–152（[`DOI: 10.1515/crelle.2009.044`](https://doi.org/10.1515/crelle.2009.044)，[`arXiv:0705.0723`](https://arxiv.org/abs/0705.0723)，OpenAlex `W2963693942`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（RH 下 Mertens 函数 $M(x)$ 估计实现外层指数突破至 $(\log x)^{1/2}$ 的历史里程碑；严格条件依赖 RH、常数非显式，内层 $(\log\log x)^{14+\varepsilon}$ 随即被 Balazard–de Roton 2008 锐化为 $5/2+\varepsilon$，且数值上直到极大天文尺度 $\log\log x \approx 650.9$ 才反超 Maier–Montgomery）
- **核心假设**：黎曼猜想（`rh`），常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap` · `ExplicitChebyshevMertensKit`、`SmoothMoebiusKit`、`SquarefreeMobiusSieveKit`、`ZetaZeroDensityKit`

## 2. 核心问题与一页导读

记 Mertens 函数 $M(x) = \sum_{n \le x} \mu(n)$。经典结论表明 $M(x) \ll_\varepsilon x^{1/2+\varepsilon}$ 等价于黎曼猜想（RH），但在 RH 成立的前提下如何精确压低 $x^{1/2}$ 之外的次指数因子一直是百年核心问题：Littlewood (1912) 给出 $\exp(C \log x / \log\log x)$，Titchmarsh (1927) 与 Maier–Montgomery (2009) 推进至 $\exp(C (\log x)^{39/61})$。Kannan Soundararajan 在 2007 年贴出、2009 年发表于 Crelle 期刊的这篇 12 页名篇中，发明了**RH 零点异常聚集频率估计法**，首次把外层指数由 $39/61 \approx 0.6393$ 一举压至与猜想下限相匹配的平方根阶 $(\log x)^{1/2}$，证明了 $M(x) \ll_\varepsilon x^{1/2}\exp((\log x)^{1/2}(\log\log x)^{14+\varepsilon})$，直接催生了 Balazard–de Roton (2008)（$14 \to 5/2$）与 Ye (2014)（等差数列 GRH 推广）等全部现代基准。

## 3. 核心定理、边界与定量结果

- **主定理（RH 下 Mertens 函数界）**：假设黎曼猜想（RH），则对任意 $\varepsilon > 0$ 有
  $$M(x) = \sum_{n \le x} \mu(n) \ll_\varepsilon x^{1/2} \exp\!\left((\log x)^{1/2} (\log\log x)^{14 + \varepsilon}\right).$$
- **RH 下 $M(x)$ 百年演进谱系（$\log(|M(x)|/\sqrt{x})$ 的上包络）**：
  1. Littlewood (1912)：$O(\log x / \log\log x)$；
  2. Maier–Montgomery (2009)：$O((\log x)^{39/61})$；
  3. **Soundararajan (2009，本文)**：$O_\varepsilon((\log x)^{1/2}(\log\log x)^{14+\varepsilon})$；
  4. Balazard–de Roton (2008，[`balazard-de-roton-2008-mobius-notes`](./balazard-de-roton-2008-mobius-notes.md))：$O_\varepsilon((\log x)^{1/2}(\log\log x)^{5/2+\varepsilon})$（内层幂次净省 $23/2$）；
  5. Ye (2014，[`ye-2014-mobius-ap`](./ye-2014-mobius-ap.md))：GRH 下任意等差数列 $O_\varepsilon((\log z)^{1/2}(\log\log z)^{3+\varepsilon})$；
  6. 2026 负矩路线（[`visio-vanitas-2026-neg-moments-grh`](./visio-vanitas-2026-neg-moments-grh.md) 等）：进一步向 $(\log x)^{1/2}/\log\log x$ 级推进。
- **核心技术引理（零点聚集频率测度）**：在 RH 下估计高度区间 $[T, 2T]$ 内短窗含异常多零点纵坐标的测度，结合 $\log|\zeta(\sigma+it)|$ 的显式公式下界，按 $|1/\zeta(\sigma+it)|$ 的大小分层控制 Perron 围道积分 $\frac{1}{2\pi i}\int_{c-iT}^{c+iT} \frac{x^s}{s\,\zeta(s)}\,ds$，从而无需假设任何超越 RH 的零点间距/简零点猜想即可将积分横线逼近 $\sigma = \frac{1}{2} + \alpha$。

## 4. 关键方法机制与本仓工具库衔接

1. **频率分层代替逐点最坏界**：Littlewood 的 $\exp(C\log x / \log\log x)$ 源于在整条纵线 $\sigma = \frac{1}{2} + \alpha$ 上统一套用最坏情况的逐点下界 $|\zeta(\sigma+it)|^{-1} \ll \exp(C \frac{\log t}{\log\log t})$；Soundararajan 的关键洞见是极端小值 $|\zeta(\sigma+it)|$ 只出现在零点高度异常密集的极稀薄集合上——通过对短区间零点数偏差高阶矩的估计控制该稀薄集合的勒贝格测度，在 $L^1$ 积分意义下把最坏情况从 $\log T / \log\log T$ 压低至接近 $\sqrt{\log T}$，再优化 $T$ 与 $\alpha$ 即得 $(\log x)^{1/2}$ 阶。
2. **与本仓工具库的衔接**：
   - `ExplicitChebyshevMertensKit`、`SmoothMoebiusKit` 与 `SquarefreeMobiusSieveKit` 构成莫比乌斯部分和、光滑截断与无平方因子筛法的基础工具链；
   - `ZetaZeroDensityKit` 与 [`balazard-de-roton-2008-mobius-notes`](./balazard-de-roton-2008-mobius-notes.md)、[`ye-2014-mobius-ap`](./ye-2014-mobius-ap.md) 共同构成对标 2026 RH/GRH 负矩与莫比乌斯和改进的标准历史基线。

## 5. 已知勘误、边界局限与排雷警示

- **内层指数已被即时改进**：在本文正式刊印（2009）之前，Balazard & de Roton 已于 2008 年（[`balazard-de-roton-2008-mobius-notes`](./balazard-de-roton-2008-mobius-notes.md)）顺着本文预印本 `arXiv:0705.0723` 精细化了频率测度与带宽平衡，将内层指数从 $14 + \varepsilon$ 锐降至 $5/2 + \varepsilon$；引用 RH 下最佳传统频率法基准时应并列引述 Balazard–de Roton (2008)。
- **反直觉的天文交叉尺度警告**：经 Python 对数空间精确二分计算，因为 $(\log\log x)^{14}$ 增长极快，Soundararajan 的包络 $(\log x)^{1/2}(\log\log x)^{14}$ 直到 $u = \log\log x \approx 650.9$（即 $\log x \approx e^{650.9} \approx 10^{282}$）才在数值上严格低于 Maier–Montgomery 的 $(\log x)^{39/61}$；而 Balazard–de Roton 的 $(\log\log x)^{5/2}$ 将该交叉点大幅提前至 $\log\log x \approx 78.2$（在 $u = 200$ 处已满足 $\text{BdR} < \text{MM} < \text{Sound} < \text{Littlewood}$）。
- **小 $x$ 经验边界辨析**：数值检验 $M(x)/\sqrt{x}$ 时须避开极小点（$x=1$ 时 $|M(1)|/\sqrt{1} = 1.0$，$x=5$ 时 $2/\sqrt{5} \approx 0.8944$）；在 $[200, 50{,}000]$ 上最大值精确为 $0.56569 < 0.6$（于 $x = 200,\; M(200) = -8$ 取得）。此外，Odlyzko–te Riele (1985) 已证伪 Mertens 猜想 $|M(x)| \le \sqrt{x}$，因此 $\sqrt{x}$ 之外的增长因子本质上不可完全消除。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（DOI `10.1515/crelle.2009.044` + arXiv `0705.0723v2` + OpenAlex `W2963693942` + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §9 独立断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex/arXiv API 一手元数据（确认 v1 `2007-05-05`、v2 `2008-02-13` 及 Crelle 631 pp. 141–152 正式出版记录）、与 [`balazard-de-roton-2008-mobius-notes`](./balazard-de-roton-2008-mobius-notes.md) 及 [`ye-2014-mobius-ap`](./ye-2014-mobius-ap.md) 的基准链交叉比对，以及纯标准库 Python 对 $M(x)$（$1 \le x \le 50{,}000$）与四代 RH 包络交叉点的独立复算，未对 11 页原文逐行验证全部引理常数。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 9]`）**：
  - **精确 Mertens 函数核验（$1 \le x \le 50{,}000$）**：实算精确检查点 $M(10) = -1$、$M(100) = 1$、$M(1000) = 2$、$M(10{,}000) = -23$、$M(50{,}000) = 23$，并与独立求和零误差一致；在 $[200, 50{,}000]$ 上精确测得 $\max |M(x)|/\sqrt{x} = 0.56569 < 0.6$（于 $x = 200$ 取得），同时记录全局极值 $1.0$ 位于 $x = 1$；
  - **四代 RH 包络对数空间精确比对与交叉二分**：验证 $1/2 < 39/61 < 1$ 与 $14 - 5/2 = 23/2$，在 $u = \log\log x = 1000$ 处严格成立 $\text{BdR} < \text{Sound} < \text{MM} < \text{Littlewood}$，而在 $u = 200$ 处为 $\text{BdR} < \text{MM} < \text{Sound} < \text{Littlewood}$；精确二分求得相对 Maier–Montgomery ($39/61$) 的交叉点分别为 $\log\log x = 650.9$（Soundararajan）与 $\log\log x = 78.2$（Balazard–de Roton）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\forall \varepsilon > 0$ 的 RH 渐近界量词清晰无歧义；
  - `log_and_boundary_terms`: `PASS` — 内外层对数结构 $(\log x)^{1/2}(\log\log x)^{14+\varepsilon}$ 与与 BdR 的 $23/2$ 差值精确核验；
  - `sign_and_parity`: `PASS` — $\mu(n)$ 莫比乌斯和符号与 $|M(x)|$ 绝对值口径无误；
  - `effectiveness_clarity`: `CAVEAT` — $O_\varepsilon$ 常数非显式；
  - `circularity_hidden_assumptions`: `CAVEAT` — 严格条件依赖于 RH（不需额外简零点或对关联假设）；
  - `scaling_edge_cases`: `CAVEAT` — $(\log\log x)^{14}$ 导致相对 Maier–Montgomery 的实际反超推迟至 $\log\log x \approx 650.9$，且小 $x < 200$ 上 $|M(x)|/\sqrt{x}$ 可高于 $0.6$；
  - `citation_and_errata`: `PASS` — DOI `10.1515/crelle.2009.044`、arXiv `0705.0723v2`、OpenAlex `W2963693942` 与 Crelle 631 pp. 141–152 完全核实；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §9 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 开放获取预印本（v2，11 页）：`https://arxiv.org/abs/0705.0723`
- De Gruyter Crelle's Journal 官方 DOI：`https://doi.org/10.1515/crelle.2009.044`
- 直接姊妹篇与后续进展：[`balazard-de-roton-2008-mobius-notes`](./balazard-de-roton-2008-mobius-notes.md) · [`ye-2014-mobius-ap`](./ye-2014-mobius-ap.md) · [`visio-vanitas-2026-neg-moments-grh`](./visio-vanitas-2026-neg-moments-grh.md)
