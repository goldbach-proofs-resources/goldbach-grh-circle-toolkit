# The Difference Between Consecutive Primes, II (`baker-harman-pintz-2001-consecutive-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`baker-harman-pintz-2001-consecutive-primes`（L1 索引：[`baker-harman-pintz-2001-consecutive-primes.json`](../index.d/baker-harman-pintz-2001-consecutive-primes.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（无条件短区间素数存在性的世纪世界纪录）
- **作者与出处**：R. C. Baker, G. Harman, J. Pintz，*Proceedings of the London Mathematical Society* (3) 83 (2001), no. 3, 532–562（`DOI: 10.1112/plms/83.3.532` · `OpenAlex: W2094054391`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（借助 Harman 组合筛法、Watt 均值定理与精细 Type-I/II 估计无条件证明 $[x - x^{0.525}, x]$ 必含 $\ge \frac{9}{100} \frac{x^{0.525}}{\log x}$ 个素数，距 RH/Legendre $1/2$ 壁垒仅余 $1/40$；须严防两类常见误用：一是本文仅给**下界**而非渐近短区间 PNT，二是充分大门槛 $x_0$ 非有效且 $x = 126$ 处确为空区间）
- **核心假设**：无条件（`unconditional`）；「对一切充分大 $x$」之门槛 $x_0$ 未显式计算（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B11-beyond-grh-zero-conjectures` · `BuchstabLevelKit`、`ZetaZeroDensityKit`、`ElementaryWindowBoundsKit`

## 2. 核心问题与一页导读

在无条件短区间素数理论中，存在两条平行但本质不同的赛道：
1. **短区间素数渐近公式（Asymptotic PNT）**：证明 $\pi(x) - \pi(x - x^\theta) \sim x^\theta / \log x$。这条赛道直接受制于 $\zeta(s)$ 的全局零点密度最坏指数 $A_{\max}$（$\theta > 1 - 1/A_{\max}$），从 [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) 的 $7/12 = 0.5833\dots$ 一直停滞到 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 才降至 $17/30 = 0.5667\dots$（而更高阶的 Gowers 一致性在 [`teravainen-2026-gowers-primes-5-8`](./teravainen-2026-gowers-primes-5-8.md) 处位于 $5/8 + \varepsilon$）。
2. **短区间素数正比例下界（Consecutive Prime Gaps）**：仅要求证明 $\pi(x) - \pi(x - x^\theta) \gg x^\theta / \log x$（从而导出相邻素数间隙 $p_{n+1} - p_n \ll p_n^\theta$）。

自 Heath-Brown 与 Iwaniec (1979) 首次引入组合筛法打破 $7/12$ 至 $11/20 = 0.55$ 以来，历经 Pintz (1984: $17/31$)、Iwaniec–Pintz (1984: $23/42$)、Lou–Yao (1992: $6/11$) 与 Baker–Harman (1996 Part I: $0.535$) 的接力，R. C. Baker、G. Harman 与 J. Pintz 于 2001 年在这篇 31 页名作（被引 714 次）中将 Harman 迭代 Buchstab 筛法与 Watt 的 Dirichlet 多项式均值估计发挥到极致，无条件突破至
$$\theta = 0.525 = \frac{21}{40} = \frac{1}{2} + \frac{1}{40}!$$
二十五年来，这一数字始终高居无条件相邻素数间隙世界纪录之巅，距离黎曼猜想给出的 $1/2 + \varepsilon$ 仅有 $0.025$ 的咫尺之遥。

## 3. 核心定理、边界与定量结果

- **主定理（Baker–Harman–Pintz 2001）**：对一切充分大的 $x \ge x_0$，无条件成立
  $$\pi(x) - \pi\!\left(x - x^{0.525}\right) \ge \frac{9}{100}\,\frac{x^{0.525}}{\log x},$$
  从而特别地对一切充分大 $n$ 有相邻素数间隙上界 $p_{n+1} - p_n \ll p_n^{0.525}$。
- **无条件短区间素数指数完整阶梯（精确有理全序）**：
  $$\frac{5}{8}\;(\text{Ingham 1937}) > \frac{3}{5}\;(\text{Montgomery}) > \frac{7}{12}\;(\text{Huxley 1972 PNT}) > \frac{17}{30}\;(\text{Guth–Maynard 2024 PNT}) > \frac{11}{20}\;(\text{HBI 1979}) > \frac{17}{31}\;(\text{Pintz}) > \frac{23}{42}\;(\text{IP 1984}) > \frac{6}{11}\;(\text{LY 1992}) > 0.535\;(\text{BH I 1996}) > \mathbf{\frac{21}{40} = 0.525}\;(\text{BHP II 2001}) > \frac{1}{2}\;(\text{RH / Legendre}).$$
  本文较 Huxley 渐近门槛 $7/12$ 净省 $\frac{7}{120} \approx 0.0583$，较 Guth–Maynard 2024 渐近门槛 $17/30$ 仍低 $\frac{1}{24} \approx 0.0417$，距 $1/2$ 仅剩 $\frac{1}{40} = 0.025$！

## 4. 关键方法机制与本仓工具库衔接

1. **Harman 组合筛法 + Watt 均值定理 + 精细双线性分解**：
   - 将短区间 $(x - y, x]$（$y = x^{0.525}$）上的素数计数与全区间大尺度的对比基准同步施以多步 **Buchstab 恒等式**拆解；
   - 对可计算渐近公式的 Type-I / Type-II 双线性区域（其中系数支持长度落入 Watt 均值定理、Deshouillers–Iwaniec 谱界或 Halász–Montgomery 大值法可覆盖区间），精确替换为渐近主项；
   - 对无法求渐近的难缠区域（尤其对应素因子位于「死区」的双线性块），凭借**非负性将其单向舍弃**（只需保证被舍弃的总质量严格小于 $1 - 9/100 = 0.91$ 倍主项！），从而把「素数下界」问题转化为大规模二维/多维 Buchstab 体积积分优化问题，最终在 $0.525$ 处保留净余量 $0.09 > 0$！
2. **与本仓 Lean 4 工具库和当代前沿的衔接**：
   - `BuchstabLevelKit` 形式化了 Buchstab 恒等式拆分与层级控制，直接呼应 Harman 筛法组合骨架；
   - `ZetaZeroDensityKit` 与 `ElementaryWindowBoundsKit` 承接短区间素数计数与零点密度接口；
   - 另参见 Wave 11B 显式化跟进 `visser-2026-primes-short-intervals-rh`（在假设 RH 的高昂代价下将 BHP 区间显式化至 $x \ge 3.5 \times 10^{90}$）。

## 5. 已知勘误、边界局限与排雷警示

- **【关键区分】下界 $0.525$ 不可冒充短区间素数渐近定理**：凡下游证明需要 $\pi(x) - \pi(x-y) \sim y/\log x$（例如需要精确主项相消或高阶 Gowers 一致性），绝不能直接调用 BHP 2001 的 $0.525$，而必须回退至 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 的 $17/30$、[`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) 的 $7/12$ 或 [`teravainen-2026-gowers-primes-5-8`](./teravainen-2026-gowers-primes-5-8.md) 的 $5/8$！
- **【非有效起步阈值 $x_0$ 与精确小 $x$ 反例 $x = 126$】**：本文仅证明存在某个未计算的充分大 $x_0$（`constants_effective: false`）；若盲目将其套用到小尺度，我们实测发现 **$x = 126$ 处 $(126 - 126^{0.525}, 126] = (113.339\dots, 126]$ 严格不含任何素数**（恰因知名记录素数间隙 $127 - 113 = 14 > 12.6606$）！
- **奇偶损耗与最后 $0.025$ 鸿沟**：舍弃难缠双线性区域本质上仍是与奇偶性约束（`B01`）妥协的产物；跨越 $0.525 \to 0.500$（Legendre 猜想）在无条件框架下仍存在巨大分析障碍。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.1112/plms/83.3.532` · `OpenAlex: W2094054391` + 与 [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md)、[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 及 [`teravainen-2026-gowers-primes-5-8`](./teravainen-2026-gowers-primes-5-8.md) 交叉校对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §9 全量扫描）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W2094054391`，被引 714 次）、与 Harman 专著 *Prime-Detecting Sieves* 及本库已有短区间素数条目的交叉校对，以及纯标准库 Python 对完整指数阶梯和全部 $x \in [2, 100{,}000]$ 上区间 $(x - x^{0.525}, x]$ 素数个数的穷举验证；未对 31 页付费原 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 9]`）**：
  - **完整有理指数阶梯断言**：严格验证 `5/8 > 3/5 > 7/12 > 17/30 > 11/20 > 17/31 > 23/42 > 6/11 > 0.535 > 21/40 (=0.525) > 1/2`，并精确核验 `21/40 - 1/2 = 1/40`、`7/12 - 21/40 = 7/120`、`17/30 - 21/40 = 1/24`；
  - **珍贵小尺度边界反例捕获**：穷举检查 $[2, 100{,}000]$ 全部 `99,999` 个整数，证实 **$x = 126$ 是整个区间内唯一使 $(x - x^{0.525}, x]$ 为空的整数**（精确核验 $113 < 126 - 126^{0.525} = 113.339\dots < 114$ 而下一个素数为 $127$），直观印证了「充分大 $x \ge x_0$」量词的必要性；
  - **大尺度全覆盖与密度下界实测**：对全部 $x \in [127, 100{,}000]$（`99,874` 个连续整数）**0 空区间**（最小素数个数 `1` 取在 $x = 127$）；在 $[1000, 100{,}000]$ 上归一化密度 $\frac{\pi(x)-\pi(\lfloor x-x^{0.525}\rfloor)}{x^{0.525}/\log x}$ 实测最小值为 **`0.326`**，稳健高于 BHP 渐近下界常数 $9/100 = 0.09$（逾 $3.6\times$ 安全裕度）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 仅提供正比例下界 $(9/100)x^{0.525}/\log x$ 而非渐近公式，且严格要求 $x \ge x_0$ 充分大；
  - `log_and_boundary_terms`: `PASS` — 主项 $x^{0.525}/\log x$ 与系数 $9/100$ 量纲精确无误；
  - `sign_and_parity`: `PASS` — Harman 非负舍弃法与 Buchstab 交替符号处理严谨；
  - `effectiveness_clarity`: `CAVEAT` — 起步阈值 $x_0$ 未有效算出（需 RH 显式化参考 Wave 11B `visser-2026-primes-short-intervals-rh`）；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件组合筛 + Dirichlet 均值定理，无循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 实测捕获小尺度空区间反例 $x = 126$（间隙 $127 - 113 = 14 > 126^{0.525}$），切忌忽略 $x \ge x_0$ 条件；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 9]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / Wiley *Proc. London Math. Soc.*）：`https://doi.org/10.1112/plms/83.3.532`
- OpenAlex 书目记录：`https://openalex.org/W2094054391`
- 关联短区间素数谱系：[`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) · [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) · [`teravainen-2026-gowers-primes-5-8`](./teravainen-2026-gowers-primes-5-8.md) · [`selberg-1943-primes-short-intervals`](./selberg-1943-primes-short-intervals.md)（显式化跟进另见 Wave 11B `visser-2026-primes-short-intervals-rh`）
- 版权提示：2001 年 *Proc. London Math. Soc.* 版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
