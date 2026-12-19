# Additive Number Theory: The Classical Bases (`nathanson-1996-additive-classical-bases`)

## 1. 元信息与适用定位

- **规范 ID**：`nathanson-1996-additive-classical-bases`
- **轨道 / 类型**：`classic` / `monograph`（版权专著，仅维护非营利章节导航与书目指针）
- **作者与出处**：Melvyn B. Nathanson，*Graduate Texts in Mathematics* 164, Springer-Verlag New York, 1996（xiv + 342 pp. · `DOI: 10.1007/978-1-4757-3845-2` · `ISBN: 978-0-387-94656-6` · `Zbl 0859.11002`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（唯一在单册研究生教材中完整自包含证毕 Waring–Hua、Schnirelmann、Vinogradov 三素数与陈景润定理的权威专著；Python 独立验证 Ch. 8 三素数奇异级数 $\mathfrak{S}_3(n)$ 含严格尾界及 Ch. 10 陈氏表法在 `[4, 2000]` 零例外；注意事项在于 Ch. 8/10 常数非有效与 Springer 版权零镜像红线）
- **核心假设**：无条件（`unconditional`），渐近阈值**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)

## 2. 核心问题与一页导读

Melvyn B. Nathanson 的 *Additive Number Theory: The Classical Bases*（Springer GTM 164，342 页）是面向哥德巴赫猜想与经典加性基问题最自包含的研究生教材。相比专攻圆法工具箱的 [`vaughan-1997-hardy-littlewood-method`](./vaughan-1997-hardy-littlewood-method.md)，Nathanson 将**加性数论的四大核心支柱**完整打通在同一套记号下：前半册（Ch. 1–6）精讲四平方和、多边形数、Waring 问题的初等与圆法证明、Weyl 差分不等式与 Hua 引理；后半册（Ch. 7–10）直接进入哥德巴赫问题核心——从 Schnirelmann 密度与 Schnirelmann 定理（Ch. 7）、以 Vaughan 恒等式与 Siegel–Walfisz 证毕 Vinogradov 三素数定理（Ch. 8），直至 Selberg 筛、线性筛与陈景润定理 $2N = p + P_2$ 的完整教材级证明（Ch. 9–10）。

## 3. 可复用定理与引理清单（章节—障碍—工具箱精确导航表）

| 专著章节 | 核心数学内容 | 对应的本仓障碍与 Lean 模块 |
| :--- | :--- | :--- |
| **Ch. 1–6**: Squares, Polygonal Numbers, Waring, Weyl & Hua | Lagrange 四平方和、Cauchy 多边形数、Hilbert–Waring 定理、Weyl 差分次弧指数和估计与 Hua $2^k$ 阶矩引理 | [`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) |
| **Ch. 7**: Schnirelmann Density & Goldbach | Schnirelmann 密度、Mann 定理、素数和集正密度与任意整数表为有界个素数之和（对比 [`ramare-1995-snirelman-constant`](./ramare-1995-snirelman-constant.md) 显式推进至 $\le 6$） | [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) |
| **Ch. 8**: Vinogradov's Three-Primes Theorem | Vaughan 恒等式处理素数次弧、Siegel–Walfisz 处理主弧、三素数奇异级数 $\mathfrak{S}_3(n) = \prod_{p\mid n}(1 - (p-1)^{-2})\prod_{p\nmid n}(1 + (p-1)^{-3})$（奇数 $> 1$、偶数 $= 0$） | [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) |
| **Ch. 9–10**: Selberg Sieve, Linear Sieve & Chen's Theorem | Selberg $\Lambda^2$ 上界筛、线性筛上下界（Jurkat–Richert/Iwaniec 型）、Bombieri–Vinogradov 输入与陈氏切换法证毕 $2N = p + P_2$ | [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) |

## 4. 核心证明思路与形式化切入点

1. **三素数奇异级数奇偶结构（Ch. 8）**：在 Lean 4 形式化三素数圆法时，$\mathfrak{S}_3(n)$ 在 $p = 2$ 处的局部因子直接决定奇偶可表性——当 $2 \mid n$ 时因子 $1 - 1/(2-1)^2 = 0$ 使主项精确归零；当 $2 \nmid n$ 时 $p = 2$ 贡献因子 $1 + 1/(2-1)^3 = 2$，且全无穷积受孪生素数常数 $C_2$ 下界控为 $\mathfrak{S}_3(n) \ge 2 C_2 \approx 1.32032 > 1$。
2. **陈氏切换法与奇偶屏障对照（Ch. 10）**：Ch. 10 完整展示了如何用线性筛上下界加权消去 $2N - p = q_1 q_2 q_3$ 的半素数余项，同时清晰暴露为何切换法止步于 $p + P_2$ 而不能推进至 $p + p'$（[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json)）。

## 5. 已知勘误、边界局限与排雷警示

- **非有效充分大阈值**：Ch. 8 的 Vinogradov 定理与 Ch. 10 的陈景润定理分别以 Siegel–Walfisz 与 Bombieri–Vinogradov 作为黑盒，导致充分大阈值 $N_0$ 严格非有效；全区间显式无条件结果须转接 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)、[`yamada-2015-explicit-chen`](./yamada-2015-explicit-chen.md) 与 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)。
- **陈氏常数非最优**：Ch. 10 优先追求证明自包含与教学可读性，未采用双筛优化；如需前沿显式下界常数请查阅 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md)。
- **版权红线**：Springer-Verlag 版权专著（GTM 164）；本仓坚持严格非营利公益学术定位，以 MIT/Apache-2.0 兼容方式独立撰写章节导航，绝不镜像全文 PDF 或链接任何盗版站点。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 纸笔与数值核查（`DOI 10.1007/978-1-4757-3845-2` + `ISBN 978-0-387-94656-6` + `Zbl 0859.11002` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 实测）
- **核查范围声明**：本次核查基于 Springer 与 zbMATH 权威书目元数据完成 10 章—工具箱映射，并用 Python 独立验证 Ch. 8 三素数奇异级数 $\mathfrak{S}_3(n)$（含严格无穷积截断尾界）及 Ch. 10 陈氏表法计数；因属闭源版权专著，**未抓取或镜像书籍电子全文**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Waring 阶数、Schnirelmann 密度、圆法主次弧及线性筛水平量词清晰自洽；
  - `log_and_boundary_terms`: `PASS` — 奇异级数收敛尾界与三素数 $n^2/(\log n)^3$ 主项阶无误；
  - `sign_and_parity`: `PASS` — $\mathfrak{S}_3(n)$ 在偶数处由 $p=2$ 因子精确为零、在奇数处严格 $> 1$；
  - `effectiveness_clarity`: `CAVEAT` — Ch. 8 与 Ch. 10 隐含阈值因 Siegel–Walfisz / BV 均非有效；
  - `circularity_hidden_assumptions`: `PASS` — 各章依赖链条自包含且明确声明所用解析黑盒；
  - `scaling_edge_cases`: `PASS` — Ch. 8 主次弧切分 $Q = (\log N)^B$ 与 Ch. 10 筛限参数衔接准确；
  - `citation_and_errata`: `PASS` — `DOI 10.1007/978-1-4757-3845-2`、`ISBN 978-0-387-94656-6`、`Zbl 0859.11002` 核验一致；
  - `empirical_or_formal_check`: `PASS` — Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - Ch. 8 三素数奇异级数 $\mathfrak{S}_3(n)$（素数截断至 $P = 10^5$，严格乘性尾界 $\le \exp(1/(2(P-1)^2)) < 1 + 10^{-9}$）：偶数 $n \in \{6, 8, 100\}$ 精确为 `0`；奇数 $\mathfrak{S}_3(7) = 2.22673698$、$\mathfrak{S}_3(9) = 1.53397436$、$\mathfrak{S}_3(15) = 1.41597634$、$\mathfrak{S}_3(105) = 1.37029968$，全部严格 $> 1$；
    - Ch. 10 陈氏表法 $2N = p + P_2$：扫描偶数区间 `[4, 2000]` 零例外，其中 `2N = 1000` 有 `122` 组表法、`2N = 2000` 有 `207` 组表法。

## 7. L3 正文与源码获取指引

- 官方出版商页面（Springer GTM 164 DOI）：`https://doi.org/10.1007/978-1-4757-3845-2`（`ISBN: 978-0-387-94656-6`）
- zbMATH 权威书目索引：`https://zbmath.org/0859.11002`
- 版权提示：请通过机构图书馆或正版渠道查阅原文，本仓绝不镜像版权专著或链接盗版站点；关联原始论文见 [`vinogradov-1937-three-primes`](./vinogradov-1937-three-primes.md) 与 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)。
