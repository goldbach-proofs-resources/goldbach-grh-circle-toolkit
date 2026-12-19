# A new form of the error term in the linear sieve (`iwaniec-1980-linear-sieve-error`)

## 1. 元信息与适用定位

- **规范 ID**：`iwaniec-1980-linear-sieve-error`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Henryk Iwaniec，*Acta Arithmetica* 37 (1980), 307–320（`DOI: 10.4064/aa-37-1-307-320` · `Zbl 0444.10038` · `EuDML 205701`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代超 $1/2$ 分布水平筛法的奠基石；组合贪心二桶拆分经全量验证并由本仓 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 形式化；注意事项为线性筛奇偶壁垒 $f(2)=0$、$\varepsilon$ 剖分损失以及二元哥猜大移位退化 [`B13`](../../route_barriers_2026.json)）
- **核心假设**：无条件（`unconditional`），$(1+\eta)$-剖分含非显式 $\varepsilon$ 常数（`constants_effective: false`，但底层贪心二桶拆分本身完全构造性）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)

## 2. 核心问题与一页导读

在经典线性筛（Jurkat–Richert / Rosser–Iwaniec）中，余项通常按绝对值暴力放大为 $\sum_{d < D} |r(\mathcal{A}, d)|$，这使得素数等差数列问题被死死锁在 Bombieri–Vinogradov 的 $\theta = 1/2$ 平方根天花板之下。Henryk Iwaniec 在这篇 14 页划时代论文中发掘出 Rosser–Iwaniec 截断条件 $p_1 \cdots p_{i-1} p_i^2 \le D$（$p_1 > p_2 > \dots > p_r$）背后隐藏的深刻组合性质——**良因子化（well-factorability）**：只要容许在主项函数 $F(s), f(s)$ 中损失任意小的 $\varepsilon$，线性筛的余项便可精确改写为 $O_\varepsilon(1)$ 个**双线性余项和**
$$\sum_{m < M} \sum_{n < N} \alpha_m \beta_n\, r(\mathcal{A}, mn) \qquad (|\alpha_m| \le 1,\; |\beta_n| \le 1)$$
之和，且对**任意**满足 $MN = D$ 的双变量配平 $(M, N)$ 同时成立！这一双线性结构直接把线性筛余项送入 Linnik 色散法与 Kloosterman 和谱估计的射程，催生了 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)（$\theta = 4/7 - \varepsilon$）、Fouvry–Iwaniec 与当代 Pascadi / Maynard (2025) 超 $1/2$ 分布定理的整个谱系。

## 3. 可复用定理与引理清单

1. **Theorem 1（线性筛双线性 / 良因子化余项定理）**：对维数 $\kappa = 1$ 的线性筛问题、任意 $\varepsilon > 0$ 与任意分解 $D = MN$（$M \ge 1, N \ge 1$），存在至多 $O_\varepsilon(1)$ 组良因子化双线性系数 $|\alpha_m| \le 1,\, |\beta_n| \le 1$，使筛选计数 $S(\mathcal{A}, \mathcal{P}, z)$ 满足（令 $s = \frac{\log D}{\log z}$）：
   $$S(\mathcal{A}, \mathcal{P}, z) \le X V(z)\bigl(F(s) + \varepsilon\bigr) + \sum_{t \ll_\varepsilon 1} \sum_{m < M} \sum_{n < N} \alpha_m^{(t)} \beta_n^{(t)}\, r(\mathcal{A}, mn),$$
   $$S(\mathcal{A}, \mathcal{P}, z) \ge X V(z)\bigl(f(s) - \varepsilon\bigr) - \sum_{t \ll_\varepsilon 1} \sum_{m < M} \sum_{n < N} \widetilde{\alpha}_m^{(t)} \widetilde{\beta}_n^{(t)}\, r(\mathcal{A}, mn).$$
2. **线性筛主项函数 $F(s), f(s)$ 与精确奇偶壁垒**：满足微分差分方程 $(sF(s))' = f(s-1)\,(s > 3)$ 与 $(sf(s))' = F(s-1)\,(s > 2)$，初段闭式表达为
   $$F(s) = \frac{2 e^\gamma}{s}\;\;(1 \le s \le 3), \qquad f(s) = \begin{cases} 0 & (0 < s \le 2), \\ \dfrac{2 e^\gamma \log(s - 1)}{s} & (2 \le s \le 4). \end{cases}$$
   在 $s = 2$ 处严格有 $f(2) = 0$（线性筛奇偶壁垒）。
3. **Lemma 1（贪心二桶良因子化组合定理）**：若递减素数表 $p_1 \ge p_2 \ge \dots \ge p_r$ 满足 Rosser–Iwaniec 头部界 $p_1 \cdots p_{i-1} p_i^2 \le D$（$\forall i$），则对任意 $M, N \ge 1$ 且 $MN = D$，按从大到小贪心放入剩余容积比更大之桶，必得分解 $\prod p_i = m \cdot n$ 满足 $m \le M$ 且 $n \le N$。

## 4. 核心证明思路与形式化切入点

1. **$(1+\eta)$-素数区间剖分 + 贪心二桶拆分**：
   - 将 $(1, z]$ 按几何级数 $D_j = (1+\eta)^j$ 细分为短区间，使乘积落入某一格箱的约数条件解耦为只依赖箱序号的组合权重 $\chi(D_{j_1}, \dots, D_{j_r})$；
   - 在每个满足头部条件 $D_{j_1}\cdots D_{j_{i-1}} D_{j_i}^2 \le D$ 的箱内，应用贪心二桶拆分把箱指标集分为两部分，乘积分别落在 $m < M$ 与 $n < N$，由此分离出独立系数 $\alpha_m, \beta_n$。
2. **本仓现成 Lean 4 形式化直接衔接**：
   - [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 已在纯 Mathlib 中完整形式化了 `IsDWell`、`IsDWellLE` 及 `greedy_two_bucket_factorization` / `greedy_three_bucket_factorization`（代码注释直接引用 *Iwaniec, Acta Arith. 37 (1980), 307–320*！）；
   - [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 提供二维对偶筛的 Buchstab 水平记账与首击分带恒等式，可与本论文的线性筛框架对照使用。

## 5. 已知勘误、边界局限与排雷警示

- **不可打破的线性筛奇偶壁垒（[`B01`](../../route_barriers_2026.json)、[`B04`](../../route_barriers_2026.json)）**：本文的突破在于控制**余项**（把 $D$ 推过 $x^{1/2}$），而非改变主项函数 $f(s)$！只要 $s \le 2$（例如用筛选出纯素数需 $z = x^{1/2}$，即使假定 Elliott–Halberstam $\theta = 1$ 也仅达 $s = 2$），下界恒为 $f(2) = 0$。
- **二元哥猜大移位退化（[`B13`](../../route_barriers_2026.json)）**：将本文双线性余项喂给 BFI / Deshouillers–Iwaniec 色散估计以获得 $\theta > 1/2$ 时，必须要求等差数列剩余类 $a \neq 0$ 固定；二元哥猜中 $a = N$ 随模数增长导致色散退化失效。
- **非良因子化反例**：若约数 $d \le D$ 不满足 `IsDWellLE(D, ps)`（例如 $D = 1000$ 下的半素数 $d = 29 \times 31 = 899$，$31 \cdot 29^2 = 26{,}071 > 1000$），则无法对 $M = 25, N = 40$ 拆出 $m \le 25, n \le 40$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.4064/aa-37-1-307-320` · `Zbl 0444.10038` · `EuDML 205701` + 本仓 `DWellFactorizationKit.lean` 源码审阅 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §8 全量组合与数值检验）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、审阅本仓 `DWellFactorizationKit.lean` 对本文良因子化拆分的纯 Mathlib 形式化声明，并在 Python stdlib 中校验线性筛 $F(s), f(s)$ 闭式/积分值、穷举 $D = 5000$ 全部 258 个无平方 `IsDWellLE(5000)` 序列在 6 组 $(M, N)$ 分解上的贪心二桶拆分及非良因子化反例；**未**下载或 OCR 1980 年原 PDF 逐行审校 $(1+\eta)$ 剖分常数。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对一切满足 $MN = D$ 的双变量分解一致成立；
  - `log_and_boundary_terms`: `PASS` — $(1+\eta)$-剖分与 $F(s), f(s)$ 在 $s = 2, 3, 4$ 处的连续拼接精确无误；
  - `sign_and_parity`: `CAVEAT` — 严格受制于 $f(2) = 0$ 奇偶壁垒（`B01`, `B04`）；
  - `effectiveness_clarity`: `CAVEAT` — $(1+\eta)$ 剖分带来非显式 $O_\varepsilon$ 盒数（但底层二桶组合拆分完全构造性）；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件组合筛定理；
  - `scaling_edge_cases`: `CAVEAT` — 严格依赖 `IsDWellLE` 头部条件，且对接超 $1/2$ 色散时在 $a = N$ 处撞 `B13`；
  - `citation_and_errata`: `PASS` — 经典定稿无已知核心勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §8 独立验证输出：
    1. 线性筛 ($\kappa = 1$) 主项函数精确检验：$F(1) = 3.562145$、$F(2) = 1.781072$、$F(3) = 1.187382$、$F(4) = 1.021642$（2000 段 Simpson 积分）；$f(2) = 0.000000$（精确奇偶壁垒）、$f(3) = 0.823030$、$f(4) = 0.978354$，验证 $0 < f(4) < 1 < F(4) < F(3) < F(2) < F(1)$；
    2. 贪心二桶良因子化全量检验：$D = 5000$ 下共枚举全部 `258` 个递减无平方 `IsDWellLE(5000)` 素数表，在全部 6 组 $(M, N) \in \{(1,5000), (10,500), (25,200), (50,100), (70,72), (100,50)\}$ 上零例外成功拆分；
    3. 反例校验：$d = 29 \times 31 = 899 \le 1000$ 违反 `IsDWellLE(1000)`（$31 \times 29^2 = 26{,}071 > 1000$），且对 $M = 25, N = 40$ 穷举全部约数确认无可行拆分。

## 7. L3 正文与源码获取指引

- EuDML / 波兰数学数字图书馆开放获取全文：`https://eudml.org/doc/205701`
- 官方 DOI：`https://doi.org/10.4064/aa-37-1-307-320` · zbMATH：`https://zbmath.org/0444.10038`
- 关联后续与本仓形式化：[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)、[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)、[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原 PDF。
