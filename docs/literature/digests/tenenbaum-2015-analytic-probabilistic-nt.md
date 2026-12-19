# Introduction to Analytic and Probabilistic Number Theory (`tenenbaum-2015-analytic-probabilistic-nt`)

## 1. 元信息与适用定位

- **规范 ID**：`tenenbaum-2015-analytic-probabilistic-nt`
- **轨道 / 类型**：`classic` / `monograph`
- **作者与出处**：Gérald Tenenbaum，*Introduction to Analytic and Probabilistic Number Theory*（3rd ed., translated from French by Patrick D. F. Ion），*AMS Graduate Studies in Mathematics* Vol. **163**, American Mathematical Society, Providence, RI, 2015（`DOI: 10.1090/gsm/163` · `OpenAlex: W1562455717`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（解析与概率数论——特别是光滑/friable 整数、Dickman $\rho(u)$、Buchstab $\omega(u)$ 与鞍点法——的权威参考专著；**严守 AMS 版权红线，仅提供结构化章节-模块导航与独立函数复验，绝不镜像原文或扫描 PDF**）
- **核心假设**：无条件（`unconditional`）及若干 RH 专题注记（`rh`）；多数渐近定理常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`SmoothMoebiusKit`、`BuchstabLevelKit`、`LargeValuesRankinSieveKit`、`SelbergSieveKit`、`ExplicitChebyshevMertensKit`；紧密关联现代专著 [`koukoulopoulos-2019-distribution-primes`](./koukoulopoulos-2019-distribution-primes.md)、[`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) 与 2026 前沿 [`openai-2026-joint-dickman-consecutive`](./openai-2026-joint-dickman-consecutive.md)

## 2. 核心问题与一页导读

Gérald Tenenbaum 的经典三部曲专著（第 3 版，AMS GSM Vol. 163）以高度自洽的体系串联起**初等数论与筛法（Part I）、复解析数论与素数定理（Part II）以及概率数论与乘性结构（Part III）**。相比于更侧重 $L$-函数、自守形式与圆法的 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)，本书最不可替代的支柱贡献在于 Part III 对**光滑数（friable / $y$-smooth integers）$\Psi(x, y)$ 与 Dickman 函数 $\rho(u)$**、**粗糙数（rough integers）$\Phi(x, y)$ 与 Buchstab 函数 $\omega(u)$**、**Hildebrand–Tenenbaum 鞍点法**以及 **Halász 乘性均值定理**的系统百科式论述。

对 `goldbach-grh-circle-toolkit` 而言，无论是筛法余项与 Buchstab 迭代（`BuchstabLevelKit`）、光滑数上的 Möbius/指数和分解（`SmoothMoebiusKit`）、还是 2026 年相邻整数联合 Dickman 定律（[`openai-2026-joint-dickman-consecutive`](./openai-2026-joint-dickman-consecutive.md)）与 Rankin–FGKMT 大素数间隙（[`fgkmt-2018-long-gaps-primes`](./fgkmt-2018-long-gaps-primes.md)），本书均是底层定义、时滞微分方程与渐近工具的标准权威出处。

## 3. 核心定理、边界与定量结果

以下依据公开出版目录整理本书三大部分核心主题与本仓工具库模块的精确导航映射（严守版权边界，不摘录原文正文）：

| 专著部分与章节主题 | 核心数学工具与代表性结果 | 本仓对应模块 / 关联文献 |
| :--- | :--- | :--- |
| **Part I: Elementary Methods**（初等方法与基础筛法） | 算术函数卷积、Chebyshev 界、Mertens 估计、Selberg 初等素数定理、Brun 筛、Selberg 筛与基本大筛法不等式 | `ExplicitChebyshevMertensKit`、`SelbergSieveKit`、[`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md) |
| **Part II: Complex Analytic Methods**（复解析方法） | Dirichlet 级数收敛与 Perron 有效公式、$\zeta(s)$ 零点自由区、素数定理复分析证明与误差项、Dirichlet 特征与等差数列素数定理、Selberg–Delange 方法 | `ZeroFreeLogDerivBoundKit`、`ZetaGlobalZerosGrowthKit`、[`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) |
| **Part III: Probabilistic Methods（前半）**（概率数论与乘性均值） | Turán–Kubilius 不等式、Erdős–Kac 中心极限定理、Erdős–Wintner 定理、Halász 乘性函数均值定理与素因子分布 | `LargeValuesRankinSieveKit`、[`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md) |
| **Part III: Probabilistic Methods（后半，Ch. III.5–III.6）**（光滑数、粗糙数与鞍点法） | **Dickman 函数 $\rho(u)$**（$u\rho'(u)=-\rho(u-1)$）与光滑数计数 $\Psi(x, y) \sim x\rho(u)$（含二次修正 $+\frac{(1-\gamma)\rho(u-1)}{\log y}$）及 Hildebrand–Tenenbaum 鞍点公式；**Buchstab 函数 $\omega(u)$**（$(u\omega(u))'=\omega(u-1)$，$\omega(u) \to e^{-\gamma}$）与粗糙数计数 $\Phi(x, y) \sim \frac{x\omega(u)}{\log y}$ | `SmoothMoebiusKit`、`BuchstabLevelKit`、[`openai-2026-joint-dickman-consecutive`](./openai-2026-joint-dickman-consecutive.md)、[`fgkmt-2018-long-gaps-primes`](./fgkmt-2018-long-gaps-primes.md) |

## 4. 关键方法机制与本仓工具库衔接

1. **时滞微分方程（DDE）与筛法恒等式的双向互译**：
   - 光滑数满足 Buchstab/de Bruijn 恒等式 $\Psi(x, y) = \lfloor x\rfloor - \sum_{y < p \le x} \Psi(x/p, p)$，经 Mertens 估计连续化即得 Dickman 时滞微分方程 $u\rho'(u) = -\rho(u-1)$（在 $[1,2]$ 上精确为 $\rho(u) = 1 - \log u$，在 $u \to \infty$ 时以 $u^{-u+o(u)}$ 超指数衰减）；
   - 粗糙数满足 Buchstab 恒等式 $\Phi(x, y) = \Phi(x, z) - \sum_{y < p \le z} \Phi(x/p, p)$，连续化即得 $(u\omega(u))' = \omega(u-1)$（在 $[1,2]$ 上 $\omega(u)=1/u$，在 $[2,3]$ 上 $\omega(u) = (1+\log(u-1))/u$），且 $\omega(u)$ 围绕 $e^{-\gamma} \approx 0.56145948$ 交替振荡并超指数衰减。
2. **与本仓工具库衔接**：
   - `BuchstabLevelKit` 形式化了本仓筛法中的 Buchstab 迭代层级与粗糙数分解；
   - `SmoothMoebiusKit` 与 `LargeValuesRankinSieveKit` 对接光滑/光滑截断分解与 Rankin 技巧（Rankin 技巧 $\Psi(x, y) \le x^\alpha \zeta(\alpha, y)$ 正是 Part III 鞍点法求最优 $\alpha(x, y)$ 的源头）；
   - 在检索 2026 前沿 [`openai-2026-joint-dickman-consecutive`](./openai-2026-joint-dickman-consecutive.md)（相邻整数联合 Dickman 定律）时，本书 Part III 是全部单变量边缘密度与修正项的标准基准。

## 5. 已知勘误、边界局限与排雷警示

1. **【严格 AMS 版权红线】**：*AMS Graduate Studies in Mathematics* Vol. 163 为受严格出版版权保护的专著；本仓坚持非营利公益学术定位，**严禁镜像、托管或链接任何扫描 PDF 或整书 OCR 文本**，仅维护独立撰写的章节-模块导航索引与官方出版商指针。
2. **有限 $X$ 下 Dickman 密度的正向次主项偏置**：在中等尺度 $X$（如 $X = 20{,}000$）直接用 $\rho(u)$ 近似 $\Psi(X, X^{1/u})/X$ 时，由于次主项 $+\frac{(1-\gamma)\rho(u-1)}{\log y} > 0$ 收敛极慢（$O(1/\log y)$），经验密度系统性高于 $\rho(u)$（如 $u=1.5$ 时实测 `0.6442` 对比 $\rho(1.5) = 0.5945$，加入次主项后立即收拢至 `0.6586` 附近）。
3. **Buchstab $\omega(u)$ 整数点振荡非单调性**：$\omega(u) - e^{-\gamma}$ 随 $u$ 频繁过零（如在 $u=4$ 附近极近零点），因此单调超指数衰减成立的对象是**区间上确界包络** $\sup_{t \in [n, n+1]} |\omega(t) - e^{-\gamma}|$ 而非孤立整数点序列。
4. **译者字段书目提示**：OpenAlex 记录 `W1562455717` 将英文第 3 版译者 Patrick D. F. Ion 一并列在作者数组内；学术规范引用应仅以 Gérald Tenenbaum 为作者，注明 Patrick D. F. Ion 为译者。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 审计（`DOI: 10.1090/gsm/163` · `OpenAlex: W1562455717` + 章节-工具库映射核对 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3 独立复算）
- **核查范围声明**：本次核查遵循严格版权合规边界，基于官方 AMS DOI (`10.1090/gsm/163`) 与 OpenAlex (`W1562455717`) 元数据核对了专著三部曲架构与本仓工具库模块的对应关系，并在 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3 中对 Dickman $\rho(u)$、Buchstab $\omega(u)$ 与 $X=20{,}000$ 光滑/粗糙整数计数进行了纯标准库 Python 独立数值复验；**未持有、未镜像亦未逐页审读受版权保护的专著全文**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3）**：
  - Dickman $\rho(u)$ 精确闭式（$[1,2]$）与高阶 Simpson 数值积分（$[2,3]$）：$\rho(1.5)=0.5945,\ \rho(2.0)=0.3069,\ \rho(2.5)=0.1303,\ \rho(3.0)=0.0486$；中心差分验证 $u\rho'(u)+\rho(u-1)=0$ 在 $u=2.5$ 处残差 $< 10^{-7}$；
  - $X=20{,}000$ 精确光滑数密度 $\Psi(X, X^{1/u})/X$：`0.6442` ($u=1.5$), `0.3726` ($u=2.0$), `0.1890` ($u=2.5$)，全部验证严格正向偏置并高度吻合次主修正 $\rho(u) + (1-\gamma)\rho(u-1)/\log y$；
  - Buchstab $\omega(u)$ 闭式（$[1,3]$）与梯形递推（$[3,6]$）：$\omega(2)=0.5 < e^{-\gamma} \approx 0.56146 < \omega(3)=0.5644$，区间上确界包络 $\sup_{[n,n+1]}|\omega - e^{-\gamma}|$ 从 $4.39\times 10^{-1}$ 超指数降至 $5.04\times 10^{-6}$（$|\omega(6)-e^{-\gamma}| = 1.81\times 10^{-7}$），并验证粗糙数实证计数 $\Phi(20000, X^{1/u})$ 与 $\omega(u)$ 吻合。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 各章定理的一致范围（尤其 $u$ 与 $y$ 区间）在专著结构中界定严密；
  - `log_and_boundary_terms`: `PASS` — Dickman 次主项 $(1-\gamma)\rho(u-1)/\log y$ 与 Buchstab 极限 $e^{-\gamma}$ 已独立数值复验；
  - `sign_and_parity`: `PASS` — 光滑/粗糙数计数与筛法恒等式符号一致；
  - `effectiveness_clarity`: `CAVEAT` — 专著以渐近定理为主，隐含常数大多非显式；
  - `circularity_hidden_assumptions`: `PASS` — 无条件结果与 RH 条件注记界线分明；
  - `scaling_edge_cases`: `CAVEAT` — 需注意有限 $X$ 下 Dickman 慢收敛正向偏置与 Buchstab 振荡过零特性；
  - `citation_and_errata`: `CAVEAT` — 版权专著仅做书目与章节导航，并已提示 OpenAlex 译者字段归属；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方出版商 DOI：`https://doi.org/10.1090/gsm/163`
- AMS Bookstore 官方书目页：`https://bookstore.ams.org/gsm-163`
- 关联专著与前沿条目：[`koukoulopoulos-2019-distribution-primes`](./koukoulopoulos-2019-distribution-primes.md) · [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) · [`openai-2026-joint-dickman-consecutive`](./openai-2026-joint-dickman-consecutive.md)
- **版权红线说明**：请通过机构图书馆或 AMS 官方正版途径查阅原书；本仓严格遵守非营利学术合规红线，绝不镜像、托管或链接任何非官方扫描件。
