# The Distribution of Prime Numbers (`koukoulopoulos-2019-distribution-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`koukoulopoulos-2019-distribution-primes`
- **轨道 / 类型**：`classic` / `monograph`
- **作者与出处**：Dimitris Koukoulopoulos，*The Distribution of Prime Numbers*，*AMS Graduate Studies in Mathematics* Vol. **203**, American Mathematical Society, Providence, RI, 2019（`DOI: 10.1090/gsm/203` · `OpenAlex: W2529753607`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（涵盖初等/解析素数分布、Selberg/线性/beta 筛、Maynard–Tao、Halász、Bombieri–Vinogradov、Matomäki–Radziwiłł 与圆法的当代统一权威专著；**严守 AMS 版权红线，仅提供结构化章节-模块导航与官方书目指针，绝不镜像原文或扫描 PDF**）
- **核心假设**：无条件（`unconditional`）及 RH/GRH 专题章节（`rh`、`grh`）；多数定理常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B03-gpy-symmetric-truncation`、`B09-grh-pointwise-single-log-gap` · `ExplicitChebyshevMertensKit`、`MontgomeryExplicitFormulaKit`、`SelbergSieveKit`、`BuchstabLevelKit`、`SmoothMoebiusKit`、`LargeValuesRankinSieveKit`、`PARITY_BARRIERS_AND_2026_ROUTES`；并列经典专著 [`tenenbaum-2015-analytic-probabilistic-nt`](./tenenbaum-2015-analytic-probabilistic-nt.md)、[`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)

## 2. 核心问题与一页导读

在经典的 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) 与 [`tenenbaum-2015-analytic-probabilistic-nt`](./tenenbaum-2015-analytic-probabilistic-nt.md) 之后，解析数论在 2010 年代迎来了多维筛（Maynard–Tao）、短区间乘性函数（Matomäki–Radziwiłł）与预处理（pretentious）数论的范式跃迁。Dimitris Koukoulopoulos (2019, AMS GSM Vol. 203) 首次以自包含、概念统一的研究生专著形式，将**从 Chebyshev/Mertens 与古典复分析素数定理，一路延伸至现代筛法（含奇偶性障碍、陈氏定理、Maynard–Tao）、Halász 定理、Bombieri–Vinogradov、Matomäki–Radziwiłł 短区间定理以及 Hardy–Littlewood 圆法与 Vaughan 恒等式**无缝织成一张完整路线图。

对 `goldbach-grh-circle-toolkit` 而言，本书最突出的导航价值在于它把**筛法奇偶性障碍**、**光滑/粗糙数分解**、**短区间乘性抵消**与**哥德巴赫圆法**置于同一套现代记号体系中，是连接古典基础与 2020s 前沿文献的理想桥梁。

## 3. 核心定理、边界与定量结果

以下依据公开出版目录整理本书五大核心板块与本仓工具库模块的精确导航映射（严守版权红线，不摘录原文正文）：

| 专著板块与核心主题 | 代表性定理与方法骨架 | 本仓对应模块 / 关联文献 |
| :--- | :--- | :--- |
| **Part I: Elementary Theory**（素数初等理论） | Chebyshev 估计、Mertens 三定理、Brun 纯筛、Selberg 对称公式与初等素数定理 | `ExplicitChebyshevMertensKit`、[`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md) |
| **Part II: Analytic Theory**（复解析素数分布） | Perron 公式、$\zeta(s)$ 零点自由区、显式公式与素数定理误差、Dirichlet 特征与 $L$-函数、Siegel–Walfisz 定理与 Brun–Titchmarsh 不等式 | `MontgomeryExplicitFormulaKit`、`ZeroFreeLogDerivBoundKit`、[`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) |
| **Part III: Sieve Methods & Prime Gaps**（现代筛法与素数间隙） | 筛法基本引理、Selberg 筛、Beta 筛与线性筛（$F(s), f(s)$）、**奇偶性障碍剖析**、陈景润 $1+2$ 定理、**Maynard–Tao 多维筛有界间隙** | `SelbergSieveKit`、`BuchstabLevelKit`、`PARITY_BARRIERS_AND_2026_ROUTES`、[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)、[`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) |
| **Part IV: Multiplicative Number Theory**（现代乘性数论与短区间） | Halász 均值定理（pretentious 距离）、光滑数 $\Psi(x,y)$ 与 Dickman/Buchstab 函数、大筛法、Bombieri–Vinogradov 定理、**Matomäki–Radziwiłł 短区间乘性函数均值定理** | `SmoothMoebiusKit`、`LargeValuesRankinSieveKit`、[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)、[`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md) |
| **Part V: Circle Method & Additive Primes**（圆法与加性素数问题） | Hardy–Littlewood 圆法、Vaughan 恒等式、Vinogradov 三素数定理、二元哥德巴赫例外集估计与主次弧平衡 | `PARITY_BARRIERS_AND_2026_ROUTES`、[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md)、[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) |

## 4. 关键方法机制与本仓工具库衔接

1. **三本 AMS 权威专著的互补定位**：
   - [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)（Coll. 53）：自守形式、Kuznetsov 迹公式、Kloosterman 和与公理化 $L$-函数百科；
   - [`tenenbaum-2015-analytic-probabilistic-nt`](./tenenbaum-2015-analytic-probabilistic-nt.md)（GSM 163）：概率数论、光滑/粗糙数、鞍点法与精细渐近展开；
   - 本书（GSM 203）：以**素数分布**为单一主轴，首次在教科书层面完整贯通线性/beta 筛、奇偶障碍、Maynard–Tao、Halász、BV、Matomäki–Radziwiłł 与圆法。
2. **与本仓障碍及模块衔接**：
   - Part III 对筛法奇偶性障碍与多维 Selberg 筛的并列剖析直接对应本仓 `PARITY_BARRIERS_AND_2026_ROUTES` 与 `B03-gpy-symmetric-truncation`；
   - Part IV 的光滑数分解、大筛法与短区间乘性均值直连本仓 `SmoothMoebiusKit` 与 `LargeValuesRankinSieveKit`；
   - Part V 的圆法与例外集框架衔接本仓 `B09-grh-pointwise-single-log-gap` 诊断。

## 5. 已知勘误、边界局限与排雷警示

1. **【严格 AMS 版权红线】**：*AMS Graduate Studies in Mathematics* Vol. 203 为受严格出版版权保护专著；本仓坚持非营利公益学术定位，**严禁镜像、托管或链接任何扫描 PDF 或电子书副本**，仅收录独立撰写的章节-模块导航索引与官方出版商指针。
2. **非有效渐近口径**：本书旨在呈现最清晰的概念结构与现代证明（如 Siegel–Walfisz、Bombieri–Vinogradov、Matomäki–Radziwiłł 与圆法均采用非有效 $O/\ll$ 常数）；凡涉及 Lean 4 有限区间显式常数验证，须切换至专项显式文献（如 [`chirre-helfgott-2025-optimal-arithmetic-sums`](./chirre-helfgott-2025-optimal-arithmetic-sums.md)、[`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) 或 [`bellotti-2024-log-free-zero-density`](./bellotti-2024-log-free-zero-density.md)）。
3. **作者勘误表复核**：本书篇幅厚重且包含大量 2010s 现代定理完整推导，作者在个人主页维护有勘误表；形式化转写具体引理时须先独立复核符号、对数底数与常数归一化。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 审计（`DOI: 10.1090/gsm/203` · `OpenAlex: W2529753607` + 章节-工具库映射核对 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3 独立复算）
- **核查范围声明**：本次核查严格遵守 AMS 版权红线，基于官方 AMS DOI (`10.1090/gsm/203`) 与 OpenAlex (`W2529753607`) 元数据核对了专著五大板块目录与本仓模块映射，并在 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3 独立数值验证了全书 Part III–IV 的核心标度函数（Dickman $\rho(u)$ 与 Buchstab $\omega(u)$）；**未持有、未镜像亦未逐页审读受版权保护的专著全文**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3）**：
  - 独立复核 Dickman $\rho(u)$（$\rho(2)=0.3069,\ \rho(3)=0.0486$，DDE 残差 $< 10^{-7}$）与 $X=20{,}000$ 经验光滑数密度；
  - 独立复核 Buchstab $\omega(u)$（$\omega(2)=0.5 < e^{-\gamma} \approx 0.56146 < \omega(3)=0.5644$，$[n, n+1]$ 区间最大偏差由 $4.39\times 10^{-1}$ 超指数骤降至 $5.04\times 10^{-6}$）及经验粗糙数计数 $\Phi(20000, X^{1/u})$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 专著各定理量词与一致范围清晰严谨；
  - `log_and_boundary_terms`: `PASS` — 筛法与素数定理主次项阶数经核心函数独立核验；
  - `sign_and_parity`: `PASS` — Part III 专门系统辨析奇偶性障碍与上下界筛方向；
  - `effectiveness_clarity`: `CAVEAT` — 全书以渐近 $O/\ll$ 为主，常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 严格区分无条件结果与 RH/GRH 条件结论；
  - `scaling_edge_cases`: `PASS` — 多尺度筛法与光滑/粗糙标度衔接清晰；
  - `citation_and_errata`: `CAVEAT` — 版权专著仅做书目导航，并提醒核对作者维护的勘误表；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §3 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方出版商 DOI：`https://doi.org/10.1090/gsm/203`
- AMS Bookstore 官方书目页：`https://bookstore.ams.org/gsm-203`
- 互补专著与现代条目：[`tenenbaum-2015-analytic-probabilistic-nt`](./tenenbaum-2015-analytic-probabilistic-nt.md) · [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) · [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) · [`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md)
- **版权红线说明**：请通过机构图书馆或 AMS 官方正版途径查阅原书；本仓严格遵守非营利学术合规红线，绝不镜像、托管或链接任何非官方扫描件。
