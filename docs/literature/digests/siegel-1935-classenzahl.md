# Über die Classenzahl quadratischer Zahlkörper (`siegel-1935-classenzahl`)

## 1. 元信息与适用定位

- **规范 ID**：`siegel-1935-classenzahl`
- **轨道 / 类型**：`classic` / `journal_paper`（德文）
- **作者与出处**：Carl Ludwig Siegel，*Acta Arithmetica* 1(1) (1935), 83–86（`DOI: 10.4064/aa-1-1-83-86` · `Zbl 61.0170.02` · `EuDML 205054`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（4 页传世杰作，无条件解决 Gauss 虚二次域类数增长下界并确立实例外零点界；核心警示是常数 $c(\varepsilon)$ **严格非有效**，一切显式化工程须以有限 GRH、Tatuzawa 定理或实轴正性引理替代）
- **核心假设**：无条件（`unconditional`），常数**严格非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`DirichletSeriesAbelTailKit`](../../../lean/GoldbachCircleToolkit/DirichletSeriesAbelTailKit.lean)、[`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

对于复本原 Dirichlet 特征 $\chi \bmod q$，de la Vallée Poussin 与 Landau 的经典论证可给出完全有效的无零点区 $1 - c/\log(q(|t|+2))$；但对于**实本原特征**（二次特征 $\chi_d$），上述方法无法排除单个靠近 $1$ 的实零点（所谓 Landau–Siegel 零点 $\beta$），对应的困难在代数数论中表现为虚二次域 $\mathbb{Q}(\sqrt{d})$ 类数 $h(d)$ 的下界估计（经 Dirichlet 类数公式 $L(1, \chi_d) = \frac{2\pi h(d)}{w(d)\sqrt{|d|}}$ 等价关联）。继 Hecke（GRH 下）、Deuring (1933)、Mordell (1934) 与 Heilbronn (1934) 之后，Siegel 在短短 4 页论文中构造双二次域 Dedekind $\zeta$-函数 $F(s) = \zeta(s)L(s,\chi_1)L(s,\chi_2)L(s,\chi_1\chi_2)$，无条件证明了对任意 $\varepsilon > 0$ 存在 $c(\varepsilon) > 0$ 使 $L(1, \chi) > c(\varepsilon) q^{-\varepsilon}$，彻底定性解决 $h(-d) \gg_\varepsilon d^{1/2-\varepsilon}$；然而其证明按是否存在破坏 GRH 的实零点作**非构造排中律分叉**，成为整个解析数论中「非有效常数」的总源头。

## 3. 可复用定理与引理清单

1. **Siegel 定理（$L(1, \chi)$ 幂次下界）**：对任意 $\varepsilon > 0$，存在仅依赖于 $\varepsilon$ 的（**非有效**）正常数 $c(\varepsilon) > 0$，使得对一切模 $q \ge 1$ 的实本原 Dirichlet 特征 $\chi$，均有
   $$L(1, \chi) > c(\varepsilon)\, q^{-\varepsilon}.$$
2. **类数增长与例外实零点推论**：
   - 对虚二次基本判别式 $d < 0$，由 Dirichlet 类数公式 $L(1, \chi_d) = \frac{2\pi h(d)}{w(d)\sqrt{|d|}}$（$w(-3)=6, w(-4)=4, w(d)=2$ 对 $d < -4$）立得 $h(d) \gg_\varepsilon |d|^{1/2-\varepsilon}$；
   - 结合 $|L'(\sigma, \chi)| \ll (\log q)^2$（$\sigma \in [1 - \frac{1}{\log q}, 1]$）的均值定理，立得实本原 $L(s, \chi)$ 的任何实零点满足 $\beta < 1 - c'(\varepsilon)\, q^{-\varepsilon}$。
3. **有效替代路线（面向 Lean 4 显式形式化）**：
   - **Tatuzawa (1951)**：对给定 $0 < \varepsilon < 1/11.2$，给出**完全有效**常数使 $L(1, \chi) > 0.655\,\varepsilon\, q^{-\varepsilon}$ 对**至多一个例外模**以外的一切实本原特征成立；
   - **本仓纯 Mathlib 实轴非零化**：[`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean) 通过非负部分和准则与四移位配对，零公理证明了导子 $d \in \{4, 7, 8, 16\}$ 的全部实本原特征在 $(0, \infty)$ 上严格无实零点（`no_real_zero_for_real_primitive_mod_4_7_8_16`）；
   - **大规模显式零点验证**：见 [`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md)（Platt $q \le 10^5$）、[`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) 与 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)。

## 4. 核心证明思路与形式化切入点

1. **Estermann (1948) 简化双分支构造**：固定 $\varepsilon \in (0, 1/2)$，按如下排中律分两种情形：
   - **情形 A（不存在实零点反例）**：若一切实本原 $L$-函数在 $(1 - \varepsilon/2, 1)$ 上均无实零点，则通过标准对数导数/凸性（或双二次辅助函数 $F(s) = \zeta(s)L(s,\chi_1)L(s,\chi_2)L(s,\chi_1\chi_2)$ 在 $s = 1 - \varepsilon/2$ 处非负）可直接得出有效下界 $L(1, \chi) \gg_\varepsilon q^{-\varepsilon}$；
   - **情形 B（存在至少一个反例 $(\chi_1, \beta_1)$）**：取定某个实本原特征 $\chi_1 \bmod q_1$ 及其位于 $(1 - \varepsilon/2, 1)$ 的实零点 $\beta_1$。对任意 $\chi_2 \neq \chi_1$，辅助函数 $F(s) = \zeta(s)L(s,\chi_1)L(s,\chi_2)L(s,\chi_1\chi_2)$ 的 Dirichlet 系数全非负且 $F(\beta_1) = 0$，利用 $s=1$ 留数 $\lambda = L(1,\chi_1)L(1,\chi_2)L(1,\chi_1\chi_2)$ 与 $s = \beta_1$ 处解析展开迫使 $\lambda \gg (q_1 q_2)^{-(1-\beta_1)} \dots$，从而导出 $L(1, \chi_2) > c(q_1, \beta_1)\, q_2^{-\varepsilon}$。
2. **为何严格非有效**：在情形 B 中，常数 $c(\varepsilon)$ 显式依赖于那个**假想存在但从未被找到**的反例 $(q_1, \beta_1)$！由于迄今既未证明 GRH 又未找到任何反例，$c(\varepsilon)$ 无法写成算法可计算数值。

## 5. 已知勘误、边界局限与排雷警示

- **⛔ 显式化工程的绝对红线**：严禁在需要具体常数或起点 $N_0$ 的 Lean 4 证明中引用 Siegel 定理或依赖它的 Siegel–Walfisz / Bombieri–Vinogradov 常数！所有可计算显式界（如 [`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md)、[`ramare-rumely-1996-primes-ap`](./ramare-rumely-1996-primes-ap.md)、[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)）均须显式排除低导子实零点（有限 GRH）并对大导子单独隔离可能的单个例外零点。
- **有效类数界进展**：Goldfeld (1976) 与 Gross–Zagier (1983) 结合椭圆曲线秩 $\ge 3$ 仅将有效下界推进至 $h(-d) \gg_\varepsilon (\log |d|)^{1-\varepsilon}$（对数级而非 Siegel 的幂次级 $|d|^{1/2-\varepsilon}$）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.4064/aa-1-1-83-86` · `Zbl 61.0170.02` · `EuDML 205054` + 纸笔核查 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §2 双向独立实测）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、纸笔核查 Siegel–Estermann 非构造分叉逻辑与本仓 `DirichletLRealNonvanishingKit.lean` 实轴非零化声明，并在 Python stdlib 中对 11 个虚二次基本判别式（含全部 9 个 Heegner 判别式及 $h=2, 3$ 样本）用两条完全独立路径（有限特征加权和类数公式 vs $M=100{,}000$ 截断 Dirichlet 级数加严格 Abel 求和尾界 $2B/(M+1)$）完成断言校验；**未**下载或 OCR 1935 年德文原 PDF。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对全部实本原特征与任意 $\varepsilon > 0$ 一致成立；
  - `log_and_boundary_terms`: `PASS` — 类数公式中单位根个数 $w(-3)=6, w(-4)=4, w(d)=2$ 边界精确；
  - `sign_and_parity`: `PASS` — 虚二次特征 $\chi_d(-1) = -1$ 奇特征符号与双二次系数非负性全部严格；
  - `effectiveness_clarity`: `CAVEAT` — **常数 $c(\varepsilon)$ 严格非有效**（核心排雷标签 `constants_effective: false`）；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件（排中律经典逻辑）；
  - `scaling_edge_cases`: `PASS` — 小判别式与大判别式渐近行为清晰；
  - `citation_and_errata`: `PASS` — 4 页原文及 Estermann (1948) 简化版均无数学勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §2 对 11 个基本判别式（验证 Kronecker 符号正交性、奇性与乘性）双向独立复算全部满足 $|S_{10^5} - L_{\text{formula}}| \le 2B/(10^5+1)$：
    - $d=-3\,(w=6,h=1)$：$L(1,\chi_{-3}) = 0.60459979$（误差 `6.67e-06 <= 2.00e-05`）；
    - $d=-4\,(w=4,h=1)$：$L(1,\chi_{-4}) = 0.78539816 = \pi/4$（误差 `5.00e-06 <= 2.00e-05`）；
    - $d=-7,-8,-11,-19,-43,-67$（均 $h=1$）：$L(1,\chi_d)$ 分别为 `1.18741041`, `1.11072073`, `0.94722583`, `0.72073078`, `0.47908839`, `0.38380663`；
    - $d=-15\,(h=2)$：`1.62231147`；$d=-23\,(h=3)$：`1.96520205`；
    - **Heegner 极值 $d=-163\,(w=2,h=1)$**：$L(1,\chi_{-163}) = \pi/\sqrt{163} = 0.2460685276$（截断和 `0.24608853`，误差 `2.00e-05 <= 1.80e-04`），直观展示极小 $L(1, \chi)$ 现象。

## 7. L3 正文与源码获取指引

- EuDML / 波兰数学数字图书馆开放获取：`https://eudml.org/doc/205054`
- 官方 DOI：`https://doi.org/10.4064/aa-1-1-83-86` · zbMATH：`https://zbmath.org/61.0170.02`
- 关联后续与显式替代：[`walfisz-1936-additive-zahlentheorie`](./walfisz-1936-additive-zahlentheorie.md)、[`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md)、[`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md)（Ch. 11）。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原始 PDF。
