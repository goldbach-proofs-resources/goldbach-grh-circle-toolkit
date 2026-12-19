# On the least prime in an arithmetic progression. I: The basic theorem (`linnik-1944-least-prime-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`linnik-1944-least-prime-ap`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Yuri V. Linnik，*Matematicheskii Sbornik (N.S.)* 15(57), No. 2 (1944), 139–178（配套 Part II: *The Deuring–Heilbronn phenomenon*，同卷 pp. 347–368 · [`Zbl 0063.03584`](https://zbmath.org/0063.03584) · `MR0012111`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（解析数论史上首次**完全有效地**越过 Siegel 零点障碍确立多项式级最小素数界 $p(q, a) \le c q^L$；注意事项为 1944 原文未算出显式数值 $L$，且必须与同卷 Part II 联用）
- **核心假设**：无条件（`unconditional`），全部常数**原则上完全有效**（`constants_effective: true`——与非有效的 Siegel–Walfisz 形成鲜明对照）
- **关联本仓障碍与模块**：[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)

## 2. 核心问题与一页导读

对任意模数 $q \ge 1$ 与互素剩余类 $(a, q) = 1$，记 $p(q, a)$ 为等差数列 $\{a + kq : k \ge 0\}$ 中的最小素数。若直接调用 Siegel–Walfisz 定理，只能得到极弱的指数级界 $p(q, a) \ll \exp(q^\varepsilon)$，且由于无法排除接近 $1$ 的实 Siegel 零点 $\beta_1$，其隐含常数**严格非有效**。Linnik (1944) 在两篇姊妹论文中完成了震惊学界的反转：即使存在异常接近 $1$ 的 Siegel 零点 $\beta_1 = 1 - \eta/\log q$，它不仅不会毁掉多项式界，反而会通过 **Deuring–Heilbronn 排斥现象**把所有其他 Dirichlet $L$-函数的零点强行推离直线 $\operatorname{Re}(s) = 1$！配以 Part I 的**无对数零点密度定理**（log-free zero-density estimate），Linnik 一举证明了存在**有效**绝对常数 $c, L > 0$ 使得 $p(q, a) \le c q^L$，这一「双支柱」范式后来直接驱动了 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 与 [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md) 等哥德巴赫例外集突破。

## 3. 可复用定理与引理清单

- **Linnik 主定理（Effective Least Prime in AP）**：存在可计算的有效绝对常数 $c > 0$ 与 $L > 0$，使得对一切正整数 $q \ge 1$ 及一切 $(a, q) = 1$，
  $$p(q, a) \le c\, q^L.$$
- **支柱 1 · 无对数零点密度定理（Part I）**：对 $\sigma = 1 - \lambda / \log q$（$\lambda \ge 1$）与 $T \ge 1$，记 $N(\sigma, T; q) = \sum_{\chi \bmod q} N(\sigma, T, \chi)$ 为模 $q$ 全体 Dirichlet $L$-函数在矩形 $[\sigma, 1] \times [-T, T]$ 内的零点总数，则存在绝对常数 $C_1, C_2 > 0$ 使得
  $$N(\sigma, T; q) \le C_1 (q T)^{C_2 (1 - \sigma)}$$
  （关键在于右侧**不含 $(\log q)^A$ 因子**，使 $x = q^L$ 处所有非异常零点之和 $\sum_\rho x^{\beta - 1}$ 成为绝对收敛几何级数！）。
- **支柱 2 · Deuring–Heilbronn 异常零点排斥（Part II）**：若存在实原特征 $\chi_1$（模 $q_1 \mid q$）使 $L(s, \chi_1)$ 具有实零点 $\beta_1 = 1 - \frac{\eta}{\log q}$（$0 < \eta < c_0$），则模 $q$ 全体特征（含 $\chi_1$ 自身）的所有其余零点 $\rho = \beta + i\gamma$ 均满足更宽的零点自由区：
  $$1 - \beta \;\ge\; \frac{c_3}{\log\bigl(q(|\gamma| + 2)\bigr)} \log\!\left(\frac{c_4}{\eta}\right).$$
  随着 $\eta \to 0^+$，排斥宽度 $\log(1/\eta)$ 趋于 $+\infty$，恰好精确抵消主项 $1 - \chi_1(a) x^{\beta_1 - 1} \asymp \eta L$ 的退化！
- **林尼克常数 $L$ 的历史演进梯队**：
  - Pan 潘承洞 (1957)：$L \le 5448$（首个显式数值界）$\to$ Chen 陈景润 (1965)：$L \le 777$ $\to$ Jutila (1977)：$L \le 80$ $\to$ Heath-Brown (1992)：$L \le 5.5$ $\to$ Xylouris (2009)：$L \le 5.18$ $\to$ Xylouris (2011)：**$L \le 5$**（当前无条件纪录）；
  - GRH 条件下：$p(q, a) \ll (\varphi(q) \log q)^2$（即 $L = 2 + \varepsilon$）；Heath-Brown 猜想 $p(q, a) \ll q (\log q)^2$。

## 4. 核心证明思路与形式化切入点

1. **为什么 Siegel 零点不破坏有效性**：
   - 将光滑加权素数和 $\sum_{n \equiv a \pmod q} \Lambda(n) w(n/x)$ 通过显式公式展开为 $\frac{x}{\varphi(q)}\bigl(1 - \chi_1(a) x^{\beta_1 - 1} - \sum_{\rho \ne \beta_1} \dots\bigr)$；
   - 若无 Siegel 零点（$\eta \ge c_0$），经典零点自由区加无对数零点密度直接把 $\sum_{\rho} x^{\beta - 1}$ 压至 $< 1/2$；
   - 若存在 Siegel 零点（$\eta$ 极小），即使在最坏情形 $\chi_1(a) = +1$ 下主项收缩为 $1 - x^{-\eta/\log q} \approx \eta L$，Deuring–Heilbronn 排斥仍让其余全部零点带上一个额外的因子 $\eta^{c_3 L} \ll \eta$（只要 $c_3 L > 1$），从而依然被主项严格压制——**整个论证完全无需估计 $\eta$ 的下界**，彻底规避了 Siegel 定理的非有效性！
2. **与本仓 Lean 4 模块的精确接口**：
   - [`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean) 已形式化实轴非零（无 Siegel 零点）判据与小导子 $d \in \{4, 7, 8, 16\}$ 的完整实轴无零点定理（`no_real_zero_for_real_primitive_mod_4_7_8_16`）；
   - [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) 与 [`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean) 提供了右半平面解析延拓与零点密度框架；
   - 而在二元哥德巴赫例外集方面，[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 与 [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)（Theorem B：存在 Siegel 零点反而压低至 $E(X) < X^{3/5+\varepsilon}$！）正是 Linnik 双支柱思想在加法素数论中的直接延续。

## 5. 已知勘误、边界局限与排雷警示

- **Part I 与 Part II 的配套依赖**：单纯阅读 Part I（pp. 139–178）无法单独闭合异常零点情形，必须结合同卷 Part II（pp. 347–368）的 Deuring–Heilbronn 定理；现代系统参考见 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) Chapter 18。
- **区分「有效存在性」与「已算显式常数」**：Linnik (1944) 的核心历史功绩是确立 $c, L$ 的**可计算有效性**（`constants_effective: true`），但并未计算 $L$ 的数值；需要具体可用数值时须引用 Heath-Brown (1992, $L = 5.5$) 或 Xylouris (2011, $L = 5$)。
- **版权红线**：本仓严格恪守非营利学术导航定位，不镜像 *Matematicheskii Sbornik* 原文 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`Zbl 0063.03584` + `MR0012111` + *Iwaniec–Kowalski* Ch. 18 对照 + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §3）
- **核查范围声明**：本次核查基于 `Zbl 0063.03584` / `MR0012111` 书目信息、现代标准教材（Iwaniec–Kowalski Ch. 18）对双支柱证明逻辑的核对，以及 Python `verify_batch_6a.py` 对全体模数 $3 \le q \le 50$ 共 $772$ 个既约剩余类最小素数 $p(q, a)$ 的全枚举实测，未对 1944 年俄/英文原刊扫描件执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 3]`）**：
  - **全量小模最小素数实测（$3 \le q \le 50$）**：穷举全部 $\sum_{q=3}^{50} \varphi(q) = 772$ 个既约剩余类，无一例外满足 $p(q, a) \le q^2$（远强于无条件 Linnik 界 $q^5$）；
  - **极值样本定位**：在 $3 \le q \le 50$ 范围内，比值 $p(q, a)/q^2$ 最大值恰为 $7/9 = 0.777778$，取于 $(q=3, a=1, p=7)$；对数指数比 $\log p(q, a)/\log q$ 最大值恰为 $\log(19)/\log(5) = 1.829483$，取于 $(q=5, a=4, p=19)$；
  - **常数梯队与排斥单调性验证**：精确有理断言验证 Linnik 指数梯队 $5448 > 777 > 80 > 11/2 > 5.18 > 5 > 2$ 严格递减，以及 Deuring–Heilbronn 排斥因子 $\log(1/\eta)$ 随 $\eta \in \{10^{-1}, 10^{-2}, 10^{-4}, 10^{-8}\}$ 严格递增。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对全部 $q \ge 1$ 及全部 $(a, q) = 1$ 一致成立；
  - `log_and_boundary_terms`: `PASS` — 无对数零点密度去掉了 $(\log q)^A$ 因子，恰使 $x = q^L$ 处零点和绝对收敛；
  - `sign_and_parity`: `PASS` — 异常实零点 $\chi_1(a) = \pm 1$ 两种符号情形均严格受控；
  - `effectiveness_clarity`: `PASS` — 明确且成功地绕开 Siegel 非有效性，全部常数原则上有效；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件，不依赖 GRH 或无 Siegel 零点假设；
  - `scaling_edge_cases`: `PASS` — 已核实小模极值 $(q=3, a=1)$ 与 $(q=5, a=4)$ 边界；
  - `citation_and_errata`: `CAVEAT` — 须显式提示同卷 Part II（pp. 347–368）为完整闭合所必需；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §3 完成全量 $772$ 个既约类实测断言。

## 7. L3 正文与源码获取指引

- 官方书目索引：zbMATH `https://zbmath.org/0063.03584` · MathSciNet `https://mathscinet.ams.org/mathscinet-getitem?mr=0012111`
- 现代精读替代本：H. Iwaniec & E. Kowalski, *Analytic Number Theory* (2004), Chapter 18（[`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)）。
- 版权提示：请通过机构图书馆或正版渠道查阅原文，本仓仅提供非营利学术导航。
