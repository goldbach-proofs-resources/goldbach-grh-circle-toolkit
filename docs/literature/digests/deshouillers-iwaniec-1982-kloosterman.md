# Kloosterman sums and Fourier coefficients of cusp forms (`deshouillers-iwaniec-1982-kloosterman`)

## 1. 元信息与适用定位

- **规范 ID**：`deshouillers-iwaniec-1982-kloosterman`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Jean-Marc Deshouillers, Henryk Iwaniec，*Inventiones Mathematicae* 70(2) (1982), 219–288（`DOI: 10.1007/bf01390728` · `Zbl 0502.10021` · `EuDML 142975`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代自守谱理论与 Kloosterman 和相消的 70 页里程碑圣经；**特别记录本仓 PR #519 的机器核查勘误**：印刷版 p. 257 的系数 1 零频界 $|S_{\mathfrak{a}\mathfrak{a}}(0, m_1 - m_2; c)| \le (m_1 - m_2, c)$ 已由本仓 [`DIZeroFrequencyPrintRefuteKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean) 正式证伪，并由 [`DIZeroFrequencyKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyKit.lean) 修正为 $\le 2^{\omega(\gcd(w, q/w))} (n, c_K)$）
- **核心假设**：无条件（`unconditional`，含例外特征值 $\lambda_j < 1/4$ 处理；亦含 Selberg 特征值猜想条件分支），主定理常数**非有效**（`constants_effective: false`，但本仓 [`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean) 对式 `(5.1)` 给出显式常数 $6e\sqrt{\pi} + 8e\pi$）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)、[`B05-pan-double-moebius-region-Q`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)、[`DICuspKloostermanKit`](../../../lean/GoldbachCircleToolkit/DICuspKloostermanKit.lean)、[`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean)、[`DIProposition3Kit`](../../../lean/GoldbachCircleToolkit/DIProposition3Kit.lean)、[`DIZeroFrequencyKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyKit.lean)、[`DIZeroFrequencyPrintRefuteKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean)、[`KuznetsovBesselTransformsKit`](../../../lean/GoldbachCircleToolkit/KuznetsovBesselTransformsKit.lean)、[`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)

## 2. 核心问题与一页导读

Weil 逐点界 $|S(m, n; c)| \le \tau(c)(m, n, c)^{1/2} c^{1/2}$ 对单个 Kloosterman 和已是最优，但 Linnik 与 Selberg 预言在模数 $c$（以及参数 $m, n$）上求和时，Kloosterman 和应存在远超逐点平方根界的大规模符号相消。Deshouillers 与 Iwaniec 在这篇长达 70 页的传世巨著中，将 Kuznetsov 迹公式从全模群 $\mathrm{SL}_2(\mathbb{Z})$ 全面推广至同余子群 $\Gamma_0(q)$ 的任意尖点对 $(\mathfrak{a}, \mathfrak{b})$，建立了 Maass 尖点形式、全纯尖点形式与 Eisenstein 级数 Fourier 系数的**谱大筛不等式（Theorem 2）**，从而对多重平滑/双线性 Kloosterman 和（Theorems 1–12 及 Proposition 3）获得超越 Weil 界的强力相消。该文是 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)、[`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 及全部现代超 $1/2$ 素数等差数列分布理论的谱核心引擎。

## 3. 可复用定理与引理清单

1. **$\Gamma_0(q)$ 任意尖点对 Kuznetsov 迹公式（§1, eqs. (1.21)–(1.23)）**：通过三种 Bessel 积分变换（$J_\nu$、$(J_{2ir}-J_{-2ir})/(2i\sinh \pi r)$ 与 $K_{2ir}$），将几何侧尖点 Kloosterman 和 $\sum_c c^{-1} S_{\mathfrak{a}\mathfrak{b}}(m, n; c) \varphi(4\pi\sqrt{mn}/c)$ 精确对应于谱侧（全纯尖点形式 + Maass 尖点形式 + 连续谱 Eisenstein 级数）。
2. **Theorem 2（谱大筛不等式）**：对模群 $\Gamma_0(q)$ 尖点 $\mathfrak{a}$（宽度 $1/\mu(\mathfrak{a})$）、谱高度 $K \ge 1$ 及任意复序列 $\{a_n\}_{N < n \le 2N}$，控制 Maass / 全纯 / 连续谱 Fourier 系数线性型二次能量于 $(K^2 + \mu(\mathfrak{a}) N^{1+\varepsilon}) \|a\|_2^2$ 内。
3. **Proposition 3（p. 229, eqs. (1.25)–(1.27)）与 eq. (5.1) 混合大筛**：对 $B_{\mathfrak{a}}(\theta, c, N) = \sum_{N < m, n \le 2N} b_m \overline{b_n} S_{\mathfrak{a}\mathfrak{a}}(m, n; c)\, e(2\theta\sqrt{mn}/c)$ 断言三项估计：
   - `(1.25)`：$|B_{\mathfrak{a}}| \ll \tau(c)^2 c^{1/2} N \|b_N\|_2^2$；
   - `(1.26)`：$|B_{\mathfrak{a}}| \ll (c + N + \sqrt{\theta c N}) \|b_N\|_2^2$（本仓 [`DICuspKloostermanKit`](../../../lean/GoldbachCircleToolkit/DICuspKloostermanKit.lean) 已正式证明！）；
   - `(1.27)`：对 $\theta < 2, c < N$，$|B_{\mathfrak{a}}| \ll_\varepsilon \theta^{-1/2} c^{1/2+\varepsilon} N^{1/2+\varepsilon} \|b_N\|_2^2$（其 p. 255 输入 eq. `(5.1)` 已由 [`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean) 以显式常数 $6e\sqrt{\pi} + 8e\pi \approx 97.226048$ 证明，但 p. 257 的零频中间步含真实勘误，详见第 5 节！）。
4. **Theorems 1–12（多重 Kloosterman 和与算术级数相消）**：给出 $\sum_{c} \sum_{m, n} a_m b_n S_{\mathfrak{a}\mathfrak{b}}(m, \pm n; c) \cdots$ 的多变量谱相消界，直接服务于 BFI (1986) 色散分析。

## 4. 核心证明思路与形式化切入点

1. **本仓 9 模块形式化版图（详见 [`docs/research/BESSEL_KUZNETSOV_DI.md`](../../research/BESSEL_KUZNETSOV_DI.md)）**：
   - **Bessel 与变换核层**：`BesselJ*` / `BesselK*` / [`KuznetsovBesselTransformsKit`](../../../lean/GoldbachCircleToolkit/KuznetsovBesselTransformsKit.lean)（完整形式化 `(1.21)–(1.23)` 变换、奇偶性与 `KuznetsovJDecayAllRKit` 谱衰减）；
   - **尖点 Kloosterman 与零频修正层**：[`DICuspKloostermanKit`](../../../lean/GoldbachCircleToolkit/DICuspKloostermanKit.lean)（`(2.14)–(2.16)` 允许剩余类、CRT 局部分解、`(1.26)` 证明）、[`DIZeroFrequencyKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyKit.lean)（修正后的零频界 $\le 2^{\omega(\gcd(w, q/w))} (n, c_K)$）与 [`DIZeroFrequencyPrintRefuteKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean)（p. 257 原印刷行机器证伪）；
   - **混合大筛与 Proposition 3 归约层**：[`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean)（eq. `(5.1)` 显式常数 `6e√π + 8eπ` 证明）与 [`DIProposition3Kit`](../../../lean/GoldbachCircleToolkit/DIProposition3Kit.lean) / [`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean) / [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)。
2. **明确尚未形式化的边界**：完整 Kuznetsov 迹公式恒等式本身、`(1.25)` 的非 `gcdWQ` 局部 Weil 界输入，以及 `(1.27)` 的振荡积分与 Poisson 求和收尾在 Lean 中仍待完成。

## 5. 已知勘误、边界局限与排雷警示

- **⛔ 重大机器核查勘误：印刷版 p. 257 系数 1 零频界为假（`DIZeroFrequencyPrintRefuteKit`, PR #519）**：
  - 原文印刷版 p. 257（$u = A$ 情形）在证明 `(1.27)` 过程中写下系数 $1$ 不等式：
    $$\left|\sum_{\delta_1} e\!\left(\frac{(m_1 - m_2)\delta_1}{c}\right)\right| = |S_{\mathfrak{a}\mathfrak{a}}(0, m_1 - m_2; c)| \leqq (m_1 - m_2, c).$$
    同页清晰区分了精确常数 `≦` 与带隐含常数的 `≪`，因此该行确属**系数 1 断言**。
  - **显式反例见证**（由 [`DIZeroFrequencyPrintRefuteKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean) 在 Lean 4 内核中对一切选择器 `A` 证明 `exists_printed_zero_frequency_bound_false`）：取 $\Gamma_0(49)$ 的尖点 $\mathfrak{a} = 1/7$（$q = 49,\, w = 7,\, u = 1,\, \gamma = 7$，由矩阵 $M = \bigl(\begin{smallmatrix} 1 & 0 \\ 49 & 1 \end{smallmatrix}\bigr) \in \Gamma_0(49)$ 经 `(2.12)` 导出，Kloosterman 模长 $c_K = \gamma q / (w, q/w) = 49$）。`(2.15)` 允许剩余类集 `deltaSet` 恰为 $[0, 49)$ 中全部 $14$ 个满足 $\delta \equiv \pm 1 \pmod 7$ 的剩余类；在频差 $n = m_1 - m_2 = 7$ 处，精确指数和等于
    $$\sum_{\delta \in \Delta} e\!\left(\frac{7\delta}{49}\right) = 7\bigl(e(1/7) + e(-1/7)\bigr) = 14\cos\!\left(\frac{2\pi}{7}\right) \approx 8.72885723 > 7 = (7, 49)!$$
  - **严格修复与影响评估**：本仓 [`DIZeroFrequencyKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyKit.lean)（`norm_cuspKloostermanSum_zero_le`）已无条件证明正确的零频上界
    $$|S_{\mathfrak{a}\mathfrak{a}}(0, n; c_K)| \le 2^{\omega(\gcd(w, q/w))}\,(n, c_K),$$
    在该见证处给出 $2^1 \cdot 7 = 14 \ge 8.728857$。由于额外因子 $2^{\omega(\gcd(w, q/w))} \le \tau(c_K) \ll_\varepsilon c_K^\varepsilon$ 可被吸收进 `(1.27)` 的 $c^{1/2+\varepsilon}$ 因子，**Proposition 3 `(1.27)` 最终渐近结论本身不受致命破坏**，但任何形式化或显式常数推导严禁照抄 p. 257 的系数 1 中间界！
- **例外特征值与二元哥猜壁垒（`B13` / `B05`）**：若无 Selberg 特征值猜想，$\lambda_j < 1/4$ 会带来损失（现代用 Kim–Sarnak $7/64$）；且在二元哥猜中移位 $a = N$ 随模增长，仍撞上 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1007/bf01390728` · `Zbl 0502.10021` · `EuDML 142975` + 本地审阅 `DIZeroFrequencyPrintRefuteKit.lean` / `DIZeroFrequencyKit.lean` / `DICuspKloostermanKit.lean` / `BESSEL_KUZNETSOV_DI.md` + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §9 独立复算）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、直接审阅本仓 `DIZeroFrequencyPrintRefuteKit.lean`、`DIZeroFrequencyKit.lean`、`DICuspKloostermanKit.lean` 与 `docs/research/BESSEL_KUZNETSOV_DI.md` 源码，并在 Python stdlib 中严格按照 `deltaAdmissible` 三条同余定义独立重建反例见证并复算精确复和与显式常数；**未**下载或 OCR 70 页印刷原 PDF 逐定理重审 Theorems 1–12，亦未本地重新编译 Lean 工程。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 尖点宽度、双陪集模长 $c_K = \gamma q / (w, q/w)$ 与谱参数量词体系严谨；
  - `log_and_boundary_terms`: `PASS` — Bessel 变换核端点与谱截断清晰；
  - `sign_and_parity`: `PASS` — 奇偶权与反例实部 $14\cos(2\pi/7) > 0$ 符号全部核实；
  - `effectiveness_clarity`: `CAVEAT` — 原文主定理均为 $\ll_\varepsilon$ 非显式渐近（仅本仓 `DIHybridLargeSieveKit` 对 `(5.1)` 给出显式常数 `97.226048`）；
  - `circularity_hidden_assumptions`: `PASS` — 无条件结果与 Selberg 特征值猜想条件结果清晰分离；
  - `scaling_edge_cases`: `CAVEAT` — 尖点处 $\gcd(w, q/w) > 1$（非平凡尖点宽度重合）恰是触发 p. 257 勘误的边界情形；
  - `citation_and_errata`: `CAVEAT` — **已机器证伪并独立复算 p. 257 系数 1 零频界勘误**（详见第 5 节）；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §9 独立实测输出：
    - 矩阵 `(1, 0; 49, 1)` $\in \Gamma_0(49)$ 经 `(2.12)` 精确导出 $(\alpha, \beta, \gamma, \delta_0) = (1, 0, 7, 1)$，满足 $\alpha\delta_0 - \beta\gamma w = u^2 = 1$ 及 $c_K = 49$；
    - 由 `deltaAdmissible` 三条件直接筛出全部 $14$ 个允许类 `{1, 6, 8, 13, 15, 20, 22, 27, 29, 34, 36, 41, 43, 48}`；
    - 精确复和 $S = \sum_{\delta \in \Delta} e^{2\pi i \cdot 7\delta / 49} = 8.72885723 - 7.44\times 10^{-15} i$，与解析值 $14\cos(2\pi/7) = 8.72885723$ 吻合至 $< 10^{-12}$；
    - 严格满足 **`8.728857 > 7 = gcd(7, 49)`**（证伪印刷版 p. 257）且 **`<= 14 = 2^1 * gcd(7, 49)`**（印证 `DIZeroFrequencyKit` 修正界）；
    - 复算 `DIHybridLargeSieveKit` 显式常数：$6e\sqrt{\pi} + 8e\pi = 97.226048$。

## 7. L3 正文与源码获取指引

- EuDML / GDZ 开放获取全文：`https://eudml.org/doc/142975`
- 官方 DOI：`https://doi.org/10.1007/bf01390728` · zbMATH：`https://zbmath.org/0502.10021`
- 本仓勘误证伪、修正定理与形式化路线图：[`DIZeroFrequencyPrintRefuteKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean)、[`DIZeroFrequencyKit`](../../../lean/GoldbachCircleToolkit/DIZeroFrequencyKit.lean)、[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、机器验证勘误记录与官方书目指针，绝不镜像原 PDF。
