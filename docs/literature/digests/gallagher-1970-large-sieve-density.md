# A large sieve density estimate near $\sigma = 1$ (`gallagher-1970-large-sieve-density`)

## 1. 元信息与适用定位

- **规范 ID**：`gallagher-1970-large-sieve-density`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Patrick X. Gallagher，*Inventiones Mathematicae* 11(4) (1970), 329–339（`DOI: 10.1007/bf01403187` · `Zbl 0219.10048` · `EuDML 142061`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代解析数论最高频引用的基础工具之一；Lemma 1 加性/乘性常数经精确解析积分与 Simpson 积分双重核验；注意事项在于无对数密度界与 Linnik 指数为渐近 $\ll$ 而非显式常数）
- **核心假设**：无条件（`unconditional`），Lemma 1 常数显式但主密度定理常数**非有效/未显式化**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)、[`MixedLargeSieveKit`](../../../lean/GoldbachCircleToolkit/MixedLargeSieveKit.lean)、[`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean)

## 2. 核心问题与一页导读

经典的大筛零点密度估计（如 Bombieri 1965）在 $\sigma \to 1^-$ 处总伴随对数因子 $(\log QT)^B$，使得它们无法直接用于证明 Linnik 关于等差数列最小素数 $p(a, q) \ll q^L$ 的定理（那里需要模数 $q$ 的固定幂次而容不得额外的对数发散）。Gallagher (1970) 仅用 11 页就建立了三大影响深远的基石工具：（1）**Gallagher 引理 1**——将三角多项式或 Dirichlet 级数的短频带 $L^2$ 均值精确转化为物理空间短窗和的 $L^2$ 均值；（2）**混合大筛不等式**——同时在模长 $q \le Q$、本原特征 $\chi \bmod q$ 与竖直高度 $[-T, T]$ 上给出统一 $L^2$ 控制；（3）**靠近 $\sigma = 1$ 的无对数零点密度界**（配 Deuring–Heilbronn 零点排斥），从而以极简篇幅重证 Linnik 定理。在哥德巴赫问题中，Gallagher 引理 1 更是主弧短频积分、圆法 Sobolev 采样以及本仓目标 [`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json) 的标准引擎。

## 3. 可复用定理与引理清单

1. **Gallagher 引理 1（加性三角多项式版，完全显式常数）**：对任意有限复序列 $\{c_n\}$、$S(\alpha) = \sum_n c_n e(n\alpha)$ 与任意 $T > 0$，
   $$\int_{-T}^{T} |S(\alpha)|^2\, d\alpha \le (\pi T)^2 \int_{-\infty}^{\infty} \left|\sum_{x < n \le x + \frac{1}{2T}} c_n\right|^2 dx.$$
2. **Gallagher 引理 1（乘性 Dirichlet 级数版）**：令 $\nu_n = \frac{\log n}{2\pi}$ 并换元 $y = e^u$，对任意 $T > 0$ 有
   $$\int_{-T}^{T} \left|\sum_n c_n n^{-it}\right|^2 dt \le \frac{\pi}{2\sin^2(1/2)}\, T^2 \int_{0}^{\infty} \left|\sum_{y < n \le y e^{1/T}} c_n\right|^2 \frac{dy}{y} \approx 6.834040\, T^2 \int_0^\infty \left|\sum_{y < n \le y e^{1/T}} c_n\right|^2 \frac{dy}{y}.$$
3. **混合大筛不等式（Theorem 2）**：对 $q \le Q$ 的全体本原特征 $\chi \bmod q$ 与任意 $T \ge 1$，
   $$\sum_{q \le Q} \sum_{\chi \bmod q}^* \int_{-T}^{T} \left|\sum_{n=1}^{N} a_n \chi(n) n^{-it}\right|^2 dt \ll (Q^2 T + N) \sum_{n=1}^{N} |a_n|^2.$$
4. **靠近 $\sigma = 1$ 的无对数零点密度界（Theorem 6）与 Linnik 定理**：存在绝对常数 $c > 0$，使对 $\frac{1}{2} \le \sigma \le 1$ 与 $T \ge 1$，
   $$\sum_{q \le Q} \sum_{\chi \bmod q}^* N_\chi(\sigma, T) \ll (Q^2 T)^{c(1-\sigma)},$$
   且当存在 Landau–Siegel 例外零点 $\beta_1$ 时额外获得 Deuring–Heilbronn 排斥因子 $(1 - \beta_1)\log(Q^2 T)$，由此导出 Linnik 定理 $p(a, q) \ll q^L$。

## 4. 核心证明思路与形式化切入点

1. **Lemma 1 的 3 行 Plancherel 证明**：置 $F(x) = \sum_n c_n \mathbf{1}_{(n - \delta, n]}(x)$（$\delta = \frac{1}{2T}$），其 Fourier 变换为 $\widehat{F}(\alpha) = \frac{\sin(\pi\delta\alpha)}{\pi\alpha} S(-\alpha)$。由 Plancherel 等式与凹性下界 $\frac{\sin u}{u} \ge \frac{2}{\pi}\,(|u| \le \pi/2)$ 立得 $\left(\frac{\sin(\pi\delta\alpha)}{\pi\alpha}\right)^2 \ge (\pi T)^{-2}$，即证。该证明极短，极易在 Lean 4 + Mathlib 中全自动形式化！
2. **与本仓模块的精确映射**：
   - [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)（`short_window_sobolev_envelope`）与 [`FejerSamplingKit`](../../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)（`circlePoly_measure_sampling`）实现了圆法上的短窗 Sobolev 与 Fejér 采样框架；
   - [`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) 与 [`MixedLargeSieveKit`](../../../lean/GoldbachCircleToolkit/MixedLargeSieveKit.lean)（`RowEnergyCertificate` / `mixed_cauchy_of_energy`）承接大值与混合大筛抽象层；
   - [`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean) 已以显式常数 $6e\sqrt{\pi} + 8e\pi$ 形式化了同族的高斯平滑混合大筛（对应 Deshouillers–Iwaniec eq. (5.1)）。

## 5. 已知勘误、边界局限与排雷警示

- **加性短窗退化尺度**：当 $T \ge 1/2$ 时，$\delta = \frac{1}{2T} \le 1$，窗口 $(x, x+\delta]$ 内至多包含一个整数，此时 Gallagher 引理 1 自动退化为平凡 $L^2$ 界 $\frac{\pi^2}{2} T \sum |c_n|^2$（失去局部相消）；唯有在低频带 $T \ll 1/2$（即长物理窗 $\delta \gg 1$）时才发挥出把频率积分转为短区间和相消的真正威力。
- **渐近指数未显式化**：原文无对数密度常数 $c$ 与 Linnik 指数 $L$ 为定性存在性常数（后续由 Jutila、Heath-Brown 1992 与 Xylouris 2011 压至 $L \le 5$）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1007/bf01403187` · `Zbl 0219.10048` · `EuDML 142061` + 纸笔推导 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §6 精确解析与数值交叉验证）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、纸笔重推加性/乘性 Gallagher 引理 1 的精确常数并查阅本仓 `MixedLargeSieveKit.lean` 与 `FareySobolevKit.lean` 源码，在 Python stdlib 中对 $N = 100, T = 0.1, \delta = 5$（右端为精确无截断有限和、左端用解析闭式并与 2400 段复合 Simpson 积分交叉比对至 $10^{-9}$）完成非平凡断言校验；**未**下载或 OCR 1970 年原 PDF 逐页校验无对数密度定理的全部辅助引理。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Lemma 1 对一切有限复序列与任意 $T > 0$ 无条件一致；
  - `log_and_boundary_terms`: `PASS` — 窗口开闭端点 $(x, x+\delta]$ 在 Lebesgue 积分下零测无关；
  - `sign_and_parity`: `PASS` — 两端均为 $L^2$ 范数平方非负；
  - `effectiveness_clarity`: `CAVEAT` — Lemma 1 常数显式，而主密度定理与 Linnik 界使用非显式 $\ll$；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明；
  - `scaling_edge_cases`: `CAVEAT` — 需区分 $T < 1/2$（短窗相消区）与 $T \ge 1/2$（单点退化区）；
  - `citation_and_errata`: `PASS` — 经典定稿无已知核心勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §6 精确实测（$N = 100,\, T = 0.1,\, \delta = 5$，解析左端与 2400 段 Simpson 相对误差 $< 10^{-9}$）：
    - $c_n = \Lambda(n)$：$\text{LHS} = 98.4407 \le \text{RHS} = 261.9272$（比值 `0.37583`）；
    - $c_n = \mu(n)$：$\text{LHS} = 7.8532 \le \text{RHS} = 21.6144$（比值 `0.36333`，展现 Möbius 窗口相消）；
    - 频移序列 $c_n = \Lambda(n) e(-nT)$：$\text{LHS} = 76.0902 \le \text{RHS} = 164.8412$（比值升至 `0.46160` 仍严格 $\le 1$）；
    - 乘性 Gallagher 常数（窗 $(y, y e^{1/T}]$）：$\frac{\pi}{2\sin^2(1/2)} = 6.834040$。

## 7. L3 正文与源码获取指引

- EuDML / GDZ 开放获取全文：`https://eudml.org/doc/142061`
- 官方 DOI：`https://doi.org/10.1007/bf01403187` · zbMATH：`https://zbmath.org/0219.10048`
- 关联工具箱与后续：[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)、[`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原 PDF。
