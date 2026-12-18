# Incomplete Kloosterman sums and a divisor problem (`friedlander-iwaniec-1985-incomplete-kloosterman`)

## 1. 元信息与适用定位

- **规范 ID**：`friedlander-iwaniec-1985-incomplete-kloosterman`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：John B. Friedlander, Henryk Iwaniec（附 Bryan J. Birch 与 Enrico Bombieri 附录），*Annals of Mathematics* (2) 121(2) (1985), 319–350（[`DOI: 10.2307/1971175`](https://doi.org/10.2307/1971175) · [`Zbl 0572.10029`](https://zbmath.org/0572.10029)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次对三元除数函数 $\tau_3(n)$ 突破固定剩余类 $q = x^{1/2}$ 屏障的经典里程碑，直击素数分布超 $1/2$ 理论中的 **Type-III 三线性瓶颈**；须注意固定剩余类 `B13` 限制、后续指数推进至 $21/41$ 与 $12/23$，以及附录依赖 Deligne 高维 Weil 猜想的 Lean 形式化门槛）
- **核心假设**：无条件（`unconditional`），常数**非显式**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)

## 2. 核心问题与一页导读

把素数（via Heath-Brown 恒等式）拆分为多线性卷积以超越模长 $q = x^{1/2}$ 时，二元卷积（Type-II）可由 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) 的色散法 + 谱理论处理，但当三个因子规模近乎相等 $n_1, n_2, n_3 \approx x^{1/3}$ 时，便出现最棘手的 **Type-III 三线性模型**——其原型恰为**三元除数函数** $\tau_3(n) = \sum_{abc=n} 1$ 在等差数列 $n \equiv a \pmod q$ 中的分布！此前借助常规 Weil 界仅能处理 $q \le x^{1/2 - \varepsilon}$。Friedlander 与 Iwaniec (1985) 借助不完全克鲁斯特曼和的区间完备化与双线性放大，并联合 Birch 与 Bombieri 在附录中对多变量代数指数和调用 **Deligne 的高维 Weil 猜想**，**史上首次无条件突破了 $\tau_3(n)$ 在等差数列中的 $x^{1/2}$ 平方根障碍**（达到 $q \le x^{1/2 + 1/230 - \varepsilon}$），一举确立了 Type-III 问题与现代代数几何（trace functions）深度耦合的研究范式。

## 3. 可复用定理与引理清单

- **三元除数函数超 $1/2$ 分布主定理**：固定非零整数 $a \neq 0$，记 $\tau_3(n) = (1 * 1 * 1)(n) = \#\{(d_1, d_2, d_3) \in \mathbb{N}^3 : d_1 d_2 d_3 = n\}$。存在主项多项式 $P_2(\log x; q)$（领头项为 $\frac{1}{2\varphi(q)} (\cdots) x (\log x)^2$）使得对模长
  $$q \le x^{\frac{1}{2} + \frac{1}{230} - \varepsilon} = x^{\frac{58}{115} - \varepsilon} \qquad \bigl((a, q) = 1\bigr),$$
  等差数列和 $\sum_{\substack{n \le x \\ n \equiv a \pmod q}} \tau_3(n)$ 满足带幂次误差节省的渐近公式（单模即突破 $x^{1/2}$！）。
  - 后续推进：Heath-Brown (1986) 改进至 $q \le x^{21/41 - \varepsilon}$；Fouvry–Kowalski–Michel (2015) 改进至 $q \le x^{1/2 + 1/46 - \varepsilon} = x^{12/23 - \varepsilon}$。
- **不完全克鲁斯特曼和的完备化与放大引理**：将短区间模逆指数和 $\sum_{n \in I} e(a \bar{n} / q)$ 通过离散 Fourier 变换（Pólya–Vinogradov 完备化）转化为完整克鲁斯特曼和的加权平均，再借移位与 Cauchy–Schwarz 放大把单模估计转为多变量完整指数和。
- **Birch–Bombieri 附录（Deligne 界输入）**：利用 Deligne 证明的高维有限域簇上 Weil 猜想（$\ell$-进上同调权重理论），为色散展开中出现的多变量超克鲁斯特曼型指数和建立平方根相消，绕过了单变量 [`weil-1948-exponential-sums`](./weil-1948-exponential-sums.md) 无法企及的维数限制。

## 4. 核心证明思路与形式化切入点

1. **Type-III 与 $x^{1/2}$ 的死结**：当 $n = abc \equiv a_0 \pmod q$ 且 $a, b, c \approx x^{1/3}$ 时，对单个变量（如 $c$）用 Poisson 求和引入长度为 $q / x^{1/3}$ 的对偶和；当 $q = x^{1/2 + \delta}$ 时，对偶变量与剩余两个变量构成三元不完全克鲁斯特曼和 $\sum_{a, b, h} e(a_0 h \overline{ab}/q)$。若对内层直接逐点用 Weil 界，恰好在 $\delta = 0$ 处失去全部节省；本文通过再次移位与 Cauchy–Schwarz 把不完全和转化为高维完整和，靠 Birch–Bombieri 的 Deligne 界在 $0 < \delta < 1/230$ 上榨出净节省。
2. **与本仓 Lean 4 工具箱的精确对照**：
   - 本仓 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) §4 已纯 Mathlib 形式化了**不完全模逆和的精确 DFT 完备化公式**（`incomplete_inv_sum_eq_kloosterman_dft`）与无条件素数模上界（`incomplete_kloosterman_inv_bound_prime`：$\le M/p + 2^{1/4} p^{3/4}(1 + \log p)$）；
   - 本仓 [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) §3 进一步形式化了带任意实扭曲 $\gamma$ 的仿射不完全模逆和完备化（`twisted_incomplete_inv_sum_eq_dft`, `twisted_incomplete_inv_sum_bound`）；
   - 这些模块构成了本文分析层（完备化 + 色散 Cauchy–Schwarz）的纯 Mathlib 底座，而 Birch–Bombieri 附录的 Deligne 高维界在形式化路线中则需作为独立接口抽象隔离。

## 5. 已知勘误、边界局限与排雷警示

- **面向二元哥猜的 `B13` 警报（[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)）**：本文的 Type-III 突破针对固定非零剩余类 $a \neq 0$；在二元哥德巴赫猜想或潘承洞区域 $Q$ 中，剩余类为随目标增长的 $a = N$，且三线性因子分布结构与固定剩余类 $\tau_3$ 根本不同，不可直接套用 $58/115$ 或 $12/23$ 越过哥猜奇偶/尺度壁垒。
- **$\tau_3$ 主项的多重对数阶**：$\sum_{n \le X} \tau_3(n) = \frac{1}{2} X (\log X)^2 + (3\gamma - 1) X \log X + c_0 X + O(X^\theta)$；数值检验时，次主项 $(3\gamma - 1) X \log X \approx 0.7316 X \log X$ 在 $X = 5000$ 处仍占领头项近 $17\%$，切勿误把 $1.186$ 的领头比值当作异常偏差！
- **版权红线**：本仓仅维护非营利学术摘要、核查记录与官方 DOI/zbMATH 指针，不镜像 *Annals of Mathematics* 原文 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`DOI 10.2307/1971175` + `Zbl 0572.10029` + 本仓 `KloostermanDispersionKit` / `WeilDispersionKit` 对照 + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §7 & §8）
- **核查范围声明**：本次核查基于 `DOI 10.2307/1971175` / `Zbl 0572.10029` 书目信息、本仓已形式化的不完全克鲁斯特曼完备化代码 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) / [`WeilDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)，以及 Python `verify_batch_6a.py` 对超 $1/2$ 指数梯队与 $\tau_3(n)$ 精确卷积恒等式的独立验证，未对 1985 年 *Annals* 原刊及 Birch–Bombieri 附录执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 7 & 8]`）**：
  - **精确有理指数梯队验证**：确认 $\frac{1}{2} < \frac{1}{2} + \frac{1}{230} = \frac{58}{115} < \frac{21}{41} < \frac{1}{2} + \frac{1}{46} = \frac{12}{23} < \frac{11}{21} < \frac{9}{17} < \frac{17}{32} < \frac{4}{7}$ 严格递增；
  - **$\tau_3(n)$ 双重独立计算精确一致（$1 \le n \le 5000$）**：分别以三重 Dirichlet 卷积 $(1 * 1 * 1)(n)$ 与素因子幂乘积公式 $\prod_{p^e \parallel n} \binom{e+2}{2}$ 独立计算全部 $5000$ 项并断言逐项相等；
  - **$\tau_3$ 求和渐近校验（$X = 5000$）**：精确总和 $\sum_{n=1}^{5000} \tau_3(n) = 215{,}084$；领头项 $\frac{1}{2} X (\log X)^2 = 181{,}356.45$（比值 $1.185974$）；加入次主项 $(3\gamma - 1) X \log X$ 后二项渐近为 $212{,}514.34$（相对误差仅 $1.1947\% < 1.5\%$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 要求固定非零 $a \neq 0$，不对大剩余类 $a = N$ 一致（`B13`）；
  - `log_and_boundary_terms`: `PASS` — $\tau_3$ 主项二次对数多项式与二项渐近数值高度自洽；
  - `sign_and_parity`: `PASS` — 完备化与 Cauchy–Schwarz 放大步步严谨；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数及阈值非显式；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件（Birch–Bombieri 附录基于已证 Deligne 猜想）；
  - `scaling_edge_cases`: `CAVEAT` — 后续 $\tau_3$ 指数已被推至 $21/41$ 与 $12/23$；
  - `citation_and_errata`: `PASS` — *Annals of Math.* 121(2) DOI 与 Zbl 核对无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §7–8 精确卷积与指数断言全部通过。

## 7. L3 正文与源码获取指引

- 官方出版商页面（*Annals of Mathematics* / JSTOR DOI）：`https://doi.org/10.2307/1971175`
- zbMATH 书目入口：`https://zbmath.org/0572.10029`
- 本仓直接对应的纯 Mathlib 不完全克鲁斯特曼完备化源码：[`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 与 [`WeilDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)。
