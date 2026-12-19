# Prime Numbers in Short Intervals and a Generalized Vaughan Identity (`heath-brown-1982-generalized-vaughan`)

## 1. 元信息与适用定位

- **规范 ID**：`heath-brown-1982-generalized-vaughan`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：D. R. Heath-Brown，*Canadian Journal of Mathematics* 34(6) (1982), 1365–1377（[`DOI: 10.4153/cjm-1982-095-9`](https://doi.org/10.4153/cjm-1982-095-9)，OpenAlex `W2329189670`）
- **核查裁决**：`VERIFIED_SOUND`（现代解析数论最通用的素数多线性组合恒等式——Heath-Brown 恒等式的奠基论文；恒等式本身在整数层面 100% 精确无条件成立，几乎所有短区间素数定理严谨可靠）
- **核心假设**：无条件（`unconditional`）；组合恒等式完全精确无常数，短区间解析应用的隐含常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B05-pan-double-moebius-region-Q` · `VaughanSumRegroupKit`、`SmoothMoebiusKit`、`LargeValuesRankinSieveKit`

## 2. 核心问题与一页导读

R. C. Vaughan (1977)（[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md)）发明的双线性素数分解极大简化了 Vinogradov 三素数定理与指数和估计，但其两重截断结构在面对需要多变量平衡、极小截断参数 $z = X^{1/k}$ 或高次 Dirichlet 多项式均值估计的问题（如短区间素数、大模数等差数列、Kloosterman 色散与现代三线性/四线性 Type II 估计）时自由度不足。D. R. Heath-Brown 在 1982 年这篇 13 页名篇中，仅凭二项展开恒等式 $1 - (1 - \zeta M)^k = \sum_{j=1}^k (-1)^{j-1}\binom{k}{j}\zeta^j M^j$ 就给出了**任意阶 $k \ge 1$ 的广义 Vaughan 恒等式（Heath-Brown 恒等式）**，并绕开繁重的零点密度理论，纯靠 Dirichlet 多项式均值与大值估计无条件证明了几乎所有短区间 $[x, x+x^{1/12+\varepsilon}]$ 内素数个数服从渐近预期。

## 3. 核心定理、边界与定量结果

- **Heath-Brown $k$-重组合恒等式（核心代数引擎）**：任取正整数 $k \ge 1$ 与截断阈值 $z \ge 1$，记截断莫比乌斯 Dirichlet 多项式 $M(s) = \sum_{n \le z} \mu(n) n^{-s}$。由二项展开 $(1 - \zeta M)^k = 1 + \sum_{j=1}^k (-1)^j \binom{k}{j} \zeta^j M^j$ 两端同乘 $-\zeta'(s)/\zeta(s)$，得精确 Dirichlet 级数恒等式
  $$-\frac{\zeta'(s)}{\zeta(s)} = \sum_{j=1}^{k} (-1)^{j-1} \binom{k}{j} \zeta(s)^{j-1} \left(-\zeta'(s)\right) M(s)^j + \left(-\frac{\zeta'(s)}{\zeta(s)}\right)(1 - \zeta(s) M(s))^k.$$
  因为 $1 - \zeta M$ 的第 $n$ 项系数对所有 $1 \le n \le z$ 恒为零，其 $k$ 重卷积 $(1 - \zeta M)^{*k}$ 支撑于 $n \ge (z+1)^k$，从而余项 $(\Lambda * (1 - \zeta M)^{*k})(n)$ 对一切 $1 \le n < 2(z+1)^k$（特别地对一切 $1 \le n \le z^k$）**精确为零**！提取第 $n$ 项系数即得精确算术恒等式：
  $$\Lambda(n) = \sum_{j=1}^{k} (-1)^{j-1} \binom{k}{j} \left(\mu_{\le z}^{*j} * \mathbf{1}^{*(j-1)} * \log\right)(n) \qquad \left(\forall\, 1 \le n < 2(z+1)^k\right),$$
  等价写作 $2j$-重变量求和（各 $m_i \le z$，各 $n_i$ 任意）：
  $$\Lambda(n) = \sum_{j=1}^{k} (-1)^{j-1} \binom{k}{j} \sum_{\substack{m_1 \cdots m_j n_1 \cdots n_j = n \\ m_1, \dots, m_j \le z}} \mu(m_1)\cdots \mu(m_j)\,\log n_1.$$
- **几乎所有短区间内的素数定理（1982 主解析应用）**：对任意 $\varepsilon > 0$ 与 $y = x^{1/12+\varepsilon}$，对几乎所有 $x \in [X, 2X]$（除测度 $o(X)$ 的例外集外）成立
  $$\psi(x + y) - \psi(x) \sim y,$$
  且无需调用零点密度定理即可重现并简化此前由 Huxley (1972)（[`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md)）零点密度体系得到的关键结果。

## 4. 关键方法机制与本仓工具库衔接

1. **多线性 Type I / Type II 自由重组机制**：将上述 $2j$ 个变量各自二进剖分 $m_i \sim M_i \le z$、$n_i \sim N_i$（满足 $\prod M_i \prod N_i \asymp X$）。光滑变量 $n_i$（带常数 $1$ 或 $\log n_1$ 权）构成 Type I 因子，带截断 $\mu(m_i)$ 的短变量构成可控系数的任意序列；任取 $z = X^{1/k}$ 可将任意单变量限制在 $\le X^{1/k}$ 以下，从而把素数和灵活重组为双线性（Type II）或三线性（Type III）和，直接对接大筛法、Kloosterman 色散（见 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md)、[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)）、Maynard 大模数素数分布（[`maynard-2025-primes-large-moduli-i`](./maynard-2025-primes-large-moduli-i.md)）及 2026 年 Maynard–Pandey–Radziwiłł 素数指数和突破。
2. **与本仓工具库及屏障的衔接**：
   - `VaughanSumRegroupKit` 直接对应 Vaughan/Heath-Brown 分解后的双线性/多线性变量重组工具；
   - `SmoothMoebiusKit` 与 `LargeValuesRankinSieveKit` 分别对接截断莫比乌斯因子与 Dirichlet 多项式大值估计；
   - 在 `B05-pan-double-moebius-region-Q` 屏障分析中，Heath-Brown 分解解释了为何 $j \ge 2$ 产生的双莫比乌斯区域需要额外双线性/色散输入才能压低余项。

## 5. 已知勘误、边界局限与排雷警示

- **Dirichlet 级数导数符号陷阱（易错排雷）**：由于 $\zeta'(s) = -\sum_{n \ge 1} (\log n)\, n^{-s}$，用 $-\zeta'(s)$ 表达时系数为 $(-1)^{j-1}\binom{k}{j}$；若把公式写成 $+\zeta'(s)$，则主和前必须翻号为 $(-1)^j \binom{k}{j}$，否则整条恒等式会整体差一个负号！
- **精确截止边界与紧致性**：记 $\mu_{\le z}$ 为截断莫比乌斯函数，组合核 $K_{\text{HB}}(d) = \sum_{j=1}^k (-1)^{j-1}\binom{k}{j}(\mu_{\le z}^{*j} * \mathbf{1}^{*(j-1)})(d)$ 对全部 $1 \le d < (z+1)^k$ 精确等于 $\mu(d)$，卷积 $(K_{\text{HB}} * \log)(n)$ 对全部 $1 \le n < 2(z+1)^k$ 精确等于 $\Lambda(n)$；一旦到达 $n = 2(z+1)^k$（当 $z+1$ 为素数时），余项即刻精确非零（例如 $k=2, z=4, n=50$ 时精确差 $-\log 2$），工程截断时切忌越界。
- **解析应用的非显式性与后续发展**：短区间 $[x, x+x^{1/12+\varepsilon}]$ 的几乎所有素数定理中隐含常数非有效，且短区间指数已由后续工作与 Matomäki–Radziwiłł (2016)（[`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md)）等方法推进；但 Heath-Brown 恒等式本身仍是整个解析数论不可替代的基础构件。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（DOI `10.4153/cjm-1982-095-9` / OpenAlex `W2329189670` + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §6 精确整数断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 一手书目元数据、Iwaniec–Kowalski *Analytic Number Theory* (Proposition 13.3) 对 Heath-Brown 恒等式的标准推导，以及纯标准库 Python 在**素对数精确整数系数层面**对 $k \in \{2, 3, 4\}$、全部 $1 \le n \le 1000$ 及紧致边界 $n = 2(z+1)^k$ 的 100% 零舍入误差验证，未对 1982 CJM 原文逐页核对引理编号。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 6]`）**：
  - **100% 精确整数与浮点双验证（全部 $1 \le n \le 1000$）**：利用 $\{\log p\}$ 的 $\mathbb{Q}$-线性无关性逐素因子校验整数系数，同时校验浮点值，三组参数全部零整数误差：
    - $(k = 2,\; z = 32)$（$z^2 = 1024 \ge 1000$）：全部 $1 \le n \le 1000$ 整数精确一致，最大浮点误差 `2.7e-15`；
    - $(k = 3,\; z = 10)$（$z^3 = 1000$）：全部 $1 \le n \le 1000$ 整数精确一致，最大浮点误差 `1.4e-14`；
    - $(k = 4,\; z = 6)$（$z^4 = 1296 \ge 1000$）：全部 $1 \le n \le 1000$ 整数精确一致，最大浮点误差 `3.6e-14`；
  - **紧致边界反例检验**：在 $(k = 2,\; z = 4)$ 上验证 $1 \le n \le 49$ 全部精确成立，而在紧致截止点 $n = 2(z+1)^2 = 50$ 处截断和精确等于 $-\log 2$（与理论余项 $\Lambda(2)\cdot(1-\zeta M)^{*2}(25) = +\log 2$ 误差 $< 10^{-12}$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 组合恒等式对任意正整数 $k \ge 1, z \ge 1$ 及全部 $1 \le n < 2(z+1)^k$ 无条件精确成立；
  - `log_and_boundary_terms`: `PASS` — 精确核实 $(z+1)^k$ 与 $2(z+1)^k$ 两个紧致边界；
  - `sign_and_parity`: `PASS` — 明确核清 $-\zeta'$ vs $+\zeta'$ 的交替符号 $(-1)^{j-1}\binom{k}{j}$；
  - `effectiveness_clarity`: `CAVEAT` — 组合恒等式完全显式精确，但短区间几乎所有定理的 $O_\varepsilon$ 常数非显式；
  - `circularity_hidden_assumptions`: `PASS` — 纯初等 Dirichlet 卷积恒等式，零隐含假设；
  - `scaling_edge_cases`: `PASS` — 验证 $k=1$ 退化为 $\Lambda = \mu * \log$ 及 $n = 2(z+1)^k$ 首次破裂点；
  - `citation_and_errata`: `PASS` — DOI `10.4153/cjm-1982-095-9`、卷期页码（34(6), 1365–1377）与 OpenAlex `W2329189670` 核实一致；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §6 精确整数恒等式与边界断言零误差通过。

## 7. L3 正文与源码获取指引

- 官方出版商 DOI 落地页（Cambridge Core / CMS）：`https://doi.org/10.4153/cjm-1982-095-9`（*Canad. J. Math.* 34(6), 1365–1377）
- 关联经典与现代应用：[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md) · [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) · [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) · [`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md)
