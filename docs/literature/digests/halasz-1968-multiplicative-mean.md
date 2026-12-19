# Über die Mittelwerte multiplikativer zahlentheoretischer Funktionen (`halasz-1968-multiplicative-mean`)

## 1. 元信息与适用定位

- **规范 ID**：`halasz-1968-multiplicative-mean`
- **轨道 / 类型**：`classic` / `journal_paper`（德文经典奠基长文）
- **作者与出处**：Gábor Halász，*Acta Mathematica Academiae Scientiarum Hungaricae* 19(3–4) (1968), 365–403（`DOI: 10.1007/bf01894515` · `OpenAlex: W2038497135`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代乘性数论与拟态数论的总基石，完全解决复值 Wirsing–Erdős 均值猜想并给出拟态距离衰减机制；注意事项为 1968 原文未给显式常数且后世精炼版由 Halász 1971 / Montgomery 1978 完善，同时本定理仅刻画单点均值而非双点 Chowla 关联）
- **核心假设**：无条件（`unconditional`）；渐近常数非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`P04-fixed-N-moebius-and-reflected-chowla` · `LargeValuesRankinSieveKit`、`RamareParityIdentityKit`、`PARITY_BARRIERS_AND_2026_ROUTES`

## 2. 核心问题与一页导读

对一个取值于闭单位圆盘 $|f(n)| \le 1$ 的复值乘性数论函数 $f$，其均值 $M(f, x) = \sum_{n \le x} f(n)$ 何时满足 $M(f, x) = o(x)$？在实值情形（$f(n) \in [-1, 1]$），Wirsing (1967) 已证明均值必存在，且当且仅当 $\sum_p \frac{1 - f(p)}{p} = \infty$ 时极限为 $0$；然而对一般复值函数，反例 $f(n) = n^{i\alpha}$（$\alpha \neq 0$）表明其均值 $\frac{1}{x}\sum_{n \le x} n^{i\alpha} \sim \frac{x^{i\alpha}}{1 + i\alpha}$ 沿单位圆持续旋转振荡而不趋于 $0$，也不存在普通极限。

Gábor Halász 在这篇 39 页的划时代德文长文中，以极富独创性的复分析方法（避开经典零点密度与精细轮廓移动，直接对 Dirichlet 级数 $F(s) = \sum f(n)n^{-s}$ 及其对数导数 $F'/F$ 运用 Parseval 恒等式、大值估计与 Rankin 技巧）彻底解决了 Wirsing 复值猜想：唯一阻止 $M(f, x) = o(x)$ 的障碍就是 $f$ 在素数上「假装」（pretend）成某个阿基米德特征 $n^{it_0}$！由此孕育出的**拟态距离（pretentious distance）** $\mathbb{D}(f, n^{it}; x)$ 与定量 Halász 衰减界，已成为当代 [`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md)、[`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) 与 [`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md) 全部理论的根基。

## 3. 核心定理、边界与定量结果

- **Halász 均值分类定理（1968 主定理）**：设 $f : \mathbb{N} \to \mathbb{C}$ 为任意乘性函数且满足 $|f(n)| \le 1$。定义素数拟态距离平方
  $$\mathbb{D}(f, n^{it}; x)^2 = \sum_{p \le x} \frac{1 - \operatorname{Re}\bigl(f(p)\, p^{-it}\bigr)}{p}.$$
  则以下二者必居其一：
  1. **非拟态情形**：若对一切 $t \in \mathbb{R}$ 均有 $\mathbb{D}(f, n^{it}; \infty)^2 = \infty$，则
     $$\lim_{x \to \infty} \frac{1}{x} \sum_{n \le x} f(n) = 0;$$
  2. **拟态情形**：存在唯一的 $t_0 \in \mathbb{R}$ 使 $\mathbb{D}(f, n^{it_0}; \infty)^2 < \infty$，此时存在常数 $C$ 与缓慢变化函数 $L(\log x)$（$|L| = 1$）满足
     $$\frac{1}{x} \sum_{n \le x} f(n) = \frac{C\, x^{it_0}}{1 + i t_0}\, L(\log x) + o(1)$$
     （特例：对 $f(n) = n^{i\alpha}$，$\mathbb{D}(f, n^{i\alpha}; x) = 0$，幅值渐近锁定为 $\frac{1}{|1 + i\alpha|} = \frac{1}{\sqrt{1 + \alpha^2}}$）。
- **定量 Halász 不等式（经 Halász 1971 / Montgomery 1978 精炼后的标准形式）**：对任意 $T \ge 1$，令
  $$M = M(f; x, T) = \min_{|t| \le T} \mathbb{D}(f, n^{it}; x)^2,$$
  则有
  $$\frac{1}{x} \left|\sum_{n \le x} f(n)\right| \ll (1 + M)\, e^{-M} + \frac{1}{T} + \frac{\log\log x}{\log x}$$
  （注：1968 原文首创定量雏形与 $T$-截断机制，$(1+M)e^{-M}$ 最锐指数形式在 1971/1978 后续工作中定型）。

## 4. 关键方法机制与本仓工具库衔接

1. **Halász 分析引擎的三步核心**：
   - 将均值 $M(f, x)$ 通过对数加权 $\sum_{n \le x} f(n)\log n = \sum_{n \le x} (f * \Lambda_f)(n)$ 转化为 Dirichlet 级数导数 $-F'(s) = F(s)\cdot(-F'/F)(s)$ 的 Perron 积分；
   - 在垂直线 $\sigma = 1 + 1/\log x$ 上对 $F(\sigma + it)$ 运用 Cauchy–Schwarz 与 Parseval（联系 [`montgomery-vaughan-1974-hilbert-inequality`](./montgomery-vaughan-1974-hilbert-inequality.md) 的 Dirichlet 多项式均值定理），并用 Halász–Montgomery 大值技巧控制 $|F(\sigma + it)|$ 在大值点集上的测度；
   - 利用欧拉乘积界 $|F(\sigma + it)| \asymp \log x \cdot \exp(-\mathbb{D}(f, n^{it}; x)^2)$ 将 $|F|$ 的上界直接翻译为拟态距离的指数衰减 $e^{-M}$。
2. **与本仓工具模块和前沿路线的衔接**：
   - `LargeValuesRankinSieveKit` 体现了 Halász 大值估计与 Rankin 技巧结合的同类核心思想；
   - `RamareParityIdentityKit` 与 `PARITY_BARRIERS_AND_2026_ROUTES` 在讨论素数/Liouville 奇偶抵消与反射 Chowla 靶点 `P04-fixed-N-moebius-and-reflected-chowla` 时，均以 Halász 定理作为单点基准；
   - 下游前沿链条：[`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md) 将 Halász 定理从长区间 $[1, x]$ 推进到几乎所有极短区间 $[x, x+h]$，[`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) 由此突破对数平均二点 Chowla，进而衔接到 [`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md)。

## 5. 已知勘误、边界局限与排雷警示

- **1968 原文 vs 后续定量标准版的出处辨析**：1968 年这篇 39 页德文论文是总奠基之作，但现代文献最常引用的极简定量界 $(1+M)e^{-M}$ 与更优 $T$ 依赖是 Halász (1971)、Montgomery (1978) 与 Granville–Soundararajan 进一步打磨的产物；需要显式数值常数时请查阅后续显式文献而非直接套用 1968 隐含常数。
- **单点均值无法直接跨越双点移位与反射 Chowla 屏障（`P04`）**：Halász 定理精确刻画 $\sum_{n \le x} f(n)$，但对双点乘积 $\sum_{n \le x} \lambda(n)\lambda(n+h)$ 或二元哥猜型反射和 $\sum_{n < N} \mu(n)\mu(N-n)$，由于移位破坏了乘性结构，Halász 方法不能直接套用，必须叠加 Matomäki–Radziwiłł、熵递减或双线性色散工具。
- **有限尺度下的小素数相位对齐现象**：对非拟态函数 $f = \lambda$，虽然 $\mathbb{D}(\lambda, 1; x)^2 = 2\sum_{p \le x} 1/p \sim 2\log\log x$，但存在 $t \neq 0$（如 $x = 20{,}000$ 处 $t = \pm 3.6$）使小素数 $2^{-it}, 3^{-it}$ 偏向 $-1$，从而 $\min_{|t| \le T} \mathbb{D}(\lambda, n^{it}; x)^2 \sim \log\log x$（仅为 $t = 0$ 值的一半左右），数值上增长极为缓慢。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1007/bf01894515` · `OpenAlex: W2038497135` + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §3 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/Springer 实时核验书目元信息（`W2038497135`，被引 246 次）、权威专著对 Halász 定理陈述与定量精炼史的交叉核对，以及纯标准库 Python 对拟态距离 $\mathbb{D}(f, n^{it}; x)^2$ 与真实均值在 $f = \lambda$ 及 $f(n) = n^{1.5i}$ 上的独立数值复算；未对 1968 德文原件执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 3]`）**：
  - **非拟态基准 $f = \lambda$（Liouville）**：在 $x \in \{100, 1000, 5000, 20000\}$ 上精确核验 $\mathbb{D}(\lambda, 1; x)^2 = 2\sum_{p \le x} 1/p$（误差 $< 10^{-13}$）并吻合 Mertens 渐近 $2(\log\log x + M_0)$；在 $x = 20{,}000$ 处 $\mathbb{D}(\lambda, 1; 20000)^2 = 5.1099$，沿 $t \in [-10, 10]$（步长 `0.1`）扫描得 $M = \min_{|t| \le 10} \mathbb{D}(\lambda, n^{it}; 20000)^2 = 2.0520$（于 $t = -3.6$ 取得，吻合 $\log\log(20000) \approx 2.29$），实际均值 $|\frac{1}{x}\sum_{n \le 20000} \lambda(n)| = 0.00270 \ll (1+M)e^{-M} = 0.3921$；
  - **拟态基准 $f(n) = n^{1.5i}$**：精确测得 $\mathbb{D}(n^{1.5i}, n^{1.5i}; 20000)^2 = 7.4 \times 10^{-18} = 0$（而对 $t = 0$ 距离平方 $> 1.5$），实测均值幅值 $|\frac{1}{20000}\sum_{n \le 20000} n^{1.5i}| = 0.55473$，与理论极限 $1/\sqrt{1 + 1.5^2} = 1/\sqrt{3.25} = 0.55470$ 吻合至 `< 5e-4`；
  - **衰减核单调性**：断言 $H(M) = (1+M)e^{-M}$ 在 $M \in \{0, 1, 2, 4, 8\}$ 上严格递减且 $H(0) = 1$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部 1-有界复值乘性函数二分分类完备无漏；
  - `log_and_boundary_terms`: `PASS` — $1/(1+it_0)$ 振幅与 $\mathbb{D}(f, n^{it}; x)^2$ 素数截断定义精确；
  - `sign_and_parity`: `PASS` — $\lambda(p) = -1$ 导致 $1 - \operatorname{Re}(\lambda(p)) = 2$ 及非衰减振荡特征均核验无误；
  - `effectiveness_clarity`: `CAVEAT` — 1968 原文未给出显式数值常数；
  - `circularity_hidden_assumptions`: `PASS` — 无条件复分析证明，不依赖零点密度假设；
  - `scaling_edge_cases`: `CAVEAT` — 有限尺度 $x$ 下 $\min_{|t| \le T} \mathbb{D}(\lambda, n^{it}; x)^2 \sim \log\log x$ 增长缓慢，大值窗口需慎选；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录完全一致；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §3 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（Springer / *Acta Math. Acad. Sci. Hungar.*）：`https://doi.org/10.1007/bf01894515`
- OpenAlex 书目记录：`https://openalex.org/W2038497135`
- 关联前沿与下游文献：[`matomaki-radziwill-2016-multiplicative-short-intervals`](./matomaki-radziwill-2016-multiplicative-short-intervals.md) · [`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) · [`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md) · [`montgomery-vaughan-1974-hilbert-inequality`](./montgomery-vaughan-1974-hilbert-inequality.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
