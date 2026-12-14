# On the order of $\zeta(\frac{1}{2} + it)$ (`bombieri-iwaniec-1986-order-zeta`)

## 1. 元信息与适用定位

- **规范 ID**：`bombieri-iwaniec-1986-order-zeta`（L1 索引：[`bombieri-iwaniec-1986-order-zeta.json`](../index.d/bombieri-iwaniec-1986-order-zeta.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（现代指数和与亚凸理论的范式革命经典）
- **作者与出处**：Enrico Bombieri, Henryk Iwaniec，*Annali della Scuola Normale Superiore di Pisa - Classe di Scienze* (4) 13 (1986), no. 3, 449–472（`OpenAlex: W2604327308`；原刊无官方 DOI）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（创立 Bombieri–Iwaniec 方法与双大筛法，一举将临界线 $\zeta(\frac{1}{2}+it)$ 的增长指数从 Kolesnik $139/858 \approx 0.1620$ 压破至 $9/56 \approx 0.1607$，开启后续 Watt / Huxley $32/205$ / Bourgain $13/84$ 全部现代亚凸突破；须注意常数非显式、需与同卷姊妹篇 pp. 473–486 配套且后续经 Huxley–Watt 简化修补）
- **核心假设**：无条件（`unconditional`）；渐近 $t^\varepsilon$ 记号，常数非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B11-beyond-grh-zero-conjectures` · `DIPoissonSummationKit`、`DIHybridLargeSieveKit`、`SparseFourierSpacingKit`

## 2. 核心问题与一页导读

Lindelöf 猜想（黎曼猜想的直接推论）断言 $\zeta(\frac{1}{2}+it) \ll_\varepsilon (|t|+1)^\varepsilon$，即临界线增长指数 $\mu(\frac{1}{2}) = 0$。从 Phragmén–Lindelöf 凸性界 $1/4 = 0.25$ 与 Hardy–Littlewood / Weyl (1921) 的 $1/6 = 0.166667\dots$ 出发，历经六十余年 van der Corput A/B 过程、指数对（exponent pairs）与多维指数和迭代优化，到 Kolesnik (1982: $35/216 = 0.162037\dots$；1985: $139/858 = 0.162005\dots$) 时，传统 van der Corput 路线已几乎抵达边际递减的极限墙。

1986 年，Enrico Bombieri 与 Henryk Iwaniec 在比萨高师纪要发表了这篇彻底改写解析数论史的 24 页杰作。他们跳出了经典的全局 Weyl 差分框架，发明了一套全新的几何–调和分析机器——**Bombieri–Iwaniec 方法**：先按相位二阶导数的连分数有理逼近 $a/q$ 将求和区间切片，再在每片上执行局部 Poisson 求和（B 过程），随后用新创的**双大筛法（Double Large Sieve）**把有理逼近参数与对偶频率解耦，最终把问题归约到两个纯粹的丢番图/几何重合计数（第一间距问题与第二间距问题）。由此他们首次一举跃过 $0.162$，证明了 $\mu(\frac{1}{2}) \le \frac{9}{56} = 0.160714\dots$，并奠定了此后近四十年全部 $\zeta(\frac{1}{2}+it)$ 亚凸纪录（直至 Bourgain 2017 的 $13/84$）的共同骨架。

## 3. 核心定理、边界与定量结果

- **临界线亚凸主定理**：对一切 $\varepsilon > 0$，无条件成立
  $$\zeta\!\left(\tfrac{1}{2} + it\right) \ll_\varepsilon (|t| + 1)^{9/56 + \varepsilon}, \qquad \frac{9}{56} = 0.1607142857\dots$$
- **完整 $\mu(\frac{1}{2})$ 亚凸指数阶梯（精确有理全序）**：
  $$\frac{1}{4}\;(\text{凸性}) > \frac{1}{6}\;(\text{Weyl 1921}) > \frac{35}{216}\;(\text{Kolesnik 1982}) > \frac{139}{858}\;(\text{Kolesnik 1985}) > \mathbf{\frac{9}{56}}\;(\text{BI 1986}) > \frac{89}{560}\;(\text{Watt 1989}) > \frac{89}{570}\;(\text{Huxley 1993}) > \frac{32}{205}\;(\text{Huxley 2005}) > \frac{13}{84}\;(\text{Bourgain 2017}) > 0\;(\text{Lindelöf}).$$
  其中 Bombieri–Iwaniec 相对 Weyl 净省 $\frac{1}{6} - \frac{9}{56} = \frac{1}{168}$，相对 Kolesnik (1982) 净省 $\frac{1}{756}$；此后三十年在同一框架内由 Bourgain (2017) 借解耦理论推进至 $\frac{13}{84} = 0.154762\dots$（再省恰好 $\frac{1}{168}$）。
- **双大筛法不等式（Double Large Sieve，核心解析引擎）**：对有界实向量序列 $|x_m| \le X$、$|y_n| \le Y$ 及任意复系数 $a_m, b_n$，一维情形可给出显式 Fejér–sinc 常数界
  $$\left|\sum_{m, n} a_m b_n e(x_m y_n)\right|^2 \le \frac{\pi^4}{4}\left(XY + \frac{1}{4}\right)\left(\sum_{|x_m - x_{m'}| \le \frac{1}{2Y}} |a_m a_{m'}|\right)\left(\sum_{|y_n - y_{n'}| \le \frac{1}{2X}} |b_n b_{n'}|\right).$$
  这一工具将振荡双线性形式精确解耦为两端各自的**近重合（spacing）计数**！

## 4. 关键方法机制与本仓工具库衔接

1. **Bombieri–Iwaniec 四步引擎**：
   - **切片与局部有理逼近**：由近似函数方程将 $\zeta(\frac{1}{2}+it)$ 归约至长度 $N \asymp t^{1/2}$ 的指数和 $\sum_{n \sim N} e(f(n))$，再把 $N$ 拆为长度 $M$ 的短弧；在每条短弧上用有理数 $a/q$ 逼近 $f''(n_0)/2$ 并泰勒展开至三次项；
   - **局部 Poisson 求和（van der Corput B 过程）**：对每条短弧执行 Poisson 求和，得到带高斯和与三次相位修正的对偶和；
   - **双大筛法解耦**：利用上述 Double Large Sieve 把所有短弧上的系数矢量与有理逼近参数矢量分离；
   - **第一 / 第二间距问题与五阶矩**：利用 $\mathrm{SL}(2, \mathbb{Z})$ 矩阵变换与 Farey 弧间距控制第一间距问题（连分数参数近重合），结合同卷姊妹篇（pp. 473–486）的指数和五阶均值估计控制第二间距问题，最优化弧长 $M$ 即得 $9/56$。
2. **与本仓 Lean 4 工具库的衔接**：
   - `DIPoissonSummationKit`、`DIHybridLargeSieveKit` 与 `SparseFourierSpacingKit` 分别在纯 Mathlib 层承接 Poisson 求和、混合大筛法与稀疏傅里叶间距估计模块，为今后将双大筛法及间距能量模块形式化提供直接地基。

## 5. 已知勘误、边界局限与排雷警示

- **历史顺序防错警示**：Huxley 的 $32/205$（2005）与 Bourgain 的 $13/84$（2017）均**晚于**本文（1986）并建立在本文的 Bombieri–Iwaniec 架构之上；撰写指数阶梯时切勿把 $32/205$ 误置于 $9/56$ 之前！
- **姊妹篇配套与技术简化**：本文需与同卷紧随的 Bombieri–Iwaniec 姊妹篇 *Some mean-value theorems for exponential sums*（*Ann. SNS Pisa* 13(3), 1986, 473–486, OpenAlex `W2294362590`）合读；此外 Huxley & Watt (1988) 曾指出并修补/简化原证明中部分技术步骤，现代工程复现应优先对照 Huxley (1996) 专著 *Area, Lattice Points, and Exponential Sums*。
- **非显式常数与与二元哥猜的距离**：亚凸界 $9/56$ 距 Lindelöf $0$ 仍有巨大鸿沟，且本身为非显式渐近界（`constants_effective: false`）；同时即使完整 Lindelöf 猜想也不足以直接跨越二元哥猜的逐点障碍（`B11`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`OpenAlex: W2604327308` + 姊妹篇 `W2294362590` 核对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §5 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex 实时核验书目元数据（`W2604327308`，被引 144 次，确认无官方 Crossref DOI）、与 Huxley 专著 / Bourgain (2017) 亚凸指数谱系的交叉核对，以及纯标准库 Python 对完整 $\mu(\frac{1}{2})$ 精确有理阶梯、自证显式常数一维双大筛法不等式与 Riemann–Siegel 二进 $\zeta$ 多项式的独立复算；未对 1986 年原刊 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 5]`）**：
  - **精确有理亚凸阶梯断言**：严格验证 `1/4 > 1/6 > 35/216 > 139/858 > 9/56 (=0.160714) > 89/560 > 89/570 > 32/205 > 13/84 > 0`，并精确核验净差 `1/6 - 9/56 = 1/168`、`35/216 - 9/56 = 1/756`、`139/858 - 9/56 = 31/24024`、`9/56 - 13/84 = 1/168`；
  - **一维双大筛法显式不等式实测**：在两组非平凡点列（等距有理网格 `M=N=61, X=Y=6` 及弯曲幂次相位 `M=N=60, X=Y=6`）上精确验证 $|S|^2 \le \frac{\pi^4}{4}(XY + \frac{1}{4}) C_X(a) C_Y(b)$，且双大筛法上界严格击败平凡界（`< 0.5 * triv^2`），实测振荡相消比 `|S|/triv = [0.0166, 0.0117]`，相对双大筛法上界占比 `|S|/DLS = [0.0342, 0.0233]`；
  - **二进 $\zeta$ 多项式基准**：在 $t = 1000, 5000, 20000$ 与 $N = \lfloor \sqrt{t/(2\pi)} \rfloor$ 处实测 $|S(N, t)| / t^{9/56} = [0.380, 0.193, 0.062]$，远低于 $t^{9/56}$ 与凸性界 $t^{1/4}$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 临界线 $\sigma = 1/2$ 一致亚凸增长阶表述清晰严谨；
  - `log_and_boundary_terms`: `PASS` — $t^\varepsilon$ 吸收对数幂次与短弧边界切分尺度一致；
  - `sign_and_parity`: `PASS` — 双大筛法非负重合计数与指数阶梯全序无误；
  - `effectiveness_clarity`: `CAVEAT` — 原文含非显式 $t^\varepsilon$ 常数，不可直接用于有限高度显式计算；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件指数和几何方法，无循环假设；
  - `scaling_edge_cases`: `PASS` — $N \asymp t^{1/2}$ 主尺度与双大筛法 $XY + 1/4$ 零尺度退化项完整无漏；
  - `citation_and_errata`: `CAVEAT` — 须与同卷姊妹篇（pp. 473–486）配套且注意 Huxley–Watt (1988) 简化修正，原刊无官方 DOI；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 5]` 全部断言通过。

## 7. L3 正文与源码获取指引

- OpenAlex 书目记录：`https://openalex.org/W2604327308`（*Ann. Scuola Norm. Sup. Pisa Cl. Sci.* (4) 13 (1986), no. 3, 449–472；同卷姊妹篇 pp. 473–486 见 OpenAlex `W2294362590`）
- 关联经典谱系：[`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md) · [`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md) · [`jutila-1977-zero-density-l-functions`](./jutila-1977-zero-density-l-functions.md) · [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)
- 版权提示：1986 年 *Ann. Scuola Norm. Sup. Pisa* 期刊文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
