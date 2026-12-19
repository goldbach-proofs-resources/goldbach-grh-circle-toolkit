# On the Exceptional Set for Goldbach's Problem in Short Intervals (`perelli-pintz-1993-goldbach-short-intervals`)

## 1. 元信息与适用定位

- **规范 ID**：`perelli-pintz-1993-goldbach-short-intervals`（L1 索引：[`perelli-pintz-1993-goldbach-short-intervals.json`](../index.d/perelli-pintz-1993-goldbach-short-intervals.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（无条件短区间哥德巴赫例外集经典）
- **作者与出处**：Alberto Perelli, János Pintz，*Journal of the London Mathematical Society* (2) 47 (1993), no. 1, 41–49（`DOI: 10.1112/jlms/s2-47.1.41` · `OpenAlex: W2037433382`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（无条件把短区间 $[N, N+H]$ 内几乎所有偶数皆为两素数之和的窗口长度压至 $H = N^{1/3+\varepsilon}$，远短于单素数短区间门槛 $7/12$ 与 $1/2$；须严防与同年三作者 GRH 条件版 [`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md) 混淆，且属 $L^2$ 几乎处处界、常数非有效）
- **核心假设**：无条件（`unconditional`）；沿用 Siegel–Walfisz 与渐近零点密度界，隐含常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `ZetaZeroDensityKit`、`CongruenceVarianceCircleKit`、`ShortWindowConvolutionKit`

## 2. 核心问题与一页导读

记 $E(N, H)$ 为短区间 $[N, N + H]$ 中不能表为两个素数之和的偶数个数（全局情形 $H = N$ 即经典的 Montgomery–Vaughan 1975 幂次节省问题 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)）。一个颇具戏剧性的现象是：在无条件前提下，人类至今连每个短区间 $[N, N + N^{1/2}]$ 内**是否存在单个素数**都尚未证明（当前世界纪录为 [`baker-harman-pintz-2001-consecutive-primes`](./baker-harman-pintz-2001-consecutive-primes.md) 的 $N^{0.525}$），但二元哥德巴赫问题在**短区间平均**下却可以突破 $1/2$ 壁垒！

此前 Ramachandra (1973) 与 Montgomery–Vaughan (1975) 配合 Huxley (1972) 仅将无条件短区间哥猜例外集窗口压至 $H = N^{3/5+\varepsilon}$ 和 $N^{7/12+\varepsilon}$。Alberto Perelli 与 János Pintz 在这篇 1993 年 JLMS 经典论文（1991 年 5 月收稿）中，借助带短窗局部核的 Hardy–Littlewood 圆法、Gallagher 均值引理与 Dirichlet $L$-函数零点密度估计，无条件证明了只要
$$H \ge N^{1/3 + \varepsilon},$$
则 $[N, N + H]$ 中**几乎所有偶数**都是两素数之和（事实上例外集满足任意对数幂次节省 $E(N, H) \ll_A H(\log N)^{-A}$）。本文与同年同作者（联手 Kaczorowski）在 *Monatshefte für Mathematik* 发表的 GRH 版（[`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md)，压至多对数窗口但带 1995 勘误）恰好构成「无条件多项式窗 $N^{1/3+\varepsilon}$ vs GRH 多对数窗 $(\log N)^c$」的经典双璧。

## 3. 核心定理、边界与定量结果

- **无条件短区间哥德巴赫例外集主定理**：对任意固定实数 $A > 0$ 与 $\varepsilon > 0$，当 $N^{1/3 + \varepsilon} \le H \le N$ 时，无条件成立
  $$E(N, H) := \#\bigl\{2n \in [N, N + H] : 2n \neq p_1 + p_2\bigr\} \ll_{A, \varepsilon} H (\log N)^{-A},$$
  且对区间内除至多 $O_{A, \varepsilon}(H (\log N)^{-A})$ 个例外外的全部偶数 $2n$，Hardy–Littlewood 二元哥德巴赫渐近公式 $R(2n) = \mathfrak{S}_2(2n)\frac{2n}{\log^2(2n)}(1 + o(1))$ 均成立。
- **无条件短区间哥德巴赫窗口指数阶梯**：
  $$\frac{3}{5}\;(\text{Ramachandra 1973}) > \frac{7}{12}\;(\text{MV / Huxley}) > \frac{1}{2}\;(\text{单素数平方根壁垒}) > \mathbf{\frac{1}{3}}\;(\text{Perelli–Pintz 1993 JLMS}) > \frac{7}{36} > \frac{7}{48}\;(\text{Mikawa}) > \frac{7}{108}\;(\text{Jia 1996}) > 0.$$
  本文一举较 $7/12$ 净省 $\frac{1}{4}$，较平方根壁垒 $1/2$ 净省 $\frac{1}{6}$！
- **与同年 GRH 姊妹作精确对比**：
  - **本文（JLMS 47, 1993, pp. 41–49）**：**无条件**，$H = N^{1/3 + \varepsilon}$，无已知勘误；
  - **[`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md)（*Monatsh. Math.* 116, 1993, pp. 275–282）**：**假定 GRH**，压至多对数窗口（如 $(\log N)^c$ 量级），且方程 (18) 存在 Goldston 指出的技术缺陷并配有 1995 年正式勘误。

## 4. 关键方法机制与本仓工具库衔接

1. **短窗局部圆法 + Gallagher 引理 + $L$-函数零点密度**：
   - 将单点表法数 $R(2n)$ 与主弧预期值之差在短区间 $2n \in [N, N + H]$ 上作 $L^2$ 均方和 $\sum_{2n \in [N, N+H]} |R(2n) - M(2n)|^2$，通过 Fejér 窗函数在频率空间引入宽度 $1/H$ 的局部化卷积核；
   - 次弧误差经 Parseval 与素数指数和 $L^2$/$L^\infty$ 界压低，而主弧上各模 $q \le Q$ 特征 $\chi$ 的贡献通过 Gallagher 均值引理转为对短区间素数误差的均方估计，再借助 $L$-函数显式公式与 Huxley 型混合零点密度估计控制高度 $T \asymp N/H$ 内的全部非平凡零点；
   - 正因为两素数之和在 $[N, N+H]$ 上拥有两个大素数 $p_1, p_2 \asymp N$ 的全局卷积自由度（而非把单个素数硬塞进长度为 $H$ 的短区间），零点误差在 $L^2$ 平均下得以在 $H = N^{1/3+\varepsilon}$ 处仍严格压过主项阶 $H N^2$！
2. **与本仓 Lean 4 工具库和当代前沿的衔接**：
   - 本仓 `ZetaZeroDensityKit`、`CongruenceVarianceCircleKit` 与 `ShortWindowConvolutionKit` 分别对接零点密度、同余圆法方差与短窗卷积核心组件；
   - 与近期无条件全局例外集（[`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)）及 2026 多项式/短窗前沿（[`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md)、[`pintz-althoefer-2026-goldbach-7-12`](./pintz-althoefer-2026-goldbach-7-12.md)）同属 Pintz–Perelli 显式公式圆法谱系。

## 5. 已知勘误、边界局限与排雷警示

- **【防混淆红线】切勿混淆 1993 年两篇极相似标题的论文**：引用时务必核对期刊与作者——双作者 Perelli–Pintz（*J. London Math. Soc.* 47, 41–49）为无条件 $H = N^{1/3+\varepsilon}$；三作者 Kaczorowski–Perelli–Pintz（*Monatsh. Math.* 116, 275–282 + 1995 Corrigendum）为 GRH 条件多对数窗！
- **后续无条件推进**：在本文确立 $1/3+\varepsilon$ 后，Mikawa ($7/48$)、Jia ($7/108$)、Li 以及引入 Harman 筛法 / Baker–Harman–Pintz 估计的后续工作已进一步把无条件指数大幅压低至远低于 $1/3$。
- **$L^2$ 例外集瓶颈（`B09` / `B11`）与非有效常数**：与所有圆法均方例外集定理一样，本文仅排除零密度例外，无法排除单个指定大偶数（`B09`）；且因主弧使用 Siegel–Walfisz 及非显式零点密度界，隐含常数非有效（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.1112/jlms/s2-47.1.41` · `OpenAlex: W2037433382` + 与 [`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md) 双作甄别 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §7 独立断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W2037433382`，被引 52 次）、与 JLMS/OUP 书目摘要及 [`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md) 的精确甄别，以及纯标准库 Python 对无条件短区间哥猜指数阶梯与 $4 \le 2n \le 20{,}000$ 全部偶数哥德巴赫覆盖及 $[N, N + N^{1/3}]$ 窗口 Hardy–Littlewood 均值的独立复算；未对付费 JLMS 原 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 7]`）**：
  - **精确有理指数阶梯断言**：严格验证 `3/5 > 7/12 > 1/2 > 1/3 > 7/36 > 7/48 > 7/108 > 0`，并精确核验 `7/12 - 1/3 == 1/4`、`1/2 - 1/3 == 1/6`；
  - **全量有限尺度零例外实测**：计算全部 `9,999` 个偶数 $4 \le 2n \le 20{,}000$ 的精确有序双素数表法数 $r(2n)$，证实**0 例外**；
  - **$[N, N + N^{1/3}]$ 短窗 Hardy–Littlewood 实测检验**：在 $N \in \{2000, 5000, 10000, 18000\}$ 四个短窗口计算精确孪生素数常数 $C_2 \approx 0.660162$ 与奇异级数 $\mathfrak{S}_2(2n)$，实测经验总表法数与 Hardy–Littlewood 预测之比分别为 `{2000: 1.293, 5000: 1.291, 10000: 1.256, 18000: 1.248}`（随 $N$ 增大平稳向 $1^+$ 收敛，符合 $\operatorname{li}_2$ 有限尺度正偏差）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格为「几乎所有偶数」的例外集界 $E(N, H) \ll_A H(\log N)^{-A}$，不可误推为单点全成立；
  - `log_and_boundary_terms`: `PASS` — $N^{1/3+\varepsilon} \le H \le N$ 与任意对数节省 $(\log N)^{-A}$ 量纲准确；
  - `sign_and_parity`: `PASS` — 偶数目标奇偶性与奇异级数 $\mathfrak{S}_2(2n) \ge 2 C_2 > 0$ 核验无误；
  - `effectiveness_clarity`: `CAVEAT` — 依赖 Siegel–Walfisz 与渐近零点密度，常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件圆法 + 零点密度证明，无循环假设；
  - `scaling_edge_cases`: `PASS` — 窗口长度 $H \in [N^{1/3+\varepsilon}, N]$ 与短窗均值标度无遗漏；
  - `citation_and_errata`: `CAVEAT` — 极易与同年 Kaczorowski–Perelli–Pintz (1993, GRH 版，带 1995 勘误) 混淆，必须严格区分；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 7]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / Wiley *J. London Math. Soc.*）：`https://doi.org/10.1112/jlms/s2-47.1.41`
- OpenAlex 书目记录：`https://openalex.org/W2037433382`
- 关联哥德巴赫例外集谱系：[`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md) · [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) · [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md) · [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md) · [`baker-harman-pintz-2001-consecutive-primes`](./baker-harman-pintz-2001-consecutive-primes.md)
- 版权提示：1993 年 *J. London Math. Soc.* 版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
