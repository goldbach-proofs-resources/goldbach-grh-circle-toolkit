# Zero-Free Regions for Dirichlet $L$-Functions, and the Least Prime in an Arithmetic Progression (`heath-brown-1992-linnik-constant`)

## 1. 元信息与适用定位

- **规范 ID**：`heath-brown-1992-linnik-constant`（L1 索引：[`heath-brown-1992-linnik-constant.json`](../index.d/heath-brown-1992-linnik-constant.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（74 页林尼克常数里程碑长文）
- **作者与出处**：D. R. Heath-Brown，*Proceedings of the London Mathematical Society* (3) 64 (1992), no. 2, 265–338（`DOI: 10.1112/plms/s3-64.2.265` · `OpenAlex: W2078645706`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（融合光滑 Graham 权、Burgess/Stepanov 无零点改进与锐化版 Deuring–Heilbronn 排斥，一举将林尼克常数 $L$ 压低至 $5.5$，确立了现代无条件 $L$-函数零点排斥分析的标杆；须注意原文未给出显式前导常数 $C$，且指数 5.5 后来被 Xylouris 沿用同框架微调至 $L \le 5$）
- **核心假设**：无条件（`unconditional`）；因 Deuring–Heilbronn 排斥彻底绕开 Siegel 零点非有效性，隐含常数原则有效（`constants_effective: true`），但原文未算具体数值前导常数
- **关联本仓障碍与模块**：`B11-beyond-grh-zero-conjectures` · `DirichletLRealNonvanishingKit`、`DirichletLRightHalfPlaneKit`、`ZetaZeroDensityKit`、`ZeroFreeLogDerivBoundKit`

## 2. 核心问题与一页导读

在 Yuri Linnik 于 1944 年创立林尼克定理（[`linnik-1944-least-prime-ap`](./linnik-1944-least-prime-ap.md)）证明存在有效绝对常数 $L$ 使任意既约剩余类 $a \pmod q$ 中的最小素数满足 $p(a, q) \ll q^L$ 之后，数论界展开了长达半个世纪的林尼克常数压缩长跑：潘承洞 (1957/1958) 首次算出 $L \le 5448$，陈景润 (1965: $777$；1979: $17$)、Jutila (1977: $80$)、陈景润–刘健民 (1989: $13.5$) 等不断刷新，但进入 1990 年代前始终卡在两位数或接近 10 的量级。

1992 年，D. R. Heath-Brown 在 *Proc. London Math. Soc.* 发表了这篇 74 页的鸿篇巨制，从根源上重构了林尼克定理的全部三大技术支柱——无零点区域、无对数零点密度与 Deuring–Heilbronn 异常零点排斥——并首次在显式公式核函数中引入**光滑 Graham 权**替代传统 Selberg/Linnik 粗糙截断权，一举将林尼克常数大幅削减逾半至
$$L \le 5.5 = \frac{11}{2}!$$
这一飞跃堪称解析数论显式优化的巅峰范本：近二十年后 Xylouris (2009/2011) 仍完全沿用 Heath-Brown 1992 架构，仅通过进一步细化核函数与计算机辅助常数优化才将其微调至 $5.18$ 及 $5$。

## 3. 核心定理、边界与定量结果

- **林尼克常数 $L \le 5.5$ 主定理**：对任意正整数 $q \ge 1$ 及任意满足 $\gcd(a, q) = 1$ 的整数 $a$，等差数列 $n \equiv a \pmod q$ 中的最小素数 $p(a, q)$ 无条件满足
  $$p(a, q) \ll q^{5.5},$$
  其中隐含常数原则上完全有效可计算（不依赖无效的 Siegel 定理 [`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)）。
- **林尼克常数历史压缩阶梯**：
  $$5448\;(\text{Pan}) > 777\;(\text{Chen 1965}) > 80\;(\text{Jutila 1977}) > 17\;(\text{Chen 1979}) > 13.5\;(\text{Chen–Liu 1989}) > \mathbf{5.5}\;(\text{Heath-Brown 1992}) > 5.18\;(\text{Xylouris 2011 AA}) > 5\;(\text{Xylouris 2011 PhD}) > 2\;(\text{GRH 指数}).$$
  单篇论文即实现 $\frac{13.5}{5.5} = \frac{27}{11} \approx 2.45\times$ 的跨越式降幅！
- **三大配套显式解析改进**：
  1. 借助 Burgess 特征和界与 Stepanov 方法收紧 $q$-方面无零点区域；
  2. 给出当时最锐利的近 $\sigma = 1$ 无对数零点密度常数 $N^*(\sigma, Q, T) \ll (Q^2 T)^{c(1-\sigma)}$；
  3. 给出显著加宽的 Deuring–Heilbronn 异常零点排斥公式（当存在靠近 $1$ 的实 Siegel 零点 $\beta_1$ 时，其余全部零点被强力推离直线 $\operatorname{Re}(s)=1$）。

## 4. 关键方法机制与本仓工具库衔接

1. **光滑 Graham 权 + Burgess/Stepanov + 排斥二分法的协同**：
   - 传统 Linnik / Gallagher 证明在显式公式中使用分段线性或 Selberg 筛权，对零点虚部衰减和主项效率均有损耗；Heath-Brown 改用平滑化的 Graham 权（对应优化后的线性/Selberg 二次核），在 Mellin 变换域内极大压低了非主零点的权重；
   - 在 $q$-方面无零点区域与无对数零点密度中嵌入 Burgess 特征和估计及 Stepanov 代数技巧，同时精确量化多个低位零点之间的**互相排斥效应**（不仅排斥 Siegel 零点，还利用复零点间的两两/多点排斥收紧最坏零点构型）；
   - 按「无 Siegel 零点 / 存在 Siegel 零点」精细分档平衡显式常数，最终在 $x = q^{5.5}$ 处锁死主项严格大于全部非平凡零点余项之和。
2. **与本仓 Lean 4 工具库的衔接**：
   - `DirichletLRealNonvanishingKit` 与 `DirichletLRightHalfPlaneKit` 形式化了 Dirichlet $L$-函数实轴与右半平面解析基础；
   - `ZetaZeroDensityKit` 与 `ZeroFreeLogDerivBoundKit` 承接零点密度与无零点对数导数界，与 [`linnik-1944-least-prime-ap`](./linnik-1944-least-prime-ap.md) 及 [`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md) 共同构成等差数列素数下界谱系。

## 5. 已知勘误、边界局限与排雷警示

- **后续 Xylouris 改进至 $L \le 5$**：Triantafyllos Xylouris 基于本文架构进一步精细优化，将纪录推进至 $L \le 5.18$（*Acta Arith.* 150, 2011）与 $L \le 5$（2011 波恩博士论文）；在 GRH 下则有 $p(a, q) \ll (\varphi(q)\log q)^2$（指数 $2 + \varepsilon$），而 Heath-Brown (1978) 猜想真实界为 $O(q \log^2 q)$。
- **原则有效但未算前导数值常数 $C$**：尽管本文彻底免疫 Siegel 零点非有效性（`constants_effective: true`），但 1992 年论文仅给出渐近形式 $p(a, q) \ll q^{5.5}$ 而未计算显式前导常数 $C$ 或有效起步阈值 $q_0$，工程显式上界不可盲目令 $C = 1$（虽然实测对所有 $q \le 100$ 甚至 $C = 0.07$ 都绰绰有余！）。
- **适用定位边界**：林尼克型定理解决的是「单剩余类存在至少一个素数」，而非二元哥猜所需的单点卷积主项，不能绕开 `B09`/`B11` 的零点方差瓶颈。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.1112/plms/s3-64.2.265` · `OpenAlex: W2078645706` + 与 [`linnik-1944-least-prime-ap`](./linnik-1944-least-prime-ap.md) 交叉校对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §6 全量最小素数扫描）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W2078645706`，被引 275 次）、与 [`linnik-1944-least-prime-ap`](./linnik-1944-least-prime-ap.md) 及 Iwaniec–Kowalski Ch. 18 的交叉核对，以及纯标准库 Python 对全部模长 $2 \le q \le 100$、全部 $3{,}043$ 个本原剩余类最小素数 $p(a, q)$ 的穷举实测；未对 74 页付费原 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 6]`）**：
  - **精确林尼克常数阶梯断言**：严格验证 `5448 > 777 > 80 > 17 > 13.5 > 5.5 > 5.18 > 5 > 2`，以及单篇压缩比 `13.5 / 5.5 == Fraction(27, 11)`；
  - **全量 $3{,}043$ 个既约剩余类穷举扫描（$2 \le q \le 100$）**：对全部 $\sum_{q=2}^{100}\varphi(q) = 3{,}043$ 个类求出精确最小素数 $p(a, q)$：**0 例外**违反 $p(a, q) < q^{5.5}$（实测最大比值 `max p(a,q)/q^5.5 = 0.0663`，甚至连 GRH 尺度 $q^2$ 亦零例外，最大比值 `max p(a,q)/q^2 = 0.7778`）；
  - **极值见证**：$2 \le q \le 100$ 中最大最小素数为 $p(44, 97) = 1{,}499$；最大经验指数 $\log p(a, q)/\log q = 1.829$（取在 $p(4, 5) = 19$），在 $q \ge 10$ 上最大经验指数为 `1.807`（取在 $p(12, 13) = 103$），远低于无条件 $5.5$ 与 GRH 的 $2$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对全部 $q \ge 1$ 及 $\gcd(a, q) = 1$ 一致成立；
  - `log_and_boundary_terms`: `PASS` — 无对数零点密度与 Deuring–Heilbronn 排斥量纲准确；
  - `sign_and_parity`: `PASS` — 最小素数存在性与光滑筛权正性无符号歧义；
  - `effectiveness_clarity`: `CAVEAT` — 常数原则有效（免疫 Siegel 非有效性），但 1992 原文未算出前导数值常数 $C$；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，无循环假设；
  - `scaling_edge_cases`: `PASS` — 小 $q$ 与大 $q$ 及 Siegel 零点分档全覆盖；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误（并注明 Xylouris 2011 后续改进至 5）；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 6]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / Wiley *Proc. London Math. Soc.*）：`https://doi.org/10.1112/plms/s3-64.2.265`
- OpenAlex 书目记录：`https://openalex.org/W2078645706`
- 关联等差数列素数谱系：[`linnik-1944-least-prime-ap`](./linnik-1944-least-prime-ap.md) · [`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md) · [`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md) · [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)
- 版权提示：1992 年 *Proc. London Math. Soc.* 版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
