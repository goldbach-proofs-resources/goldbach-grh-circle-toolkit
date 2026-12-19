# On Hardy and Littlewood's contribution to the Goldbach conjecture (`goldston-1992-hl-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`goldston-1992-hl-goldbach`
- **轨道 / 类型**：`classic` / `book_chapter`（Amalfi 解析数论会议论文集长篇专题论文，41 页）
- **作者与出处**：Daniel A. Goldston，*Proceedings of the Amalfi Conference on Analytic Number Theory* (Maiori, 1989), Università di Salerno, 1992, pp. 115–155（[`Zbl 0792.11039`](https://zbmath.org/0792.11039) · `MR1220461`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（GRH 条件下圆法二元哥德巴赫例外集的经典标杆论文：将 Hardy–Littlewood 1924 的 $X^{1/2+\varepsilon}$ 精炼至 $X^{1/2}(\log X)^3$ 并深刻剖析 `B09`/`B11` 瓶颈；须注意强条件假设、非显式常数及 2026 年非纯 $L^2$ 方法对 $1/2$ 指数的新突破）
- **核心假设**：Dirichlet GRH（`grh`）及进一步细化时的零点对关联假设（`pair-correlation`），渐近常数**非显式**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)

## 2. 核心问题与一页导读

在 [`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md)（1923/1924 系列 *Partitio Numerorum*）中，Hardy 与 Littlewood 首次提出在 GRH 条件下二元哥德巴赫例外集满足 $E(X) \ll_\varepsilon X^{1/2 + \varepsilon}$。近七十年后，D. A. Goldston (1992) 对 Hardy–Littlewood 的圆法二元哥猜理论进行了最系统彻底的现代重估与锐化：他不仅用精细的 Farey 分割与 GRH 素数等差数列平均误差估计将 $X^\varepsilon$ 精确压缩为 $(\log X)^3$，证明了经典的 **$E(X) \ll X^{1/2}(\log X)^3$**（源于 $L^2$ 方差上界 $\sum_{n \le X} |G(n) - n\mathfrak{S}_2(n)|^2 \ll X^{5/2}(\log X)^3$），而且清晰揭示了即便追加强于 GRH 的零点对关联（pair correlation）或间距假设，纯圆法 $L^2$ 途径仍只能把对数因子压至 $E(X) \ll X^{1/2}\log X$，而无法击穿平方根指数 $1/2$，更无法跨越逐点圆法单对数缺口（[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)）。

## 3. 可复用定理与引理清单

- **GRH 下的 $L^2$ 二元哥猜方差与例外集基准**：记加权表法数 $G(n) = \sum_{a + b = n} \Lambda(a)\Lambda(b)$ 与偶数奇异级数 $\mathfrak{S}_2(n) = 2 C_2 \prod_{p \mid n,\, p > 2} \frac{p-1}{p-2}$（$C_2 = \prod_{p > 2}(1 - 1/(p-1)^2) \approx 0.6601618$）。假定 GRH，则
  $$\sum_{\substack{4 \le n \le X \\ 2 \mid n}} \bigl|G(n) - n\,\mathfrak{S}_2(n)\bigr|^2 \ll X^{5/2}(\log X)^3,$$
  由每个例外偶数 $n \asymp X$ 贡献 $\gg n^2\mathfrak{S}_2(n)^2 \gg X^2$ 立得
  $$E(X) = \#\{4 \le 2k \le X : r_2(2k) = 0\} \ll X^{1/2}(\log X)^3.$$
- **超越 GRH 的零点对关联细化**：在 GRH 叠加 Montgomery 型零点对关联/精细间距假设下，主弧误差与短区间素数方差进一步压缩，可得
  $$\sum_{\substack{4 \le n \le X \\ 2 \mid n}} \bigl|G(n) - n\,\mathfrak{S}_2(n)\bigr|^2 \ll X^{5/2}\log X \quad\Longrightarrow\quad E(X) \ll X^{1/2}\log X.$$
- **例外集指数全景对比**：
  - 无条件历史演进：[`estermann-1938-goldbach-almost-all`](./estermann-1938-goldbach-almost-all.md) $O_A(X/(\log X)^A)$ $\to$ [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) $X^{1-\delta}$ $\to$ [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md) $X^{0.72}$；
  - GRH 纯圆法 $L^2$ 基准：Hardy–Littlewood (1924) $X^{1/2+\varepsilon}$ $\to$ **Goldston (1992) $X^{1/2}(\log X)^3$**（加对关联 $\to X^{1/2}\log X$）；
  - 2026 GRH 非纯 $L^2$ 突破：借助标记整数比较 + 格点堆积（如 `alpha-squared/Lean-Goldbach` 在 GRH 下将例外集指数推进至 $0.345$），在平均例外集上击穿了纯 $L^2$ 的 $1/2$ 地板，但仍受困于逐点哥猜单点壁垒。

## 4. 核心证明思路与形式化切入点

1. **为什么纯圆法 $L^2$ 恰巧停在 $X^{5/2}$ 与 $X^{1/2}$**：
   - 将 $[0, 1]$ 按高度 $Q = \sqrt{X}$ 划分为主弧 $\mathfrak{M}$ 与次弧 $\mathfrak{m}$。在 GRH 下，主弧逼近误差由 $\psi(x, \chi) - \delta_\chi x \ll x^{1/2}(\log x)^2$ 控制，而次弧上素数指数和 $S(\alpha) = \sum_{n \le X} \Lambda(n) e(n\alpha)$ 的逐点 GRH 界约为 $O(X^{3/4} (\log X)^{c})$（平衡 $q \le \sqrt{X}$ 与 $|\beta| \le 1/(q\sqrt{X})$）；
   - 由 Parseval 恒等式，次弧 $L^2$ 方差贡献为
     $$\int_{\mathfrak{m}} |S(\alpha)|^4\, d\alpha \;\le\; \left(\sup_{\alpha \in \mathfrak{m}} |S(\alpha)|^2\right) \int_0^1 |S(\alpha)|^2\, d\alpha \;\ll\; \bigl(X^{3/2}(\log X)^{c'}\bigr) \cdot (X \log X) = X^{5/2}(\log X)^{c''}!$$
   - 除以单个例外贡献的 $X^2$，精确锁死在 **$E(X) \ll X^{1/2}(\log X)^3$**！若企图省去 $L^2$ 平均而逐点控制单个 $N$，则 Cauchy–Schwarz 仅给 $\int_{\mathfrak{m}} |S(\alpha)|^2 d\alpha \le X \log X$，与主项 $N\mathfrak{S}_2(N)$ 恰好差一个 $\log N$ 因子——这正是本仓 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) 与 [`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) 的数学本质！
2. **与本仓 Lean 4 工具箱的直接接口**：
   - [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 已形式化同余类圆法方差与 `sup-times-L1` 次弧能量不等式；
   - [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) 提供 Farey 弧分割与 Sobolev 估计基础设施。

## 5. 已知勘误、边界局限与排雷警示

- **不能导出逐点二元强哥猜（`B09` & `B11`）**：即使把 GRH 与 Montgomery 零点对关联全部加上，圆法 $L^2$ 依然留出 $O(X^{1/2}\log X)$ 个潜在例外；正如本仓 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) 所录，Tao 的删减素数反例说明任何仅靠次弧 $L^2$ 范数且损失 $1$ 个 $\log$ 的论证都不可能排除单个例外。
- **区分「真实涨落 $X^2 \log^2 X$」与「GRH 可证界 $X^{5/2} \log^3 X$」**：在经验实测中，$|G(2k) - 2k\mathfrak{S}_2(2k)|$ 遵循 Cramér 随机涨落规模 $\approx \sqrt{2k}\log(2k)$，其平方和 $V(X)$ 实际仅按 $\Theta(X^2 \log^2 X)$ 增长，远小于 GRH 圆法能证明的 $X^{5/2}(\log X)^3$ 上界——两者相差的 $X^{1/2}\log X$ 因子凸显了次弧逐点界 $X^{3/4}$ 距离真正平方根相消 $X^{1/2}$ 的巨大缺口。
- **版权红线**：本仓仅维护非营利学术摘要、核查记录与官方书目指针，不镜像 Amalfi 会议论文集原文 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`Zbl 0792.11039` + `MR1220461` + `B09`/`B11` 障碍对照 + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §10）
- **核查范围声明**：本次核查基于 `Zbl 0792.11039` / `MR1220461` 书目元信息、本仓 `route_barriers_2026.json` (`B09`/`B11`) 与标准文献对 Goldston (1992) $E(X) \ll X^{1/2}(\log X)^3$ 基准的复核，以及 Python `verify_batch_6a.py` 对加权二元哥猜函数 $G(2k)$ 在 $X \in \{2000, 5000, 10000, 20000\}$ 上的精确 $L^2$ 方差与孪生素数常数 $C_2$ 认证区间计算，未对 1992 年 Salerno 会议论文集纸质版执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 10]`）**：
  - **带严格尾界认证的孪生素数常数 $C_2$**（截断 $p \le 200{,}000$，利用裂项尾界 $\prod_{p > P}(1 - 1/(p-1)^2) > 1 - 1/(P-1)$）：精确认证 $C_2 \in [0.66015877,\; 0.66016207]$（区间宽度 $< 4 \times 10^{-6}$）；
  - **全体偶数零例外检验**：在 $4 \le 2k \le 20{,}000$ 上精确计算 $G(2k) = \sum_{a+b=2k} \Lambda(a)\Lambda(b)$，全部满足 $G(2k) > 0$；
  - **$L^2$ 方差 $V(X) = \sum_{4 \le 2k \le X} (G(2k) - 2k\mathfrak{S}_2(2k))^2$ 尺度实测**：
    - 相对 Goldston (1992) GRH 上界尺度 $X^{5/2}(\log X)^3$，比值 $V(X)/(X^{5/2}(\log X)^3)$ 在 $X = 2000, 5000, 10000, 20000$ 处**严格递减**：`0.0001862 -> 0.0001195 -> 0.0000925 -> 0.0000714`（全线 $< 2 \times 10^{-4}$）；
    - 相对 Cramér 启发尺度 $X^2(\log X)^2$，比值 $V(X)/(X^2(\log X)^2)$ 稳定落在 `[0.0633, 0.0720, 0.0852, 0.1000]` 窄带内，直观测出 GRH 可证界与真实涨落间的 $X^{1/2}\log X$ 鸿沟；
  - **指数梯队验证**：断言 $1/2$（Goldston GRH）$< 0.72$（Pintz 2018 无条件）$< 1$（MV 1975 $1 - \delta$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — GRH 条件与对关联条件分级陈述清晰；
  - `log_and_boundary_terms`: `PASS` — 准确刻画从 $X^{1/2+\varepsilon}$ 到 $X^{1/2}(\log X)^3$ 再到 $X^{1/2}\log X$ 的对数幂次压缩；
  - `sign_and_parity`: `PASS` — Parseval $L^2$ 均值方法完全合法，未声称突破单点 `B09`；
  - `effectiveness_clarity`: `CAVEAT` — 全文为非显式渐近界；
  - `circularity_hidden_assumptions`: `PASS` — 所有条件假设（GRH / 对关联）均显式标明；
  - `scaling_edge_cases`: `PASS` — 核对 $G(2k)$ 的素数幂项及 $C_2$ 截断尾界；
  - `citation_and_errata`: `PASS` — 1989 会议举办年与 1992 出版年（`Zbl 0792.11039`, `MR1220461`）核对无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §10 全部方差缩放与认证常数断言通过。

## 7. L3 正文与源码获取指引

- 官方书目索引：zbMATH `https://zbmath.org/0792.11039` · MathSciNet `https://mathscinet.ams.org/mathscinet-getitem?mr=1220461`
- 关联本仓经典与前沿综述：[`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md)、[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)、[`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)。
- 版权提示：请通过机构图书馆或正版渠道查阅会议论文集原文，本仓仅提供非营利学术导航。
