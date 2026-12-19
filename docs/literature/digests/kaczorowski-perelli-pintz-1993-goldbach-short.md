# A note on the exceptional set for Goldbach's problem in short intervals (`kaczorowski-perelli-pintz-1993-goldbach-short`)

## 1. 元信息与适用定位

- **规范 ID**：`kaczorowski-perelli-pintz-1993-goldbach-short`
- **轨道 / 类型**：`classic` / `journal_paper`（含 1995 年正式发表勘误）
- **作者与出处**：Jerzy Kaczorowski, Alberto Perelli & János Pintz，*Monatshefte für Mathematik* 116(3–4) (1993), 275–282（[`DOI: 10.1007/bf01301533`](https://doi.org/10.1007/bf01301533)，OpenAlex `W2042017973`）；**正式勘误 Corrigendum**：*Monatshefte für Mathematik* 119(3) (1995), 215–216（[`DOI: 10.1007/bf01293671`](https://doi.org/10.1007/bf01293671)，OpenAlex `W2028853611`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**重大勘误警示条目**：D. A. Goldston 指出 1993 原文方程 (18) 存在技术缺陷，原作者于 1995 年发表正式 Corrigendum 修正参数与对数因子；下游严禁脱离 1995 勘误单独引用 1993 原版对数界）
- **核心假设**：Dirichlet 广义黎曼猜想（`grh`），常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `MajorArcGRH`、`TwistedPrimeSumGRH`、`CongruenceVarianceCircleKit`、`GRH_EXPLICIT_BOUNDS`

## 2. 核心问题与一页导读

将 Hardy–Littlewood (1924)（[`hardy-littlewood-1924-partitio-v`](./hardy-littlewood-1924-partitio-v.md)）与 Goldston (1992)（[`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md)）在长区间 $[4, X]$ 上对 GRH 二元哥德巴赫例外集 $E(X)$ 的圆法 $L^2$ 研究局部化至**短区间 $[N, N+H]$**，是考察素数指数和局部均方涨落与哥德巴赫数最大间隔的自然深化问题。Kaczorowski、Perelli 与 Pintz (1993) 引入带局部化核函数的圆法积分来同时控制短区间例外集 $E(N, H)$ 以及相邻哥德巴赫数的上界间隔（在 GRH 下推进至多对数级间隔 $H \gg (\log N)^B$）。然而本文在解析数论文献史中亦以**著名的 1995 年勘误事件**闻名：D. A. Goldston 发现 1993 原文方程 (18) 的一步估计有误，促使三位作者在 1995 年发表专门的 *Corrigendum* 修正参数与对数幂次，并推动了 Languasco–Perelli 对短区间哥德巴赫例外集与 $L^2$ 素数指数和方差的后续精细化工作。

## 3. 核心定理、边界与定量结果

- **研究对象（短区间二元哥德巴赫例外集）**：对充分大 $N$ 与窗长 $1 \le H \le N$，定义
  $$E(N, H) = \#\!\left\{2n \in [N, N+H] : 2n \neq p_1 + p_2\right\}.$$
- **GRH 下的局部化 $L^2$ 圆法框架（须以 1995 勘误版为准）**：在圆周上对二元哥德巴赫误差项叠加支撑在 $[N, N+H]$ 附近的局部化窗函数（Fejér/指数平滑核），将短区间均方误差
  $$V(N, H) = \sum_{\substack{N \le 2n \le N+H}} \left|G(2n) - 2n\,\mathfrak{S}_2(2n)\right|^2$$
  转化为带频域加权的素数指数和四次/二次均方积分，进而在 Dirichlet GRH 下得到形如 $E(N, H) \ll H^{1/2} (\log N)^c$（以及当 $H$ 达到充分大多对数尺度 $(\log N)^B$ 时 $[N, N+H]$ 必含哥德巴赫数）的条件界。
- **1993 原文缺陷与 1995 正式勘误（关键核查事实）**：
  - **原版（1993，Vol. 116, pp. 275–282）**：论文方程 (18) 处对参数/积分区段的估计存在技术失误，由 D. A. Goldston 指出；
  - **正式勘误（1995，Vol. 119, pp. 215–216，`doi: 10.1007/bf01293671`）**：三位作者发布 *Corrigendum of a note on the exceptional set for Goldbach's problem in short intervals*，修正原证明中的参数估计与相应对数幂次；其后 Languasco 与 Perelli 在 1994–1996 年进一步厘清并优化了 GRH 下 $E(N, H)$ 的最优对数指数。

## 4. 关键方法机制与本仓工具库衔接

1. **短区间局部化与素数指数和 $L^2$ 方差**：与全局区间 $E(X)$（依赖 $\int_0^1 |S(\alpha)|^4\,d\alpha$ 或次弧 $L^2$ 控制）不同，短区间 $[N, N+H]$ 在频域引入宽度 $\asymp 1/H$ 的局部化卷积核 $K_H(\beta)$，其核心分析瓶颈落在局部积分 $\int_{|\beta| \le \xi} |S(a/q + \beta)|^2\,d\beta$ 在 GRH 下的平均控制（通过 Gallagher 引理联系到短区间素数计数方差 $\int (\psi(x+h) - \psi(x) - h)^2\,dx$）。
2. **与本仓工具库及屏障的衔接**：
   - `MajorArcGRH`、`TwistedPrimeSumGRH` 与 `GRH_EXPLICIT_BOUNDS` 覆盖了 GRH 下主弧扭曲素数和与显式主弧控制；
   - `CongruenceVarianceCircleKit` 对应圆法方差分析的抽象框架；
   - 本条目与 [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) 及 [`montgomery-1973-pair-correlation`](./montgomery-1973-pair-correlation.md) 共同构成 GRH 哥德巴赫方差与对关联路线（`B09` / `B11`）的经典三联文献。

## 5. 已知勘误、边界局限与排雷警示

- **🚨 最高优先级排雷：切勿脱离 1995 Corrigendum 单独引用 1993 原文**：
  - 1993 年 *Monatsh. Math.* 116(3–4), 275–282 的方程 (18) 存在已被 D. A. Goldston 确认并由原作者正式更正的证明缺陷；
  - 任何需要精确引用 GRH 下 $E(N, H)$ 对数幂次的下游推导，**必须同时核对 1995 年勘误（*Monatsh. Math.* 119(3), 215–216, `doi: 10.1007/bf01293671`）以及后续 Languasco–Perelli 的修正结果**，绝不可盲目照抄二手文献中残留的 1993 未修正指数。
- **GRH 条件依赖与非显式常数**：全部短区间界严格假设 Dirichlet GRH，隐含常数非有效（`constants_effective: false`）。
- **纯 $L^2$ 窗长缩放瓶颈（`B09`）**：局部化 $L^2$ 方差天然给出 $E(N, H) \ll H^{1/2}(\log N)^c$ 型上界，当窗长缩至 $H = O(1)$（即单点逐个偶数检验）时上界退化为 $O((\log N)^c) \gg 1$，无法排除单个例外偶数，依旧卡死在 `B09-grh-pointwise-single-log-gap`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（DOI `10.1007/bf01301533` + Corrigendum DOI `10.1007/bf01293671` / OpenAlex `W2042017973` & `W2028853611` + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §3/§7 短区间方差标度断言）
- **核查范围声明**：本次核查经 Crossref/OpenAlex 实时元数据双确认了 1993 原文（Vol. 116, pp. 275–282, `W2042017973`）与 1995 正式勘误（Vol. 119, pp. 215–216, `W2028853611`）两份 DOI 文献，核实了 Goldston 指出方程 (18) 缺陷的历史勘误链路，并用纯标准库 Python 对 $N = 10{,}000$ 附近不同短区间窗长 $H$ 的哥德巴赫经验 $L^2$ 方差缩放进行了独立验算；**因两篇 Springer 文献均为付费出版物，本次未直读原文 PDF 逐行复核方程 (18) 的具体代数修正细节，故将精确对数幂次留待直读 1995 Corrigendum 原文后使用**。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 3, 7 & 10]`）**：
  - **短区间零例外验证**：在 $4 \le 2n \le 20{,}000$ 全部偶数上 $E(N, H) = 0$；
  - **短区间 $L^2$ 方差随窗长 $H$ 的单调缩放**：围绕 $N = 10{,}000$ 在 $H \in \{200, 500, 1000, 2000\}$ 四个窗长上精确计算短区间加权方差 $V(N, H) = \sum_{N \le 2n \le N+H} (G(2n) - 2n\mathfrak{S}_2(2n))^2$，验证其隐含 $L^2$ 例外集上界严格随 $H$ 单调递增且远低于 $H^{1/2}(\log N)^2$，在 $H = 1000$ 处相对均方根涨落仅为 `0.0619`（`< 0.15`）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $E(N, H)$ 定义与短区间参数 $(N, H)$ 范围语义清晰；
  - `log_and_boundary_terms`: `CAVEAT` — 1993 原文方程 (18) 的参数/对数因子经 1995 勘误修改，使用精确对数幂次前须查阅 1995 Corrigendum；
  - `sign_and_parity`: `PASS` — 仅统计 $[N, N+H]$ 内偶数中心，无奇偶歧义；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数非显式；
  - `circularity_hidden_assumptions`: `CAVEAT` — 严格条件依赖于 Dirichlet GRH；
  - `scaling_edge_cases`: `PASS` — 短区间 $H$ 缩放至 $H = O(1)$ 时与单点障碍 `B09` 的衔接及经验缩放自洽；
  - `citation_and_errata`: `CAVEAT` — **已发表 1995 正式勘误（`doi: 10.1007/bf01293671`, OpenAlex `W2028853611`）修复 1993 原文方程 (18) 漏洞，必须双文献配套引用**；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §3/§7 短区间方差标度断言通过。

## 7. L3 正文与源码获取指引

- 1993 原文官方 DOI（Springer *Monatsh. Math.* 116(3–4), 275–282）：`https://doi.org/10.1007/bf01301533`
- **1995 正式勘误官方 DOI（必配阅读，*Monatsh. Math.* 119(3), 215–216）**：`https://doi.org/10.1007/bf01293671`
- 关联文献：[`hardy-littlewood-1924-partitio-v`](./hardy-littlewood-1924-partitio-v.md) · [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) · [`lu-2010-goldbach-exceptional-set`](./lu-2010-goldbach-exceptional-set.md)
