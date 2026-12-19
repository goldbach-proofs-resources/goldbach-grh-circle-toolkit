# Quantitative Gowers uniformity of the primes in intervals of length $X^{5/8+\varepsilon}$ (`teravainen-2026-gowers-primes-5-8`)

## 1. 元信息与适用定位

- **规范 ID**：`teravainen-2026-gowers-primes-5-8`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Joni Teräväinen，`arXiv:2610.03707v2`（2026-10-22，52 pp., minor corrections；v1 于 2026-10-02 发布）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次在短区间 $H \ge X^{5/8+\varepsilon}$ 上为素数减去 Siegel 修正模型建立定量拟多项式 Gowers $U^k$ 范数省项界，凭借四变量无权角点直接非交换 Type II 逆定理攻克维数依赖瓶颈；须注意系 2026.10 未评审前沿预印本、常数 $c(k,\varepsilon)$ 非有效，且受限于 `B12` 无法解决二元哥德巴赫）
- **核心假设**：无条件（`unconditional`）；常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B12-green-tao-and-moments` · `PARITY_BARRIERS_AND_2026_ROUTES`；紧密关联 [`green-tao-2008-primes-ap`](./green-tao-2008-primes-ap.md)、[`mpptw-2026-higher-uniformity-mobius`](./mpptw-2026-higher-uniformity-mobius.md) 与 [`heath-brown-1982-generalized-vaughan`](./heath-brown-1982-generalized-vaughan.md)

## 2. 核心问题与一页导读

将 [`green-tao-2008-primes-ap`](./green-tao-2008-primes-ap.md) 的素数高阶一致性（Gowers $U^k$ 范数抵消）同时向**短区间局部化**与**定量省项**双向推进，是当代加性组合与解析数论交汇处的核心难题。在此之前，两条路线各自止步于半途：在全区间 $[1, X]$ 上，Leng (2024) 与 Tao–Teräväinen 借助 Leng–Sah–Sawhney 拟多项式逆定理获得了定量拟多项式省项 $\|\Lambda - \widetilde{\Lambda}_w\|_{U^k[X]} \ll_k \exp(-(\log w)^{c_k})$；而在短区间 $(X, X+H]$ 上，Matomäki–Shao–Tao–Teräväinen（MSTT）虽将长度由 Matomäki–Shao 的 $X^{2/3+\varepsilon}$ 压缩至 $H \ge X^{5/8+\varepsilon}$，却只能给出**纯定性**界 $o_{w\to\infty}(1) + o_{X\to\infty;w}(1)$——因为 MSTT 的非交换 Type II 幂零序列（nilsequence）证明使用子群分解与维数下降，强行插入 Leng–Sah–Sawhney 逆定理后维数依赖会失控。

Joni Teräväinen (2026, `arXiv:2610.03707v2`) 通过设计一套全新的**高效非交换 Type II 逆定理**（将 Leng 高效等分布定理直接施于四变量无权角点序列 $(g(ab), g(a'b), g(ab'), g(a'b')) \in G^4$，从而实现按有界步长 $s \le k-1$ 下降而非按大维数 $D$ 下降！），首次同时强化了上述两条路线，在 $H \ge X^{5/8+\varepsilon}$ 短区间上为全体 $k \ge 2$ 建立**定量拟多项式 Gowers $U^k$ 一致性界**。这一突破不仅可为有限复杂度短区间素数线性构型提供任意对数幂误差省项，更是 Richter–Teräväinen（`arXiv:2610.03417v1`）证明**移位素数 $\mathbb{P}-1$ 包含无穷多和积构型 $\{x, x+y, xy\}$** 不可或缺的定量核心输入。

## 3. 核心定理、边界与定量结果

以下全部定义、参数与定理均直接核验自 `arXiv:2610.03707v2` HTML 原文 §§1–3.1：

- **Cramér 模型与 Siegel 修正模型**：令 $P(w) = \prod_{p \le w} p$，定义 Cramér 模型 $\Lambda_w(n) = \frac{P(w)}{\varphi(P(w))}\mathbf{1}_{(n, P(w))=1}$。若存在导子 $q \le w$ 的原实特征 $\chi$ 及其水平 $w$ Siegel 零点 $\beta \ge 1 - c_0/\log w$（由 Landau–Page 定理至多一对），定义 Siegel 修正模型
  $$\widetilde{\Lambda}_w(n) = \Lambda_w(n)\bigl(1 - \chi(n) n^{\beta-1}\bigr),$$
  否则取 $\widetilde{\Lambda}_w = \Lambda_w$。
- **Theorem 1.1（短区间定量 Gowers 一致性主定理）**：设整数 $k \ge 2$，$\varepsilon > 0$，置 **$a_k = 2^{-k-2}$**（例如 $a_2 = 1/16,\ a_3 = 1/32$）。存在常数 $c = c(k, \varepsilon) > 0$，使得对一切满足
  $$2 \le X^{5/8+\varepsilon} \le H \le X, \qquad 2 \le w \le \exp\!\bigl((\log X)^{1/10}\bigr)$$
  的参数，成立
  $$\|\Lambda - \widetilde{\Lambda}_w\|_{U^k(X, X+H]} \ll_{k,\varepsilon} w^{-a_k} + \exp\!\bigl(-(\log X)^c\bigr).$$
- **短区间指数演进梯队（精确有理位置）**：
  $$\underbrace{\frac{7}{12}}_{\text{Huxley 短区间素数}} < \underbrace{\frac{3}{5}}_{\text{MPPTW 2026 定性/线性 }\mu} < \underbrace{\frac{5}{8}}_{\text{本文定量 }U^k\text{ 拟多项式}} < \underbrace{\frac{2}{3}}_{\text{Matomäki–Shao}} < \underbrace{\frac{3}{4}}_{\text{经典 Type II}}.$$
  其中 $\frac{5}{8}$ 恰好是 $\frac{7}{12}$ 与 $\frac{2}{3}$ 的**精确算术中点**（$\frac{2}{3} - \frac{5}{8} = \frac{5}{8} - \frac{7}{12} = \frac{1}{24}$），而距同月 5 日后发布的 [`mpptw-2026-higher-uniformity-mobius`](./mpptw-2026-higher-uniformity-mobius.md)（$H \ge X^{3/5+\varepsilon}$）仅差 $\frac{1}{40}$。
- **核心下游应用（§1.1）**：
  1. 有限复杂度短区间仿射线性素数构型 $\sum_{\mathbf{n} \in (X, X+H]^d} \Lambda(L_1(\mathbf{n}))\cdots\Lambda(L_k(\mathbf{n}))$ 的局部–整体渐近公式可获得任意对数幂次误差省项；
  2. 与 Florian Richter 合作（`arXiv:2610.03417v1`），证明移位素数集合 $\mathbb{P} - 1$ 包含无穷多和积模式 $\{x, x+y, xy\}$（定性 $o(1)$ 界无法胜任，必须依赖本文定量省项）。

## 4. 关键方法机制与本仓工具库衔接

1. **三项原创技术突破（§1.2 概览 + §3 定量幂零输入）**：
   - **起点**：将 Leng–Sah–Sawhney 拟多项式逆定理（Lemma 3.9）应用于 1-有界函数 $(\Lambda - \widetilde{\Lambda}_w)/(2\log X)$，再经高效竖直傅里叶约化（Lemma 3.10）和 [`heath-brown-1982-generalized-vaughan`](./heath-brown-1982-generalized-vaughan.md) 恒等式分解为 Type I、Type $I_2$ 与 Type II 相关性；
   - **突破 (1) 局部低步长分解的拼接（Concatenation）**：Type I（线性缩放 $g(a(r_a + q_a n))$，Lemma 4.2）与 Type $I_2$（双曲线二次路径 $g((m_{b,q}+nq)(n_{b,q}-nb))$，Lemma 4.4）在每个外层参数处由 Leng 高效等分布定理得到低步长因子分解，本文首次建立将其拼接为单一全局低步长分解 $g = \varepsilon g_* \gamma$ 且可控复杂度的定量引理；
   - **突破 (2) 四变量无权角点直接非交换 Type II 逆定理**：对双线性 Type II 和经 Cauchy–Schwarz 消去算术系数后，直接把 Leng 等分布定理作用于四重积群 $G^4$ 上的多项式序列 $(g(ab), g(a'b), g(ab'), g(a'b'))$ 及竖直特征 $\Xi = (\xi, -\xi, -\xi, \xi)$，利用水平特征线性组合 $\lambda_{1,j}+\lambda_{2,j}$ 与 $\lambda_{1,j}+\lambda_{3,j}$ 及换位子消失条件，直接导出**步长严格下降（step descent，$s \to s-1$）**，绕开维数 $D \le (\log X)^{c'}$ 失控；
   - **突破 (3) 含 Siegel 修正的定量交换 Type II 估计（§6）**：结合高/低频切分与短区间算术级数估计封口交换情形，迭代降至步长 0 导出矛盾。
2. **与本仓工具库及障碍体系衔接**：
   - 直接对应本仓 `B12-green-tao-and-moments` 与 `PARITY_BARRIERS_AND_2026_ROUTES`：本篇展示了 2026 年高阶一致性路线能走到的最远定量前沿（短至 $X^{5/8+\varepsilon}$ 的全部有限复杂度模式），同时也清晰界定了其与二元哥德巴赫（无穷复杂度/奇偶受阻）的本质鸿沟；
   - 与五日后同作者参与发布的 [`mpptw-2026-higher-uniformity-mobius`](./mpptw-2026-higher-uniformity-mobius.md)（`arXiv:2610.09567v1`）构成 2026.10 双璧：MPPTW 将短区间长度压至 $X^{3/5+\varepsilon}$（线性相位任意对数幂省项），本文则在 $X^{5/8+\varepsilon}$ 给出全 $U^k$ 拟多项式省项。

## 5. 已知勘误、边界局限与排雷警示

1. **【2026.10 未评审前沿预印本与 AI 辅助声明】**：本文为 `arXiv:2610.03707v2`（2026-10-22，52 页，未经同行评审）；作者在 §1.3 透明声明使用 ChatGPT 辅助了部分陈述的初稿起草与文字润色，所有数学论证均由作者审阅并承担全责。引用与跟进须维持月度版本追踪。
2. **【非有效常数与极慢增长门槛】**：Theorem 1.1 中 $c(k,\varepsilon) > 0$ 与 $\ll_{k,\varepsilon}$ 均非有效（源自 Leng–Sah–Sawhney 逆定理指数 $A_k$）；并且 $w \le \exp((\log X)^{1/10})$ 增长极其缓慢——例如即使在 $X = 10^{100}$ 时，$w_{\max} = \exp((100\log 10)^{0.1}) \approx 5.60$，此时 $w^{-a_2} = 5.60^{-1/16} \approx 0.90$ 尚接近 1，故定量省项仅在天文尺度 $X$ 下发挥威力。
3. **【`B12` 屏障红线：不能解决二元哥猜】**：Gowers $U^k$ 一致性仅控制有限复杂度线性形式（如短区间 $k$-AP 或三元哥德巴赫），对二元哥德巴赫 $p_1 + p_2 = 2N$（复杂度为 $\infty$）仍无能为力；另对 Möbius 函数 $\mu - \mu_{\mathrm{Siegel}}$ 的同类定量短区间界（§1.1 末尾注记）本文亦留作后续技术细节。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 前沿核查（`arXiv:2610.03707v2` 全文 HTML §§1–3.1 逐式审计 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §7 独立复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2610.03707v2` HTML 原文 §§1–3.1（约 47.4 KB，含 Theorem 1.1、§1.1 应用、§1.2 证明蓝图、§1.3 致谢、§2 光滑/总变差记号及 §3.1 Definitions 3.1–3.11、Lemmas 3.8–3.10），并用纯标准库 Python 复核了短区间指数梯队、定理参数与 $X = 10^5$ 短区间实证；**未读取截断后的 §§4–7（含 Lemmas 4.2/4.4 拼接引理与 §5 四变量非交换 Type II 逆定理完整技术证明）**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §7）**：
  - 精确 `Fraction` 指数梯队断言：$\frac{7}{12} < \frac{3}{5} < \frac{5}{8} < \frac{2}{3} < \frac{3}{4}$，精确中点 $\frac{2}{3} - \frac{5}{8} = \frac{5}{8} - \frac{7}{12} = \frac{1}{24}$，距 MPPTW 差距 $\frac{5}{8} - \frac{3}{5} = \frac{1}{40}$；
  - 定理参数核验：$a_k = 2^{-k-2}$（$a_2 = 1/16, a_3 = 1/32$）；$w_{\max}(10^{100}) = 5.600$；Cramér 归一化因子 $\frac{P(w)}{\varphi(P(w))}$ 在 $w \in \{5, 7, 11, 13\}$ 精确等于 $\frac{15}{4}, \frac{35}{8}, \frac{77}{16}, \frac{1001}{192}$；
  - 短区间 $(10^5, 10^5 + \lfloor 10^{5\cdot 5/8}\rfloor] = (100000, 101333]$（$H = 1333$）实证核验：精确素数个数 $\pi_{\mathrm{short}} = 112$（PNT 期望 $115.8$），$\sum \Lambda(n) = 1296.0$，Cramér 模型 $\sum \Lambda_7(n) = 1338.8$，均紧密贴合区间长度 $H = 1333$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $k \ge 2,\ \varepsilon > 0,\ X^{5/8+\varepsilon} \le H \le X,\ w \le \exp((\log X)^{1/10})$ 量化明确；
  - `log_and_boundary_terms`: `PASS` — 拟多项式 $\exp(-(\log X)^c)$ 与 $w^{-a_k}$ 主项边界及 Siegel 修正项定义严密；
  - `sign_and_parity`: `CAVEAT` — 高阶 Gowers 一致性受限于 `B12` 无法突破奇偶障碍求解二元哥猜；
  - `effectiveness_clarity`: `CAVEAT` — $c(k,\varepsilon)$ 与 $\ll_{k,\varepsilon}$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，Siegel 零点通过 $\widetilde{\Lambda}_w$ 显式吸收无循环；
  - `scaling_edge_cases`: `CAVEAT` — $w_{\max}(X) = \exp((\log X)^{1/10})$ 极慢增长，定量界仅在极大 $X$ 下生效；
  - `citation_and_errata`: `CAVEAT` — 2026.10 未评审 v2 预印本（已记录 §1.3 作者透明声明与月度追踪计划）；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §7 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2610.03707` · `https://arxiv.org/e-print/2610.03707` · `https://arxiv.org/pdf/2610.03707.pdf`
- 同期姊妹文献：[`mpptw-2026-higher-uniformity-mobius`](./mpptw-2026-higher-uniformity-mobius.md)（`arXiv:2610.09567v1`）· [`green-tao-2008-primes-ap`](./green-tao-2008-primes-ap.md) · [`heath-brown-1982-generalized-vaughan`](./heath-brown-1982-generalized-vaughan.md)
- 下游应用（移位素数和积构型）：Richter & Teräväinen，`https://arxiv.org/abs/2610.03417`
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算脚本。
