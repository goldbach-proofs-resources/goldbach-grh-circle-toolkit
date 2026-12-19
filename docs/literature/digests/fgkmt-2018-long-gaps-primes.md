# Long gaps between primes (`fgkmt-2018-long-gaps-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`fgkmt-2018-long-gaps-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Kevin Ford, Ben Green, Sergei Konyagin, James Maynard, Terence Tao，*Journal of the American Mathematical Society* **31** (2018), no. 1, 65–105（`DOI: 10.1090/jams/876` · `arXiv:1412.5029v3` · `OpenAlex: W2964307401`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（21 世纪解析数论与概率组合交汇的巅峰里程碑，一举将 Rankin 1938 保持 76 年的最大素数间隙下界提升整整一个 $\log_3 X$ 因子并解决 Erdős \$10,000 悬赏问题；须注意隐含常数非有效且渐近门槛极高，且极值间隙与正密度间隙分属不同问题）
- **核心假设**：无条件（`unconditional`）；常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B03-gpy-symmetric-truncation` · `SelbergSieveKit`、`SmoothMoebiusKit`、`ExplicitChebyshevMertensKit`；上游承接 [`maynard-2016-dense-clusters-primes`](./maynard-2016-dense-clusters-primes.md)，下游直连 2026 前沿 [`openai-2026-large-prime-gaps-density`](./openai-2026-large-prime-gaps-density.md) 与 [`openai-2026-jacobsthal-quadratic-bound`](./openai-2026-jacobsthal-quadratic-bound.md)

## 2. 核心问题与一页导读

记 $G(X) := \max_{p_{n+1} \le X} (p_{n+1} - p_n)$ 为不超过 $X$ 的相邻素数最大间隙。自 Rankin (1938) 借助光滑数与剩余类覆盖证得 $G(X) \ge (c + o(1)) \frac{\log X \log_2 X \log_4 X}{(\log_3 X)^2}$ 以来，尽管常数 $c$ 历经数十年微调（直至 Pintz 1997 的 $2e^\gamma$），增长阶却整整 **76 年寸步未进**——Paul Erdős 为此开出其生平最高额的 **\$10,000 悬赏**，征求将常数 $c$ 替换为趋于无穷的函数。

2014 年 8 月，Ford–Green–Konyagin–Tao 与 James Maynard 几乎同时独立攻克了 Erdős 悬赏问题；随后五位作者联手撰成这篇 JAMS 2018 集大成之作，在 Maynard–Tao 多维筛的基础上引入一个以 **Rödl 啃食法（Rödl nibble）**证明的 **Pippenger–Spencer 广义超图覆盖定理**，一举把分母中整整一个 $\log_3 X$ 因子削去，证得无条件最优纪录 $G(X) \gg \frac{\log X \log_2 X \log_4 X}{\log_3 X}$。

## 3. 核心定理、边界与定量结果

- **主定理（FGKMT 2018，解决 Erdős \$10,000 悬赏）**：对所有充分大的 $X$，无条件成立
  $$G(X) = \max_{p_{n+1} \le X} (p_{n+1} - p_n) \gg \frac{\log X \log\log X \log\log\log\log X}{\log\log\log X}.$$
  与 Rankin (1938) 的 $\frac{\log X \log_2 X \log_4 X}{(\log_3 X)^2}$ 相比，净增长比值精确等于
  $$\frac{F_{\mathrm{FGKMT}}(X)}{R_{\mathrm{Rankin}}(X)} = \log_3 X = \log\log\log X \xrightarrow{X \to \infty} \infty.$$
- **广义超图覆盖与剩余类筛选主机制**：给定由小素数筛除后的剩余集合 $Q$（长度约 $y \asymp \frac{x \log x \log_3 x}{\log_2 x}$），借助素数集合 $P$ 中的随机等差覆盖族 $\{a_p + p\mathbb{Z}\}$，通过广义 Pippenger–Spencer 超图覆盖定理覆盖掉 $Q$ 中绝大多数元素，仅留极稀疏余集再用预留素数逐点覆盖，最终由中国剩余定理构造出长度为 $y$ 的连续合数区间。
- **衍生推论（`arXiv:1412.5029v3` 与 JAMS 正式版）**：
  - 同等量级的 Jacobsthal 函数下界（素数阶乘 $P(x)$ 互素数的最大连续间隙），直接启发 2026 前沿 [`openai-2026-jacobsthal-quadratic-bound`](./openai-2026-jacobsthal-quadratic-bound.md)；
  - 算术级数中最小素数下界的对应推论（`v3` 修订版新增于引言）以及将 Cor. 4 中集合 $P', Q'$ 放宽为任意整数集的推广。

## 4. 关键方法机制与本仓工具库衔接

1. **「光滑数筛除 + 多维 Selberg 筛 + Rödl 啃食超图覆盖」三联架构**：
   - **第一阶段（Rankin 光滑数预筛）**：先用极小素数和中等素数按适当剩余类筛除区间 $[1, y]$ 中所有 $z$-光滑数以外的大部分整数，将待覆盖剩余集缩减为由素数与小光滑乘积构成的稀疏集合（衔接 [`tenenbaum-2015-analytic-probabilistic-nt`](./tenenbaum-2015-analytic-probabilistic-nt.md) 的光滑数估计）；
   - **第二阶段（Maynard–Tao 多维筛构造高重度随机等差超边）**：调用 [`maynard-2016-dense-clusters-primes`](./maynard-2016-dense-clusters-primes.md) 的多维筛权重，对中等素数 $p$ 选取概率分布使单个剩余类 $a_p \bmod p$ 同时命中多个待覆盖素数点（打破 Rankin 每次仅贪心覆盖 1 个点的瓶颈！）；
   - **第三阶段（Rödl 啃食法超图覆盖）**：利用五作者推广的 Pippenger–Spencer 覆盖定理，分多轮独立随机抽样「啃食」超图顶点，在保证低共度（codegree）条件下高效覆盖几乎全部剩余顶点，从而省下完整的 $\log_3 X$ 因子。
2. **与本仓工具库及 2026 前沿衔接**：
   - 本仓 `SelbergSieveKit`、`SmoothMoebiusKit` 与 `ExplicitChebyshevMertensKit` 覆盖了上述第一、二阶段的初等与筛法地基；
   - 本文是 2026 年前沿条目 [`openai-2026-large-prime-gaps-density`](./openai-2026-large-prime-gaps-density.md)（研究超过 $C\log p_n$ 的大间隙具有正下密度）和 [`openai-2026-jacobsthal-quadratic-bound`](./openai-2026-jacobsthal-quadratic-bound.md) 的直系学术先驱。

## 5. 已知勘误、边界局限与排雷警示

1. **极高的非有效渐近门槛**：因为 $\log_4 X$ 增长极其缓慢（甚至在 $\log_2 X = 1000$ 即 $X = e^{e^{1000}}$ 时 $\log_3 X \approx 6.91,\ \log_4 X \approx 1.93$），且 Rödl 啃食法与 Bombieri–Vinogradov 均值定理均含非有效常数，本文定理属于纯渐近结构突破，切勿误用于在 $X \le 10^{20}$ 等可计算范围预测具体最大间隙（例如 $X = 10^5$ 内实际最大间隙为 $p=31397$ 之后的 $72$，merit 达 $72/\log 31397 \approx 6.95$）。
2. **极值间隙 vs 正密度间隙**：本文证得的是极大值 $G(X) = \max_{p_{n+1}\le X}(p_{n+1}-p_n)$ 的发散下界（只需找到稀疏出现的极端合数块），并不自动给出任意固定 $C > 0$ 时 $\{n : p_{n+1}-p_n > C\log p_n\}$ 的正下密度；两者机制不同，不可混为一谈。
3. **与二元哥德巴赫问题的方向差异**：大素数间隙通过中国剩余定理制造「极长全合数段」（局部压制素数），而二元哥猜要求固定 $2N$ 的对称素数对非空；尽管共享多维筛语言，但受 `B03` 限制不能反向用于二元哥猜下界。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 审计（`DOI: 10.1090/jams/876` · `arXiv:1412.5029v3` · `OpenAlex: W2964307401` + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 独立复算）
- **核查范围声明**：本次核查基于实时校验的 JAMS 2018 / OpenAlex `W2964307401` 与 `arXiv:1412.5029v3` 元数据及摘要，核对了主定理与 v3 修订说明，并在 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 完成了 FGKMT 对比 Rankin 精确增长比值与 $10^5$ 内全量素数间隙扫描；**未逐页审读 41 页 JAMS 正文中的 Rödl 啃食法超图覆盖全部概率不等式细节**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4A & §4B）**：
  - 对数域精确验证 $F_{\mathrm{FGKMT}}(X)/R_{\mathrm{Rankin}}(X) = \log_3 X$ 在 $\log_2 X \in \{10, 100, 1000\}$ 处严格单调递增（在 $\log_2 X = 1000$ 处达到 `6.9078`）；
  - 全量筛出 $100{,}000$ 以内全部素数（$\pi(100{,}000) = 9592$），验证精确最大相邻间隙为 **`72`**，唯一出现于素数 $p = 31397$ 与 $31469$ 之间（归一化 merit $= 72 / \log 31397 = 6.9535$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确限定充分大 $X$ 下的渐近下界 $\gg$；
  - `log_and_boundary_terms`: `PASS` — 四重迭代对数 $\frac{\log X \log_2 X \log_4 X}{\log_3 X}$ 阶数与 Rankin 对比精确无误；
  - `sign_and_parity`: `PASS` — 剩余类覆盖制造连续合数段，无奇偶性误用；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数与起始阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，依赖项（BV、多维筛、超图覆盖）均已闭环；
  - `scaling_edge_cases`: `CAVEAT` — $\log_4 X$ 极慢增长导致渐近优势仅在天文尺度显现，已在 §5 提示；
  - `citation_and_errata`: `PASS` — JAMS 31 (2018) 正式发表版（OpenAlex 在线优先年份 2017）与 `arXiv:1412.5029v3` 一致；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §4 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/1412.5029` · `https://arxiv.org/e-print/1412.5029` · `https://arxiv.org/pdf/1412.5029.pdf`
- JAMS 正式出版页：`https://doi.org/10.1090/jams/876`
- 上下游关联文献：[`maynard-2016-dense-clusters-primes`](./maynard-2016-dense-clusters-primes.md) · [`openai-2026-large-prime-gaps-density`](./openai-2026-large-prime-gaps-density.md) · [`openai-2026-jacobsthal-quadratic-bound`](./openai-2026-jacobsthal-quadratic-bound.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算记录。
