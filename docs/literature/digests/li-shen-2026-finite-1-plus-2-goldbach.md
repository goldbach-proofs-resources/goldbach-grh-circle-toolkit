# Improved sieve for the finite range of the 1+2 Goldbach problem (`li-shen-2026-finite-1-plus-2-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`li-shen-2026-finite-1-plus-2-goldbach`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Nero Ziyu Li, Zihao Shen，`arXiv:2612.02559v1`（2026-12-01，预印本）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（大幅简化全局 $1+2$ 陈氏定理有限段核验的前沿预印本；纸笔核查用精确有理数证实了 Lemma 2.1 三因子精确抵消、四因子消去 $3c+a=17/16>1$ 及 $\log(4\cdot 10^{18}) > 42.83$ 无缝衔接，但须严格标注其依赖 Alpöge 2026 GRH 定理、$4\cdot 10^{18}$ 有限验算及作者前篇 Zenodo 24603388 高段引理，且未本地编译其外部 Lean 仓）
- **核心假设**：正文 §1 明确调用 Alpöge 2026 GRH 定理（`grh`）及外部有限验算与前篇高段引理（`conditional-other`）；全常数显式有效（`constants_effective: true`）
- **关联障碍与模块**：障碍 `B01-rough-pigeonhole`、`B04-eh-parity-shrink`；模块 [`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`RecentNTPapers2025_2026Survey`](../surveys/RECENT_NT_PAPERS_2025_2026_GOLDBACH.md)

## 2. 核心问题与一页导读

无条件显式陈氏 $1+2$ 定理（[`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)）的起始阈值高达 $e^{e^{32.7}}$，远远无法与 [`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md) 的 $4\cdot 10^{18} \approx e^{42.833}$ 有限二元哥猜计算衔接。借助 2026 年 11 月 Alpöge 的 GRH 证明（[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)），Li 与 Shen 在前作（Zenodo `10.5281/zenodo.24603388`，2026-11-27）中把高段解析起点压低至 $\log N \ge 4600$，但中间有限段 $[42.83, 4600]$ 当时被切割为特判 $[42.83, 43]$ 加 **2,019 个闭区间**（共 2,020 块）。本篇核心突破在于提出**单一固定公式的加权切换筛**，在不分段换权的情况下一次性贯穿整个 $42.83 \le \log N \le 4600$（平滑跨过 $\log N = 43$），得到统一严格正下界，并衔接至全体偶数 $N \ge 4$ 的无平方 $1+2$ 定理（亦服务于 [`guo-li-luo-shen-yan-2026-explicit-1-plus-1-70`](./guo-li-luo-shen-yan-2026-explicit-1-plus-1-70.md)）。

## 3. 核心定理、边界与定量结果

固定指数参数 $a := \frac{3}{32}$、$d := \frac{21}{80}$、$c := \frac{31}{96}$、$b := \frac{65}{192}$、$\theta := \frac{19}{40}$，筛界 $z := N^a$，长因子斜坡权 $h(p) \in [0, 1]$ 在 $N^c$ 以下为 $0$、$N^b$ 以上为 $1$、其间关于 $\log p / \log N$ 线性插值：

- **Lemma 2.1（无平方 $P_2$ 加权筛精确判据）**：对筛后无平方补数 $m = N - t > 1$，未替换前的组合权为
  $$W(m) = 1 - \frac{1}{2}\sum_{\substack{q \mid m \\ q \text{ prime}}}(1 - h(q)) - \frac{1}{4}\sum_{\substack{qrs = m \\ q,r,s \text{ prime}}}\left(1 - \frac{h(q)}{3}\right)h(r)h(s).$$
  - 若 $m$ 有 3 个大于 $z$ 的素因子，6 个有序三元组展开恰好得精确残差 $W(m) = -\frac{1}{2}\prod_{p \mid m}(1 - h(p)) \le 0$；
  - 若 $m$ 有 $\ge 4$ 个大于 $z$ 的素因子，因 $3c + a = \frac{17}{16} > 1$，至多 2 个因子超过 $N^c$，其余 $\ge 2$ 个因子各扣 $1/2$ 令 $W(m) \le 0$。
  - 扣除素数幂、平方与单位贡献后，普通下界减切换上界严格下控无平方 $\Omega(N - p) \le 2$ 的正加权素数和。
- **Theorem 2.3（整个有限段单一筛权一致正下界）**：对一切满足 $42.83 \le \log N \le 4600$ 的偶数 $N$，普通筛下界减切换筛上界严格超过 $0.00030\, N V_N(N^{3/32}) / 6$（由三段衔接覆盖：$[42.83, 90]$ 经 135 区间包络 $\ge 0.000352165717$；$[90, 285]$ 经单积分递推 $\ge 0.412488 - 0.412171 = 0.000317$；$[280, 4600]$ 经单调解析估计 $\ge 0.00031064$）。
- **Theorem 3.2（全局无平方 $1+2$ 陈氏定理）**：拼接 $N \le 4\cdot 10^{18}$（$\log(4\cdot 10^{18}) \approx 42.832826 > 42.83$）、Theorem 2.3 及前篇高段引理（可在 $\log N = 476$ 或直接 $4600$ 处交接），得所有偶数 $N \ge 4$ 均可表为 $p + q$ 或 $p + qr$（$p, q, r$ 为素数且 $q \neq r$）。

## 4. 关键方法机制与本仓工具库衔接

- **Rosser 上下奇偶检验 + Selberg 二次切换 + 首次拒绝积分**：在普通筛中对 $3, 5, 7$ 精确筛除，对 $z < q \le N^d$ 施用带随机化标签 $\tau_p$ 的 Rosser 奇偶检验，对 $N^d < q \le N^b$ 改用带头 $\{3, 5\}$ 的标记 Selberg 二次上界；切换筛则对有序三元组 $qrs$ 施加 $(1 - h(q)/3)h(r)h(s)/4$ 权并在半径 $R = e^{-4}N^{19/80}\frac{1+e^{-25}N^{1/3}}{49/30+e^{-25}N^{1/3}}$ 上用 Selberg 平方上界控制，使 $[90, 285]$ 可化为单一首次拒绝积分递推。
- **本仓模块衔接**：[`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean) 已形式化单权 Chen $1+2$ 筛正性抽象桥（`chen_uniform_weight_sieve_le_p2_card`、`chen_exists_p2_of_uniform_weight_pos`）；另与 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) 及 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 直接对接。

## 5. 已知勘误、边界局限与排雷警示

1. **多环外部依赖（非经典无条件证明）**：正文 §1 明确在 Alpöge 2026 GRH 定理基础上使用 Ramaré (2013)、Schoenfeld (1976) RH 界与 Büthe (2018) 有限界；Theorem 3.2 的全域闭环还依赖 Oliveira e Silva–Herzog–Pardi (2014) $4\cdot 10^{18}$ 有限计算及作者前作 Zenodo `10.5281/zenodo.24603388` 的 $\log N \ge 4600$ 半线定理。若剥离 GRH，无条件显式陈氏阈值仍远离 $4\cdot 10^{18}$。
2. **外部 Lean 仓未本地复验**：正文声明 §2 已在 Lean 中验证（GitHub 仓库 `Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem`），且文末 AI 声明披露 OpenAI Codex 协助了首次拒绝积分推导、Python 验证程序、Lean 端点/裕度形式化与手稿起草；本次核查未克隆编译该外部 Lean 仓。
3. **奇偶屏障边界（`B01` / `B04`）**：本文极佳地统一了 $1+2$ 有限段加权筛，但本质仍在陈氏 $1+2$ 切换筛范式内，不能消去半素数项 $qr$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（`arXiv:2612.02559v1` HTML 核心定理、引理 2.1 与 §3 核查 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确有理代数验算）
- **核查范围声明**：本次核查直接读取了 `arXiv:2612.02559v1` HTML 摘要、§1 主结果、§2.1 完整筛权定义与 Lemma 2.1 证明，以及 §2.2 收口与 §3 全局推论（Theorem 3.2），并用 Python 独立验证了三因子代数恒等式、四因子指数和与端点无缝衔接；**未复算 135 个子区间的逐行数值积分，亦未本地克隆编译作者外部 Lean 仓**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $42.83 \le \log N \le 4600$ 与三段 $[42.83, 90] \cup [90, 285] \cup [280, 4600]$ 并集完整无缺口，且明确界定 $q \neq r$ 无平方约定；
  - `log_and_boundary_terms`: `PASS` — 缺失素因子 $p \mid N$ 的退还分析（$s \le 10/(z-1) < 5/27$，退还 $\ge s/2$）与 $\log(4\cdot 10^{18}) > 42.83272 > 42.83$ 均显式闭合；
  - `sign_and_parity`: `PASS` — 3 因子残差 $-\frac{1}{2}\prod(1-h(p)) \le 0$ 与 $\ge 4$ 因子非正性符号精确；
  - `effectiveness_clarity`: `PASS` — 全部筛参数、半径 $R$、误差阈值 $0.00030$ 全显式有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — 依赖 Alpöge 2026 GRH 底座、外部 $4\cdot 10^{18}$ 验证与前篇 Zenodo 24603388 高段引理；
  - `scaling_edge_cases`: `PASS` — $a < 19/80 < d < c < b < \theta$ 严格递增，$e^{4600} \approx 10^{1997.75}$ 与 $\log N = 476$ / $4600$ 交接自洽；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 v1 预印本（2026-12-01）；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean 仓；但 [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 独立精确断言：$\log(4\cdot 10^{18}) = 42.832826 > 42.83272 > 42.83$，$e^{4600} \approx 10^{1997.75}$，在 $[0, 1]^3$ 上全部 125 组有理三元组精确验证 Lemma 2.1 的 3 因子残差恒等于 $-\frac{1}{2}\prod(1-h_i) \le 0$，验证 $3c + a = 17/16 > 1$ 及三段下界均 $> 0.00030$。

## 7. L3 正文与源码获取指引

- arXiv 主页：`https://arxiv.org/abs/2612.02559`（PDF: `https://arxiv.org/pdf/2612.02559.pdf`，HTML: `https://arxiv.org/html/2612.02559v1`）
- 作者配套 Lean 仓（仅索引不镜像）：`https://github.com/Nero-17/Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem`
- 关联文献：[`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md) · [`guo-li-luo-shen-yan-2026-explicit-1-plus-1-70`](./guo-li-luo-shen-yan-2026-explicit-1-plus-1-70.md) · [`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md)
- **版权红线说明**：arXiv 开放获取预印本；本仓严格遵守非营利公益学术边界与 MIT/Apache-2.0 兼容原则，绝不镜像原文 PDF/TeX 或任何第三方 `.lean` 源码，仅保存官方索引与独立中文纸笔核查摘要。
