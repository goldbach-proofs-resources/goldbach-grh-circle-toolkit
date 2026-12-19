# An Explicit All-Range Reduction for the Linnik--Goldbach Problem with Eighteen Powers of Two (`luo-song-2026-linnik-goldbach-18-powers`)

## 1. 元信息与适用定位

- **规范 ID**：`luo-song-2026-linnik-goldbach-18-powers`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Zhengwang Luo, Xidan Song, Contributors from the Goldbach Open Conjecture Platform, the Zhihu AI4S Community，`arXiv:2611.38910v1`（2026-11-28，预印本，CC BY-NC-SA 4.0）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（前半段参数化二进制桥完全初等严格并已独立形式化入本仓 `BinaryBridgeAndRecentGoldbachKit`；后半段在 $N > H_{18}$ 上为**诚实标注的条件归约**，显式依赖 GRH 与单独声明的高段二阶矩条件 $m_9(N) < 2(1-\varepsilon_N)^2$，不可误作无条件全证毕定理）
- **核心假设**：有限桥仅需有限二元哥猜验证 $\mathcal{G}(4\cdot 10^{18})$（[`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md)）；全范围归约定理 1.2 条件依赖于 GRH（`grh`）+ $\mathcal{G}(4\cdot 10^{18})$ + 显式高段二阶矩假设（`conditional-other`）；全常数显式有效（`constants_effective: true`）
- **关联障碍与模块**：障碍 `B09-grh-pointwise-single-log-gap`；模块 [`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean)、[`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`RieszLinnikGRHKit`](../../../lean/GoldbachCircleToolkit/RieszLinnikGRHKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`RecentNTPapers2025_2026Survey`](../surveys/RECENT_NT_PAPERS_2025_2026_GOLDBACH.md)

## 2. 核心问题与一页导读

经典的 Linnik–Goldbach 纪录（Heath-Brown–Puchta 2002、Pintz–Ruzsa 2003 及 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 的无条件 $K=6$ / GRH 下 $K=5$）均属「对充分大偶数成立」的渐近定理，而把结果推进到**全体偶数 $N \ge 4$** 需要在低段有限计算与高段解析界之间构造无缺口的显式交点。本文针对「两素数加 18 个正 2 的幂」问题（$\mathsf{R}_{18}^+(N)$ 与 $\mathsf{R}_{\le 18}^+(N)$），首先给出纯初等的参数化二进制桥，将 $4\cdot 10^{18}$ 的有限二元哥猜延拓至 $H_{18} = 1{,}208{,}925{,}207{,}928{,}610{,}747{,}318{,}272$（使高段起点即达 $L_N = \lfloor\log_2(N/8)\rfloor \ge 76$）；随后在 $N > H_{18}$ 上引入紧支撑平滑权 $w_N(x) = \sin^2(\pi x / N)\mathbf{1}_{[0,N]}(x)$ 与 $9+9$ 反射不等式，在 RH 下证得显式一阶矩下界，把全体偶数 18 幂表示严格归约为单条显式二阶矩界 $m_9(N) < 2(1 - \varepsilon_N)^2$。

## 3. 核心定理、边界与定量结果

- **Theorem 2.3 & Theorem 1.1（参数化二进制桥）**：设偶数 $B \ge 4$ 满足 $\mathcal{G}(B)$（$[4, B]$ 内全部偶数皆表为两素数之和），整数 $r, E$ 满足 $1 \le r \le E$ 且 $2^E \le B - 4$，令 $H_r(B, E) := B + (2^{r+1} - 2)2^E$。则一切偶数 $2r + 4 \le N \le H_r(B, E)$ 均满足精确 $r$ 幂表示 $\mathsf{R}_r^+(N)$。
  - 取 $B = 4\cdot 10^{18}$、$E = 61$（满足 $2^{61} = 2{,}305{,}843{,}009{,}213{,}693{,}952 \le B - 4 < 2^{62}$）、$r = 18$，得精确交点
    $$H_{18} = 4\cdot 10^{18} + (2^{19} - 2)\cdot 2^{61} = 1{,}208{,}925{,}207{,}928{,}610{,}747{,}318{,}272.$$
  - 于是 $40 \le N \le H_{18}$ 全部满足 $\mathsf{R}_{18}^+(N)$（拆幂至多 17 次，所有最终指数 $\ge 61 - 17 = 44$），$4 \le N \le H_{18}$ 全部满足 $\mathsf{R}_{\le 18}^+(N)$；且对一切 $N > H_{18}$，有 $L_N = \lfloor\log_2(N/8)\rfloor \ge 76$。
- **Theorem 1.2（加权反射全范围归约）**：对 $N > H_{18}$，取紧支撑权 $w_N(x) = \sin^2(\pi x/N)\mathbf{1}_{[0,N]}(x)$（$E_2 = \int_0^N w_N(x)^2\,dx = \frac{3N}{8}$），记
  $$m_9(N) := \frac{1}{2 E_2 L^{18}} \int_{\mathbb{T}} |T_N(\alpha) G_L(\alpha)^9|^2\,d\alpha, \qquad \varepsilon_N := \frac{2\pi^2}{3}\left(\frac{3}{16L} + \frac{9}{2L^2}\right) + \frac{2(\log N)^2}{\pi\sqrt{N}}.$$
  在 GRH、$\mathcal{G}(4\cdot 10^{18})$ 以及高段二阶矩条件 $m_9(N) < 2(1 - \varepsilon_N)^2$（$\forall N > H_{18}$ 偶）下，每个偶数 $N \ge 40$ 满足 $\mathsf{R}_{18}^+(N)$，每个偶数 $N \ge 4$ 满足 $\mathsf{R}_{\le 18}^+(N)$。

## 4. 关键方法机制与本仓工具库衔接

- **二进制拆幂 + 反射正性**：二进制桥（Lemmas 2.1–2.2）利用 $1 \le M \le 2^{r+1}-2 \implies 1 \le \operatorname{popcount}(M) \le r$，再借 $2^a = 2^{a-1}+2^{a-1}$ 补齐至恰好 $r$ 项；高段（§3）利用对称权 $w_N(N-x) = w_N(x)$ 将一素数加 9 幂的分布函数 $f_9$ 经 Cauchy–Schwarz 与反射卷积 $R_{18}(N) = \sum f_9(n)f_9(N-n)$ 关联起来，将下界归结为一阶矩平方除以二阶矩的间隙。
- **本仓直接落地**：本仓纯 Mathlib 模块 [`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean) 已**从零独立形式化**了本文的核心桥接结构，包括 `parameterized_binary_bridge_exact`、`parameterized_binary_bridge_at_most`、`linnik_eighteen_powers_endpoint_H18`、`sinSqWeight_symm` 与 `weighted_reflection_pos_of_moment_gap`；高段次弧与筛法接口则与 [`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`RieszLinnikGRHKit`](../../../lean/GoldbachCircleToolkit/RieszLinnikGRHKit.lean) 及 [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 形成互补。

## 5. 已知勘误、边界局限与排雷警示

1. **明确区分「已证归约」与「待证高段二阶矩条件」**：Theorem 1.2 是一条**条件归约定理**——高段条件 $m_9(N) < 2(1-\varepsilon_N)^2$（在起点 $N = H_{18} + 2$ 处实算 $\varepsilon_N \approx 0.021359$，右侧阈值约 $1.915476$）在论文中作为显式假设提出，§4 仅提供解读配套数值框架所需的解析引理，尚未在文内封闭证毕 $m_9(N)$ 的全域上界。
2. **最小边界 $N \ge 40$ 不可误放宽**：因所有二幂均要求正指数 $k_j \ge 1$（即 $2^{k_j} \ge 2$），最小可能和为 $2 + 2 + 18\cdot 2 = 40$，故精确 18 幂仅覆盖偶数 $N \ge 40$；$4 \le N \le 38$ 须使用至多 18 幂陈述 $\mathsf{R}_{\le 18}^+(N)$。
3. **许可与版权合规**：`arXiv:2611.38910v1` 标注许可为 CC BY-NC-SA 4.0 且为未同行评审预印本；本仓绝不拷贝论文原文或外部代码，所有对应 Lean 定理均在 Apache-2.0 下纯 Mathlib 独立重写。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（`arXiv:2611.38910v1` HTML §§1–3.1 核查 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确整数与积分验算）
- **核查范围声明**：本次核查直接通读了 `arXiv:2611.38910v1` HTML 摘要、§1 主定理 1.1–1.2、§2 完整二进制桥证明（Lemmas 2.1–2.2 & Thm 2.3）与 §3.1 反射设置，并用 Python 独立复算了全部关键整数与积分恒等式；**未逐项审计 §4.4–4.5 配套外部数值框架代码**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\mathsf{R}_r^+(N)$、$\mathsf{R}_{\le r}^+(N)$、$\mathcal{G}(B)$ 与 $H_r(B, E)$ 条件与边界（$N \ge 40$ vs $N \ge 4$）界定严密；
  - `log_and_boundary_terms`: `PASS` — $2^E \le B - 4$、$1 \le r \le E$、$L_N = \lfloor\log_2(N/8)\rfloor \ge 76$ 及 $\varepsilon_N$ 公式自洽；
  - `sign_and_parity`: `PASS` — 偶性守恒与正权 $w_N \ge 0$、反射对称性 $w_N(N-x)=w_N(x)$ 无误；
  - `effectiveness_clarity`: `PASS` — 所有端点、参数与误差项完全显式；
  - `circularity_hidden_assumptions`: `CAVEAT` — Theorem 1.2 显式挂接三大前提（GRH、外部 $\mathcal{G}(4\cdot 10^{18})$ 与尚未文内封闭证毕的高段二阶矩界 $m_9(N) < 2(1-\varepsilon_N)^2$），引用时须连同前提一起标注；
  - `scaling_edge_cases`: `PASS` — $E = 61$ 恰为 $B = 4\cdot 10^{18}$ 的最大可行指数，拆幂最小指数 $44 \ge 1$；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 v1 预印本，且采用 CC BY-NC-SA 4.0 许可；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确整数断言：$2^{61} = 2{,}305{,}843{,}009{,}213{,}693{,}952 \le 4\cdot 10^{18} - 4 < 2^{62}$，$H_{18} = B + (2^{19}-2)2^{61} = 1{,}208{,}925{,}207{,}928{,}610{,}747{,}318{,}272$ 逐位吻合；$N = H_{18}+2$ 处 $L_N = 76$、$\varepsilon_N = 0.021359$、$2(1-\varepsilon_N)^2 = 1.915476$；权函数 $\sin^2(\pi x/N)$ 的精确积分 $\int_0^N w = N/2$ 与 $E_2 = \int_0^N w^2 = 3N/8$ 均通过断言。

## 7. L3 正文与源码获取指引

- arXiv 主页：`https://arxiv.org/abs/2611.38910`（PDF: `https://arxiv.org/pdf/2611.38910.pdf`，HTML: `https://arxiv.org/html/2611.38910v1`）
- 关联文献：[`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md) · [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) · [`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md)
- **版权红线说明**：arXiv 预印本采用 CC BY-NC-SA 4.0 许可；本仓严格遵守非营利公益学术边界与 MIT/Apache-2.0 兼容原则，绝不镜像原 PDF/TeX 或外部源码，仅维护独立中文核查摘要与官方指针。
