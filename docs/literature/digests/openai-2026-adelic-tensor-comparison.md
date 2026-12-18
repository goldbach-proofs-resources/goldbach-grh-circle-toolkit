# Adelic comparison for tensors and Hodge filtrations (`openai-2026-adelic-tensor-comparison`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-adelic-tensor-comparison`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026)（Family 382 / `382-2`，文内日期 December 9, 2026，2026-12-12 发布，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，218 页，LaTeX 源码 16,844 行）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（高风险未同行评审 AI 原始预印本 `HIGH_RISK_PREPRINT_OR_AI`；是 ERH、`abc`、Vojta 与周期单值性预印本的共同直接逻辑枢纽，但据 `lean/docs/382.md` **未被 Lean Comparator 挑战直接覆盖**，且上游强依赖未审预印本 `382-1`）
- **核心假设**：主定理宣称无条件（`unconditional`），但直接依赖未审伴生预印本 `382-1` 与 2026-11-24 系列（标 `conditional-other`）；理论定性/超滤子极限结论（`constants_effective: null`）
- **关联本仓障碍与模块**：无直接对应的哥德巴赫筛/圆法障碍（`related_barriers: []`） · 间接支撑上游 ERH 引擎审查（`GRH_EXPLICIT_BOUNDS`、`COMMUNITY_TOOLS_CATALOG`）

## 2. 核心问题与一页导读

本预印本（218 页）是 OpenAI 2026 年 12 月 12 日整套高阶数论预印本的**中枢桥梁**：向上承接 [`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md) 的双误差平面张量几何，向下同时驱动 [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md)（ERH）、`openai-2026-abc-conjecture`（`abc` 猜想）、`openai-2026-vojta-strong-bombieri-lang`（Vojta/强 Bombieri–Lang 猜想）以及周期单值性预印本（`382-3`，进而支撑 [`openai-2026-odd-zeta-algebraic-independence`](./openai-2026-odd-zeta-algebraic-independence.md)）。

全书由两大核心部分构成：
1. **张量的全位（Adelic）比较定理（Section A，Theorem A.1 / `thm:Aprices`）**：将代数数域 $K$ 上非零标量的乘积公式 $\sum_v n_v \log |c|_v = 0$ 推广为全位放置张量度量之间的比较不等式。对任意全虚数域 $K$（可并入 $i$）和任意尺度参数 $\lambda > 0$，在每个位 $v$ 构造局部张量泛函 $P_v$ 的平移不变 Borel 概率分布，使得每个位上 $P_v(T) \le H(T) + \lambda \log F_v(T)$ 恒成立，而全位加权期望满足 $\sum_v n_v (\mathbb{E} P_v(T) - H(T)) \ge 0$，从而将所有位上的期望局部缺口加权和统一压制在 $\lambda h(T)$（$\lambda$ 倍张量对数高度）以内。
2. **张量表示度量与 Hodge 滤过的算术输运（Sections B–H，Theorem C / `thm:C-transport` 与 Theorem H / `thm:transport`）**：基于局部泛函在张量表示空间上构造度量，通过穿孔直线上零权极化整 Hodge 结构变分的二进制格坐标编码与亚纯输运能量估计，证明在固定非主超滤子极限下可于两族嵌入中同时选取一对嵌入，使有界列表内所有测试的归一化位移平方极限一致。

## 3. 核心定理、边界与定量结果

1. **Theorem A.1（`thm:Aprices`，Section A1，张量 Adelic 比较定理）**：设 $K$ 为全虚数域，$n_v = [K_v : \mathbb{Q}_{v_0}]/[K : \mathbb{Q}]$，$F_v(T)$ 在阿基米德位取系数欧氏范数、在有限位取最大范数（全文采用自然对数 $\log = \ln$）。存在全局几何张量泛函 $H$，且对任意 $\lambda > 0$ 及每个位 $v$ 存在平移不变 Borel 概率分布上的局部泛函 $P_v$，满足：
   - **(1) 全局泛函 $H$**：非零标量缩放不变、平面正伸缩 1 次齐次、张量积可加、张量限制不增；在点集 $S$ 上按 $\operatorname{soft}_{W(S)}(a_j) = W(S)\log\sum_j e^{a_j / W(S)}$ 合并直和（其中 $W(S) = \sqrt{2\pi}\,\mathbb{E}\max_{x \in S}\langle x, g\rangle$ 为高斯平均宽度，平面上即凸包半周长）。
   - **(2) 局部泛函 $P_v$**：张量积可加，在标量 $c$ 处取 $\lambda \log |c|_v$，单点算子范数 $\le 1$ 映射不增；在点集 $S$ 上的直和律在无限位为 $\operatorname{soft}_{W(S)+\lambda/2}$、在有限位为 $\operatorname{soft}_{W(S)}$（特别地，$D_S(q)$ 在无限位取 $(W(S)+\lambda/2)\log q$，而在有限位取 $W(S)\log q$，其中 $\frac{\lambda}{2}\log q = \lambda\log\sqrt{q}$ 精准反映 $q$ 维单位向量的欧氏范数）。
   - **(3) 全位比较与乘积不等式**：对任意非零张量 $T$ over $K$，
     $$P_v(T) \le H(T) + \lambda \log F_v(T), \qquad \sum_v n_v\bigl(\mathbb{E} P_v(T) - H(T)\bigr) \ge 0,$$
     等价地，加权期望局部缺口满足 $\sum_v n_v\,\mathbb{E}\bigl[H(T) + \lambda\log F_v(T) - P_v(T)\bigr] \le \lambda \sum_v n_v \log F_v(T) = \lambda h(T)$。
   - **(4) 线性操作一致增量界**：若 $K$-线性操作 $L$ 使 $H$ 的一致增量 $\le a$，则使 $P_v$ 的一致增量 $\le a + \lambda \log \|L\|_v$。
2. **关键算术特例（Section A1）**：
   - 标量 $T = c \ne 0$：$H(c) = 0$，$P_v(c) = \lambda \log |c|_v$，精确退化为经典乘积公式 $\sum_v n_v \log |c|_v = 0$；
   - 矩阵 $T = \operatorname{diag}(1, p^m)$（两点相距 1）：$H(T) = \log 2$，在 $v \mid p$ 处 $F_v(T) = 1$ 而 $P_v(T) = \log(1 + p^{-m\lambda})$，局部缺口 $H(T) - P_v(T) = \log\frac{2}{1 + p^{-m\lambda}}$ 随 $m$ 严格递增，克服了模 $p$ 秩无法区分 $p$ 与 $p^m$ 的根本局限。
3. **Theorem C（`thm:C-transport`，亚纯输运）与 Theorem H（`thm:transport`，Hodge 滤过算术输运）**：在闭黎曼面有限覆盖上以单叶输运能量控制接收圆盘对数体积增量，并在 Section H1a–H1c 高度假设下保证两族嵌入在固定非主超滤子极限下给出相同的归一化位移平方极限及信息熵下界 $2\lim H(gE \mid E)/r$。

## 4. 关键方法机制与本仓工具库衔接

1. **分块比较（Blocked comparison，Definition A.2 / `def:Ablocked`）与随机化域迹**：Section A 先在 $K$ 上引入带种子划分约束的分块模序 $X \preceq Y$，结合 [`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md) 的 Theorems 8.1, 16.4, 3.4, 4.2、Propositions 3.1/3.3 与 §5.1，将映射提升至多嵌入数域并随机化矩阵元取非归一化域迹以压制其他提升的均值，从而建立核心高度引理 `lem:Aheight`，再通过正则化 $H + \lambda \log F_v$ 与宇称构造确定无限位精确修正 $\lambda/2$。
2. **在 OpenAI 2026-12-12 依赖图中的核心位置**：
   - [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) 直接引用本文 `Section A1, Theorem A.1(1)–(3)` 与 `Sections B7–B8` 以在 $\overline{\mathbb{Q}}$ 上构建统一全位素数乘积比较；
   - `openai-2026-abc-conjecture`、`openai-2026-vojta-strong-bombieri-lang` 与周期单值性论文 `382-3` 均以本文为直接算术/输运底座。
3. **与本仓工具库的关系**：本仓不直接形式化 Hodge 滤过输运或一般张量 adelic 泛函，收录本条目旨在完整刻画 `openai-2026-erh-dedekind-zeta`（及同批次丢番图预印本）的共享上游逻辑依赖与风险边界，对接 `GRH_EXPLICIT_BOUNDS` 与 `COMMUNITY_TOOLS_CATALOG` 的前沿路线追踪。

## 5. 已知勘误、边界局限与排雷警示

- **218 页超长未审 AI 预印本，无 Lean Comparator 覆盖**：据仓库 `lean/docs/382.md`，本文的张量 adelic 比较（Theorem A.1）与 Hodge 滤过算术输运（Theorem H）**均未被 Lean Comparator 挑战直接覆盖**；PR #8 声明未运行 Lean/Comparator，`lean/formalization.yaml` 标为 `unchecked`。
- **单点风险放大效应**：由于本文被 ERH（`384-1`）、`abc`（`383-1`）、Vojta（`383-2`）与周期单值性（`382-3`）共同调用，且本文自身又强依赖 `382-1` 与 2026-11-24 未审预印本，**Theorem A.1 或其分块随机域迹构造中的任何实质性缺陷都将同时动摇整批四条主线的非形式化证明链**。
- **技术边界与记号约定**：Theorem A.1 要求基域 $K$ 为全虚数域（非全虚数域须先并入 $i$）；Theorem H 沿非主超滤子取极限且依赖 Section H1 高度与打包条件；全篇采用自然对数 $\ln$（与 `382-1` Parts I–III 的 $\log_2$ 差一因子 $\ln 2$，文内 §A2 已显式提示）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Batch 7A 审计（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 原生 LaTeX 源码 `382-2_main.tex` + [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py) 独立验算）
- **核查范围声明**：本次核查阅读了 `382-2` 的 `README.md`、完整导论、Section A1–A2（含 Theorem A.1 全部 4 条断言、分块比较 Definition A.2 与 Lemma A.3–A.4）、Theorem C 与 Theorem H 主陈述及完整参考文献表，并以纯标准库 Python 对乘积公式特化、Weil 高度、$\operatorname{diag}(1, p^m)$ 局部缺口与 $\operatorname{soft}_w$ 组合子性质做了独立验算。**本次核查未逐页审计 218 页手稿中 Sections B–H 的复插值、椭圆曲线 Hodge 线构造与超滤子概率细节，且本文并无直接对应的 Lean Comparator 挑战**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — Theorem A.1 量词清晰（限定全虚数域 $K$ 与 $\lambda > 0$），但 Theorem H 依赖 Section H1 多项技术假设与非主超滤子极限；
  - `log_and_boundary_terms`: `PASS` — 明确约定自然对数并显式给出与 `382-1` $\log_2$ 的换算系数 $\ln 2$，无限位 $\lambda/2$ 修正与有限位区分严谨；
  - `sign_and_parity`: `N/A` — Adelic 张量泛函与 Hodge 滤过输运，非筛法问题；
  - `effectiveness_clarity`: `CAVEAT` — Theorem A.1 为存在性概率分布表述，Theorem H 含非主超滤子极限，均为非有效理论结论；
  - `circularity_hidden_assumptions`: `CAVEAT` — 直接依赖未审伴生预印本 `382-1`（Theorems 8.1, 16.4, 3.4, 4.2 等）及 2026-11-24 未审预印本；
  - `scaling_edge_cases`: `PASS` — 标量退化、$W(S) = 0$ 退化（$\operatorname{soft}_0 = \max$）、零张量 $-\infty$ 及 $\lambda > 0$ 标度伸缩均自洽；
  - `citation_and_errata`: `CAVEAT` — 原始未审 AI 预印本，无 Lean Comparator 直接覆盖；
  - `empirical_or_formal_check`: `CAVEAT` — 无 Lean 机器校验；Python 脚本（[`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)）独立验证并断言：
    - 乘积公式特化（`Theorem A.1(3)`）：在 $\mathbb{Q}^\times$ 与全虚数域 $\mathbb{Q}(i)^\times$（覆盖分歧素数 $2$、惰性素数 $3, 7$ 与分裂素数 $5, 13$）的 10 组非零标量上，$\sum_v n_v \log|\alpha|_v = 0$ 最大误差仅 `4.44e-16 < 1e-12`；
    - 对数 Weil 高度与局部缺口：验证 $h(T) = \sum_v n_v \log F_v(T) = 4.689324 > 0$ 且对非零标量缩放完全不变（误差 `< 1e-12`）；对 $T = \operatorname{diag}(1, p^m)$（$p \in \{2, 3, 5\}$，$\lambda \in \{0.5, 1, 2\}$，$m \in \{1, 2, 4, 8\}$）验证局部缺口 $H(T) - P_p(T)$ 随 $m$ 严格递增且恒小于 $\lambda h(T)$；
    - 直和组合子 $\operatorname{soft}_w$：对 $w \in \{0.25, 0.5, 1.0, 2.5\}$ 验证严格单调性、紧界 $\max(a, b) < \operatorname{soft}_w(a, b) \le \max(a, b) + w\log 2$、严格凸性、正齐次缩放 $\operatorname{soft}_{tw}(ta, tb) = t\operatorname{soft}_w(a, b)$、结合律及 GHZ 规则 $\operatorname{soft}_w(0, \dots, 0) = w\log q$。

## 7. L3 正文与源码获取指引

- 锁定提交预印本目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026`
- 原生 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex`
- 官方编译 PDF：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf`
- 关联知识库条目：[`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md) · [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) · [`openai-2026-odd-zeta-algebraic-independence`](./openai-2026-odd-zeta-algebraic-independence.md) · 独立验算脚本 [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)
- 版权与合规说明：Apache-2.0 开源仓库；本仓仅存索引、审慎摘要与独立 Python 验算脚本，绝不镜像第三方 PDF/TeX 原文。
