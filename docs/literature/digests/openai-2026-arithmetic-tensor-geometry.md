# Arithmetic tensor geometry (`openai-2026-arithmetic-tensor-geometry`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-arithmetic-tensor-geometry`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026)（Family 382 / `382-1`，文内日期 December 9, 2026，2026-12-12 发布，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，104 页，LaTeX 源码 8,156 行）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（高风险未同行评审 AI 原始预印本 `HIGH_RISK_PREPRINT_OR_AI`；作为 Family 382 与 ERH 的基础引擎具有关键架构价值，但据 `lean/docs/382.md` **未被 Lean Comparator 挑战覆盖**，且上游引用多篇未审 AI 预印本）
- **核心假设**：主结果宣称无条件（`unconditional`），但逻辑强依赖 2026-11-24 未审同源预印本（标 `conditional-other`）；含显式双误差切口秩公式与渐近下界（全局标 `constants_effective: null`）
- **关联本仓障碍与模块**：无直接对应的哥德巴赫筛/圆法障碍（`related_barriers: []`） · 间接支撑上游 ERH 工具评估（`GRH_EXPLICIT_BOUNDS`、`COMMUNITY_TOOLS_CATALOG`）

## 2. 核心问题与一页导读

本预印本（104 页）是 OpenAI 2026 年 12 月 12 日整批数论预印本（包括 [`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md) 与 [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md)）的**核心几何与稳定性基础引擎**。其出发点来自丢番图逼近中的域迹（field trace）论证：对于放置在欧氏平面有限点集 $S$ 上的代数张量，当某一嵌入处需要复现若干共享指标 $Y = \bigotimes_\nu D_{I_\nu}(d_\nu)$，而其他位置允许结构简单的近似时，如何给出**同时容忍小欧氏（Frobenius）误差与被大 $2^q$ 整除的同余误差**的线容量下界？

在 Strassen 渐近张量谱与平面放置几何中，共享指标 $D_I(d)$ 的成本为 $H(D_I(d)) = \Delta(I) \log_2 d$，其中 $\Delta(I)$ 为点集 $I$ 凸包周长的一半（线段双计得其长度，单位等边三角形得 $3/2$）。作者证明：对 $Y^{\otimes n} = Z_n + G_n + L_n$（其中 $Z_n$ 为二进分数 $2^{-b_n}\mathbb{Z}$ 张量、$G_n \in 2^{q_n}\mathbb{Z}$、$b_n/q_n \to 0$ 且 $\|L_n\|_F/\|Y\|_F^n \to 0$），若 $Z_n$ 写成 $2^{o(n)}$ 个线积的张量限制之和，则必存在某一项的加权线长至少为 $n w(Y) - o(n)$（例如在单位等边三角形三顶点共享 $n$ 比特至少需要 $3n/2 - o(n)$ 比特线容量，而仅看二切口矩阵秩会完全漏掉这一障碍——如小 Coppersmith–Winograd 张量所示）。

## 3. 核心定理、边界与定量结果

1. **Theorem 1.1（`thm:geometric-cost`，平面谱泛函与双误差界）与 Corollary 1.2（`cor:no-saving`）**：
   - 存在兼容的普通复谱泛函 $H$ 满足 $H(D_I(d)) = \Delta(I) \log_2 d$，令 $\mathcal{P}$ 为全平面所有此类复系统的逐点上确界。对任意分解 $Y = Z + G + L$（$Z \in 2^{-b}\mathbb{Z}$，$G \in 2^q\mathbb{Z}$，$b \ge 0$，$q \ge 1$），当 $\alpha + \beta < 1$ 时（$\alpha = \log_2(1 + 3\|L\|_F/\|Y\|_F)$，$\beta = b/(b+q)$）有
     $$(1 - \alpha - \beta)\bigl(\mathcal{P}(Y) - \mathcal{P}(Z)\bigr) \le (\alpha + \beta)\operatorname{diam}(S)\log_2 D_Y + \Delta(S)\log_2 3.$$
   - 取张量幂并令 $b_n/q_n \to 0$、$\|L_n\|_F/\|Y\|_F^n \to 0$ 得 $\liminf_n \mathcal{P}(Z_n)/n \ge w(Y)$，进而导出加权线长下界 $n w(Y) - o(n)$。
2. **Theorem 2.1（`thm:robust-cut-rank`，双误差下的显式切口秩下界）**：设 $Y$ 为共享指标积，$Y = Z + G + E$（$Z \in 2^{-b}\mathbb{Z}$，$G \in 2^q\mathbb{Z}$，$\|E\|_F \le \epsilon \|Y\|_F$，$0 \le \epsilon < 1$）。若 $Y$ 在给定二切口下的展平秩为 $r$，则 $Z$ 的展平秩 $R$ 满足
   $$R \ge (1 - \epsilon^2)\,r\,\frac{q - \log_2\bigl(1 + \epsilon/\sqrt{1-\epsilon^2}\bigr)}{q + b}.$$
   - 临界噪声阈值满足 $\epsilon_{\mathrm{crit}}(q) = (2^q - 1)/\sqrt{1 + (2^q - 1)^2}$（当 $q = 1$ 时恰为 $1/\sqrt{2} \approx 0.707107$），超出后分子转负、退化为平凡界 $R \ge 0$。
3. **Theorem 3.4（`spatial:thm:cat0-midpoint`，$\operatorname{CAT}(0)$ 中点不等式）**：任意完备测地谱空间均是 $\operatorname{CAT}(0)$ 空间，对中点 $m = [x, y]_{1/2}$ 满足 Bruhat–Tits 平方中点不等式 $d(z, m)^2 \le \frac{1}{2} d(z, x)^2 + \frac{1}{2} d(z, y)^2 - \frac{1}{4} d(x, y)^2$。
4. **Theorem 4.2（`spatial:thm:flatlaw`，平坦对角律）**：若 $\mathbb{R}^D$ 中凸子集等距嵌入某谱空间，则对任意非空有限子集 $V$ 均有 $\delta(V) = \Delta(V) = W(V) = \sqrt{2\pi}\,\mathbb{E}\max_{v \in V} G \cdot v$（$G \sim N(0, I_D)$，对应 Bryant–Tupper 平均宽度多样性）。
5. **下游直接调用的关键章节与附录**：
   - **Section 8（Theorem 8.1）与 Section 16（Theorems 16.4, 16.7 (`thm:A3`)）**：多维欧氏模比较与阿基米德/有限素位域迹转移定理，被 [`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md) 直接引用（连同 Propositions 3.1/3.3、Theorems 3.4/4.2 与 §5.1）；
   - **Appendix A（Theorem A.1 与 eq. `(A.3)`）**：有限阿贝尔子群码张量 $T_C$ 的高斯切口公式 $H(T_C; x) = \frac{\sqrt{2\pi}}{2}\mathbb{E}_g \int_{\mathbb{R}} \log_2 r_{T_C}(\{j : g \cdot x_j > t\})\,dt$ 与复制增量上界，被 [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) 直接调用；
   - **Appendix B（Theorem B.1）**：带权外幂（weighted exterior powers）在自然对数标度下的极限谱值公式与 $s\Delta_x \ln(n+1)$ 有限长误差界，同样被 [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) 调用。

**已独立形式化的有限部分（2026-12-26）**　定理 A.1 第 92 页的秩公式见第 96 页式 (A.7)。[`AbelianCodeCutRankKit`](../../../lean/GoldbachCircleToolkit/AbelianCodeCutRankKit.lean) 证明任意仿射群码切口满足 $r\cdot |C|=|\pi_S C|\cdot|\pi_{S^c} C|$，并将 $r$ 识别为[Forney–Trott 状态商](./forney-trott-2004-dual-group-codes.md)的大小。证明适用于非平凡交换环。此次核查不涵盖式 (A.1) 的高斯积分，全文的审计等级不变。

### 第 82 页引理 16.6 的独立形式化

[原文定位](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6173-L6197) · [`FiberInterpolationKit`](../../../lean/GoldbachCircleToolkit/FiberInterpolationKit.lean) · [示例](../../../lean/Examples/FiberInterpolationKitDemo.lean) · [归属](../../attribution.d/FiberInterpolationKit.md)。这一条的对象是正测度集合上的多项式插值。紧接其后的有限素数转移是**定理 16.7**，标签为 `thm:A3`，两个结果不可混同。

给定正半径闭多圆盘 $\prod_i\overline B(c_i,r_i)\subset\mathbb C^n$ 和其中一个相对体积至少为 $\theta>0$ 的可测集合 $E$，可以在 $E$ 中一次选出 $(D+1)^n$ 个点 $s$，使每个总次数至多 $D$ 的多项式都满足
$[X^k]p=\sum_{z\in s}p(z)a_{z,k}.$
`exists_coeff_recovery_polydisc` 允许任意中心和满足 `NullMeasurableSet` 的集合，给出明确上界
$|a_{z,k}|\le\prod_i\left(\frac{1+\lVert c_i\rVert+r_i}{r_i\sqrt{\theta/(nD+1)}}\right)^D.$

`lt_measure_large_fibers` 将 Fubini 选点写成不含除法的估计。设截面测度超过第一轴总测度的 $u$ 倍的底点集为 $T$。对截面测度作常数加 $T$ 的指示函数的上界。若总体比例大于 $u+v$，则 $T$ 的比例大于 $v$。在 `exists_coeff_recovery_pi` 中，每一轴上半径 $\delta_i$ 的闭球占比至多为 $V_i$，总预算为 $\sum_i d_i V_i$，其中 $d_i$ 是各变量的次数上限。先在底点集递归恢复系数，再在各底点上用 [Gautschi 型一元界](./gautschi-1962-vandermonde-inverses.md)。不同底点使用的取样坐标可以不同。复多圆盘取 $V_i=\theta/(nD+1)$，总预算严格小于 $\theta$。

`polydiscLogDemo` 证明 $\log^+|a_{z,k}|\le C(D+1)\log((D+2)/\theta)$。当 $0<\theta\le1$ 时，令 $K_i=(n+1)(1+\lVert c_i\rVert+r_i)/r_i$，可取 $C=\sum_i(2\log^+ K_i+1)$，只依赖多圆盘。示例两边同用自然对数，换底因子相消。`polydiscCoefficientDemo` 给出 $E$ 上函数值一致有界时的系数界。未形式化定理 16.7、算术转移和谱估计，也未将它们作为插值的假设。

## 4. 关键方法机制与本仓工具库衔接

1. **为什么单切口秩积分不够用**：第 2 节反例清晰展示了直接对切口对数秩积分无法满足域迹论证所需的「和界仅加常数 $\Delta(S)$ 而非两项之和」的加和律（直线上 $0, 1, 2$ 两段标签直和产生 $2\log_2(d+1) > \log_2 d + 2$ 失控增长）；同时小 Coppersmith–Winograd 张量在等边三角形上全部切口秩均为 $d$，但 $\mathcal{P}(U) \le \log_2(d-1) + \frac{3}{2}\log_2 3 < \frac{3}{2}\log_2 d = w(Y)$，证明必须依赖对直和可加的 Strassen 谱点对数。
2. **维数归纳与格盒边界通量**：Part II–III 将双误差比较纳入模序（modular comparison），在欧氏格盒中排列多拷贝并收缩至边界以压缩误差，再对平坦维数做归纳（借助复制网络压缩与排列路由，继承 2026-11-24 *Euclidean geometry in the asymptotic spectrum of tensors*）。
3. **本仓衔接定位**：本仓聚焦解析数论与 Lean 4.36.0 哥德巴赫工具库（`GRH_EXPLICIT_BOUNDS`、`COMMUNITY_TOOLS_CATALOG`），本文不提供直接面向筛法/圆法的显式算术引理，而是作为审查 OpenAI 2026-12-12 整套 ERH / Adelic / `abc` / Vojta 证明链可信度与逻辑依赖图谱的关键底层节点收录。

## 5. 已知勘误、边界局限与排雷警示

- **无 Lean Comparator 覆盖**：据仓库 `lean/docs/382.md`，本文的一般张量几何界与双误差稳定性主定理**均未被 Lean Comparator 挑战直接覆盖**；且全仓 PR #8 声明未运行 Lean 与 Comparator、`lean/formalization.yaml` 标为 `unchecked`。
- **未审上游依赖风险**：本文多处核心步骤（含 §3.2 曲率估计、Part III 维数归纳、Appendix B 外幂构造）引用了未同行评审的 2026-11-24 OpenAI 预印本（*Euclidean geometry in the asymptotic spectrum of tensors*、*The matrix multiplication exponent is nine fourths*、*Circuit lower bounds for Hamiltonian cycle and the permanent*）以及外部未审预印本（如参考文献 `[Crossing]` Hexagon `2610.00577v1` 与 `[Khoruzhii]` 2026-11）。若这些上游引理存在漏洞，将沿 [`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md) 与 [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) 向上传导。
- **对数底数切换陷阱**：本文 Parts I–III 与 Appendix A 默认采用 **$\log_2$**（二进制对数），而 Appendix B（以及下游 `382-2`、`384-1`）采用**自然对数 $\ln$**（换算因子 $P_x(T) = (\ln 2) H(T; x)$）；引用定量系数时务必核对底数。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Batch 7A 审计（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 原生 LaTeX 源码 `382-1_main.tex` + [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py) 独立验算）
- **核查范围声明**：本次核查阅读了 `382-1` 的 `README.md`、完整 §§1–4（含 Theorem 1.1、Corollary 1.2、Theorem 2.1 完整证明、Theorem 3.4、Theorem 4.2）、Appendix A（Theorem A.1 与 `(A.3)`）、Appendix B（Theorem B.1）及参考文献表，并用纯标准库 Python 对凸包半周长成本、$\operatorname{CAT}(0)$ 中点不等式、小 CW 缺口与 Theorem 2.1 切口秩边界做了独立数值/精确有理验算。**本次核查未逐行审计 Part II–IV 中间压缩路由与域迹转移的长证明，且本文并无对应 Lean Comparator 挑战可供核对**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Theorem 1.1、Theorem 2.1 与 Appendix A/B 参数范围（$b \ge 0, q \ge 1, 0 \le \epsilon < 1, \alpha + \beta < 1$）量词明确；
  - `log_and_boundary_terms`: `CAVEAT` — Parts I–III 用 $\log_2$ 而 Appendix B 及下游用 $\ln$，须警惕跨文换算系数 $\ln 2$；
  - `sign_and_parity`: `N/A` — 张量谱几何与度量曲率，非筛法奇偶性问题；
  - `effectiveness_clarity`: `CAVEAT` — Theorem 2.1 与 Theorem 1.1 `(1.1)` 为显式公式，但 Corollary 1.2 与部分转移定理含渐近 $o(n)$ 项；
  - `circularity_hidden_assumptions`: `CAVEAT` — 核心谱空间存在性与维数归纳强依赖未同行评审的 2026-11-24 AI 预印本及外部未审预印本；
  - `scaling_edge_cases`: `PASS` — 单点退化（$\Delta = 0$）、线段双计（$\Delta = d$）、$\epsilon = 0$ 与 $b = 0$ 退化均自洽闭合；
  - `citation_and_errata`: `CAVEAT` — 原始未审 AI 预印本，无 Lean Comparator 覆盖；
  - `empirical_or_formal_check`: `CAVEAT` — 无 Lean 机器校验；Python 脚本（[`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)）独立验证并断言：
    - 凸包半周长 $\Delta(I)$：单点为 `0`、线段（含内点）为精确长度 $d$、单位等边三角形为 `1.5`、单位正方形为 `2.0`，半径 $R = 2.5$ 的正 $k$-边形单调收敛至 $\pi R$（$k = 3600$ 时比值 `0.99999987`），并验证交集次可加性、Minkowski 和可加性及小 CW 张量缺口（$d = 1024$ 时缺口 $> 2.6$）；
    - $\operatorname{CAT}(0)$ 平方中点不等式（`spatial:thm:cat0-midpoint`）：在有理坐标 $\mathbb{R}^2$ 上用 `Fraction` 精确验证等号成立，并在单位臂三叉树（tripod，本文 §1.1 提及）上验证严格不等式 $1 < 3$；
    - 双误差切口秩下界（`thm:robust-cut-rank`）：验证 $\epsilon = 0$ 精确退化为 $r \cdot q/(q+b)$、在 $(\epsilon, b, q)$ 网格上严格单调，并精确验证临界噪声阈值 $\epsilon_{\mathrm{crit}}(1) = 1/\sqrt{2} \approx 0.707107$、$\epsilon_{\mathrm{crit}}(3) \approx 0.989949$ 等处的零点穿越。

**引理 16.6 补充核查（2026-12-28，OpenAI GPT-6 / Codex，尚无人工复核）**。固定版本的 PDF 第 82 页与源码相符。量词先固定多圆盘和常数，再取次数、测度比例和集合，样本与权重先于输入多项式选定。零维只取空元组，零次只需一个点，零乘子用 `Real.posLog` 处理。分离半径为正，体积按半径平方缩放，对完成测度可测的集合先取等测度的可测子集。没有使用预印本其他结论。Lean 4.36.0 编译和标准公理审计通过。另用有理数核对 1463 个有限样本集上的 9900 个单项式矩以及 1116 组测度预算。例如从 $0,3,\ldots,18$ 中选坐标，保留 $(x-y)/3\bmod7\in\{0,1,3\}$ 的点。共 21 点，不含完整的二乘二直积网格。各坐标次数至多一时，在 $(0,0),(3,0),(3,3),(6,3)$ 上即可恢复四个系数。此次局部核查不改变全文审计等级。

## 7. L3 正文与源码获取指引

- 锁定提交预印本目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026`
- 原生 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex`
- 官方编译 PDF：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf`
- 关联知识库条目：[`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md) · [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) · 独立验算脚本 [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)
- 版权与合规说明：Apache-2.0 开源仓库；本仓仅存索引、审慎摘要与独立 Python 验算脚本，绝不镜像第三方 PDF/TeX 原文。
