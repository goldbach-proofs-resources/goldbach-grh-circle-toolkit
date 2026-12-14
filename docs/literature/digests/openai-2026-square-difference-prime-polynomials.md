# Power savings for intersective polynomial differences and prime arguments (Square-difference-free sets & prime polynomial differences) (`openai-2026-square-difference-prime-polynomials`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-square-difference-prime-polynomials`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 数学三篇论文族与无平方差情形 Lean 4 形式化，周更追踪**）
- **作者与出处**：OpenAI，`openai/math` Family 182（2026-09-24 主篇 + 2026-10-05 两篇伴随篇，Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；**重要范围边界**：`lean/docs/182.md` 与 `SquareDifference.lean` 仅覆盖 2026-09-24 的无平方差集合定理，未覆盖 2026-10-05 的一般 $k$ 次相交多项式与素数变元伴随论文）
- **核心假设**：无条件（`unconditional`；注：2026-10-05 素数变元伴随篇摘要明确声明调用伴随的 Dirichlet $L$-函数无零半平面定理）
- **关联本仓障碍与模块**：[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`PolynomialMomentBarrierKit.lean`](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean)、[`PolynomialEnergyKit.lean`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)、[`QuadraticStructuralDecompKit.lean`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean)、[`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)

## 2. 核心问题与一页导读

Furstenberg–Sárközy 定理表明：不含非零平方差 $a - b = m^2$ 的集合 $A \subseteq \{1,\ldots,N\}$ 具有零上密度；Bloom–Maynard（2022）与 Green–Sawhney（2024）将上界推进至 $N \exp(-c(\log N)^{c'})$ 与相关幂次节省问题，但对无平方差集合能否取得固定幂次节省 $|A| \le C N^{1-c}$ 一直是加性组合与调和分析的标志性公开问题（Green–Sawhney 固定幂次问题），更一般的相交多项式（intersective polynomials）以及将多项式变元限制为素数 $h(p)$ 时的固定幂次节省同样广受关注。

OpenAI Math Release 的 **Family 182** 包含三篇递进预印本：2026-09-24 主篇宣称证毕无平方差集合的固定幂次节省 $|A| \le C N^{1-c}$；2026-10-05 两篇伴随论文分别推广至**任意次数 $k \ge 2$ 相交整系数多项式（幂次节省指数 $c_k$ 仅依赖次数 $k$）**与**素数变元多项式差 $h(p)$（局部单位根条件，调用伴随 Dirichlet $L$-函数无零半平面定理）**。须严格区分：**配套 `ComparatorChallenges/SquareDifference.lean` 仅覆盖最初的无平方差情形**。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/182.md` 与 `ComparatorChallenges/SquareDifference.json`：

1. **无平方差集合固定幂次节省（2026-09-24，`OAI.SquareDifference.power_saving`）**：存在绝对常数 $c > 0$ 与 $C < \infty$，使得对任意整数 $N \ge 1$ 与任意满足 $\forall a,b \in A,\ \forall m \ge 1,\ a - b \ne m^2$ 的子集 $A \subseteq \{1,\ldots,N\}$，均有
   $$|A| \le C N^{1-c}.$$
   该结论对所有 $N \ge 1$ 一致成立，直接回答 Green–Sawhney 固定幂次问题。
2. **一般 $k$ 次相交多项式差（2026-10-05 伴随篇，不在 `SquareDifference.lean` 覆盖范围内）**：对每个次数 $k \ge 2$ 存在仅依赖 $k$ 的指数 $c_k > 0$，使得对任意固定 $k$ 次首项为正、模每个正整数均有根的相交整系数多项式 $h$，避开全部非零值 $h(1), h(2), \ldots$ 的子集满足 $|A| = O_h(N^{1-c_k})$（隐含常数可依赖 $h$，但幂次指数仅依赖次数 $k$）。
3. **素数变元多项式差（2026-10-05 伴随篇，不在 `SquareDifference.lean` 覆盖范围内）**：对任意固定次数 $\ge 2$、首项为正且模每个正整数均有单位根的整系数多项式 $h$，避开全部非零素数取值 $h(p)$ 的子集满足 $|A| \le C_h N^{1-c_h}$（$c_h > 0, C_h \ge 1$ 仅依赖 $h$）；摘要明确说明其素数分布估计依赖于伴随的 Dirichlet $L$-函数无零半平面定理。
4. **Comparator 形式化架构与严格边界**：
   - 挑战模块：`ComparatorChallenges.SquareDifference`；
   - 解答模块：`OAI.Combinatorics.SquareDifference.Main`（定理 `OAI.SquareDifference.power_saving`）；
   - `lean/docs/182.md` 仅链接 2026-09-24 的无平方差论文，**未覆盖** 2026-10-05 两篇伴随论文；
   - 允许公理：`["propext", "Quot.sound", "Classical.choice"]`，`enable_nanoda: false`，未列入 `lean/formalization.yaml`（全仓 `review.status` 为 `unchecked`），全部幂次指数与常数为非显式（`constants_effective: false`）。

## 4. 关键方法机制与本仓工具库衔接

- **与本仓多项式哥德巴赫工具族的对照**：
  - 本仓 [`PolynomialMomentBarrierKit.lean`](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean)、[`PolynomialEnergyKit.lean`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean) 与 [`QuadraticStructuralDecompKit.lean`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean) 系统刻画了多项式取值哥德巴赫例外集（参见已入库前沿文献 [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md) 与 [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md)）中的黑盒高阶矩障碍与二次结构分解；
  - Family 182 展示的是**差集避开多项式值（Sárközy 型密度增广）**方向上的固定幂次节省，而素数变元篇明确借力 Dirichlet $L$-函数无零半平面定理（对应本仓 [`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) 与 OpenAI 拟黎曼猜想家族 `openai-2026-quasi-riemann-hypothesis`；注：2026 年 11 月已 6 内核证毕的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 提供了更强的无条件 GRH 底座）；
  - **关键结构区分**：Sárközy 型差集 $a - b = h(p)$ 是**双自由变量加一维多项式平移**，通过密度增广即可产生幂次节省，而二元哥德巴赫多项式例外集 $2\phi(n) = p_1 + p_2$ 涉及稀疏素数和与单点偶数的叠加，两者不可混淆，且均受限于 [`B12-green-tao-and-moments`](../../route_barriers_2026.json) 下的单点无穷复杂度结构。

## 5. 已知勘误、边界局限与排雷警示

- **严防扩大化形式化范围**：`SquareDifference.lean` 仅形式化了 2026-09-24 的无平方差定理 $|A| \le C N^{1-c}$；2026-10-05 的一般 $k$ 次相交多项式论文（依赖次数 $k$ 的指数 $c_k$）与素数变元论文（依赖无零半平面输入）均**无对应 Comparator 挑战覆盖**。
- **跨家族前置依赖**：素数变元伴随篇摘要明示依赖伴随 Dirichlet $L$-函数无零半平面定理（OpenAI Family 003 拟黎曼猜想），引用时须清晰标注该依赖链。
- **未经同行评审与非显式常数**：全族三篇预印本均未经过同行评审、未列入 `lean/formalization.yaml`（全仓 `review.status: unchecked`）、关闭 `nanoda`，且 $c, C, c_k, c_h, C_h$ 均非显式数值常数。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/182.md` 形式化边界与 Comparator JSON 配置（未在本地编译外部 Lean 源码）。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据边界核查
- **核对清单与实证**：
  - 核对 `CONTENTS.md`（Family 182 全部 3 篇论文路径与完整摘要）、`182a_README.txt`（2026-09-24）、`182b_README.txt`（2026-10-05）与 `lean/docs/182.md`，确认三篇 PDF 精确路径及 `lean/docs/182.md` 仅覆盖无平方差篇；
  - 核对 `ComparatorChallenges/SquareDifference.json`，确认 `solution_module` 为 `OAI.Combinatorics.SquareDifference.Main`、`theorem_names` 为 `["OAI.SquareDifference.power_saving"]`、标准三公理、`enable_nanoda: false`，且未列入 `lean/formalization.yaml`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 已核清三篇论文的局部条件（相交 vs 单位根）及形式化范围差异，但未逐行审阅 `SquareDifference.lean` 与三篇 PDF；
  - `log_and_boundary_terms`: `CAVEAT` — 免做人工纸笔重证与迭代密度增广损失核验；
  - `sign_and_parity`: `N/A` — 加性组合多项式差集幂次节省，非筛法奇偶性估计；
  - `effectiveness_clarity`: `CAVEAT` — 全部幂次节省指数与隐含常数在元数据中均非显式；
  - `circularity_hidden_assumptions`: `CAVEAT` — 素数变元篇明确依赖伴随无零半平面定理，且未本地编译或核查 `SquareDifference.lean` 内部定义；
  - `scaling_edge_cases`: `CAVEAT` — `lean/docs/182.md` 声明对所有 $N \ge 1$ 一致，但未独立检验小 $N$ 边界；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本族，未入 `formalization.yaml` 且 `review.status: unchecked`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean `v4.34.1` 源码、`enable_nanoda: false`，且按约定跳过 Python 验算脚本。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id openai-2026-square-difference-prime-polynomials
```
- 主篇 PDF（2026-09-24，无平方差集合）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf`
- 伴随篇 1 PDF（2026-10-05，素数变元多项式差）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-Power-Saving-for-Polynomial-Differences-at-Prime-Arguments-October-5-2026/prime-argument-polynomial-differences.pdf`
- 伴随篇 2 PDF（2026-10-05，仅依赖次数 $k$ 的相交多项式差）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-power-saving-for-intersective-polynomial-differences-with-an-exponent-depending-only-on-the-degree-October-5-2026/power-saving-intersective-polynomial-differences.pdf`
- 形式化范围与 Comparator 配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/182.md` · `SquareDifference.lean` · `SquareDifference.json`
- 版权与合规说明：上游为 Apache-2.0 开源仓库，本仓仅保存索引与边界审计摘要，绝不镜像第三方 PDF 或 `.lean` 文件。
