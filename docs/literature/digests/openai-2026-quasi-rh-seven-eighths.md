# The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8 (`openai-2026-quasi-rh-seven-eighths`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-quasi-rh-seven-eighths`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 003a（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；主预印本 `2026-09-30` `paper.pdf`，姊妹 $11/12$ 证明 `2026-10-05` `paper2.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；本次按约定免做纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）；半平面边界 $\theta = 7/8$（姊妹篇 $\theta = 11/12$）显式给出（`constants_effective: true`）
- **关联障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

拟黎曼猜想（Quasi-Riemann Hypothesis, QRH）询问是否存在严格小于 $1$ 的常数 $\theta < 1$，使 $\zeta(s)$ 及全体 Dirichlet $L$-函数在半平面 $\operatorname{Re}(s) > \theta$ 内无零点。在 OpenAI Math Release 家族 003 中，2026 年 9 月 30 日主预印本宣称建立统一的 **$\operatorname{Re}(s) > 7/8$ 无零半平面**，覆盖黎曼 $\zeta(s)$、全部正模与全部特征的 Dirichlet $L$-函数，以及虚二次域 $\mathbb{Q}(\sqrt{-3})$ 上的有限阶 Hecke $L$-函数；2026 年 10 月 5 日的姊妹预印本（`paper2.pdf`）给出另一条独立路线，证明同一类 $L$-函数在 $\operatorname{Re}(s) > 11/12$ 无零点（特别排除 Landau–Siegel 零点）。

在 2026 年哥德巴赫前沿文献谱系中，本条目具有关键历史节点地位：尽管 $\operatorname{Re}(s) > 7/8$ 在数学强度上随后被 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 与 `openai-2026-erh-dedekind-zeta` 强化至临界线 $\operatorname{Re}(s) > 1/2$，但 2026 年 10–11 月的多项哥德巴赫多项式例外集突破——包括 [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md)（`arXiv:2610.29470v1`）与 [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md)（`arXiv:2611.09386v1`）——均直接引用本家族 003 的 $\operatorname{Re}(s) > 7/8$ 界来清空 Pintz 广义例外零点集。同家族另含专门的 Landau–Siegel 零点一致排除姊妹条目 [`openai-2026-landau-siegel-zeros-exclusion`](./openai-2026-landau-siegel-zeros-exclusion.md)。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/003.md` 及 Comparator JSON 配置，已登记的形式化范围与定理如下：

1. **黎曼 $\zeta$ 函数 $\operatorname{Re}(s) > 7/8$ 无零半平面**：
   - Comparator 声明：`ComparatorChallenges.QuasiRiemannHypothesis`（`lean/ComparatorChallenges/QuasiRiemannHypothesis.lean`）；
   - 解模块与主定理：`OAI.NumberTheory.DirichletL.Nonvanishing` 导出 `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`。
2. **全模 Dirichlet $L$-函数 $\operatorname{Re}(s) > 7/8$ 无零半平面**：
   - Comparator 声明：`ComparatorChallenges.DirichletSevenEighths`（`lean/ComparatorChallenges/DirichletSevenEighths.lean`）；
   - 解模块与主定理：`OAI.NumberTheory.DirichletL.Nonvanishing` 导出 `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`，对全部正模与全部 Dirichlet 特征一致成立，显式排除主特征在 $s = 1$ 处的极点。
3. **$\mathbb{Q}(\sqrt{-3})$ 有限阶 Hecke $L$-函数 $\operatorname{Re}(s) > 7/8$ 无零半平面**：
   - Comparator 声明：`ComparatorChallenges.HeckeSevenEighths`（`lean/ComparatorChallenges/HeckeSevenEighths.lean`），同样排除主特征在 $s = 1$ 处的极点。
4. **姊妹 $11/12$ 预印本与未纳入形式化部分**：
   - `preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/paper2.pdf` 给出 $\operatorname{Re}(s) > 11/12$ 的另一证明，在 `formalization.yaml` 中标记 `in_fy=False`（未单独建 Comparator）；
   - `lean/docs/003.md` 明确限定：**主论文后半段的应用推论未纳入 Lean Comparator 形式化**。
5. **工程规模与公理设置**：目录 `OAI/NumberTheory/DirichletL/` 共 **2,926 个 `.lean` 文件**（Lean `v4.34.1`）；`cfg_QRH` 与 `cfg_Dir78` 允许公理集严格为 `["propext", "Quot.sound", "Classical.choice"]`，但均设置 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **在圆法主弧中的作用**：在 Hardy–Littlewood 圆法与 Pintz 显式公式主弧框架下，只要在某个固定半平面 $\operatorname{Re}(s) > \theta$（$\theta < 1$，例如 $\theta = 7/8$）上排除全部 Dirichlet $L$-函数零点，即可在主弧高度 $P_0 \le X^{4/9-\varepsilon}$ 范围内直接清空广义例外零点集，这也是 [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md) 与 [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md) 调用本结果的精确接口。
- **与本仓工具库衔接**：
  - 本仓 [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) 与 [`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean) 提供右半平面解析延拓与零点密度工具；
  - 对需要无零半平面的下游 Lean 证明，工程上应优先通过 [`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md) 对接已完成 6 内核复验的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)（$\operatorname{Re}(s) > 1/2$），同时保留本条目以准确溯源 2026 年秋末哥猜论文中对 `Re(s) > 7/8` 的外部引用链。
  - 注意即便将 $\theta = 7/8$ 加强到 GRH 的 $\theta = 1/2$，二元强哥德巴赫猜想仍受阻于 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) 与 [`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json)。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 预印本与未复审标记**：本工作属于 AI 产出的未经同行评审预印本，且上游 `openai/math` 的 `formalization.yaml` 显式标记 `review: status: unchecked`，全部 Comparator JSON 均将 `enable_nanoda` 设为 `false`，尚未经历类似 `lsernau/grh-lean` 的 6 内核独立复验。
2. **Comparator 覆盖边界**：仅验证 $\zeta$、Dirichlet $L$-函数与 $\mathbb{Q}(\sqrt{-3})$ 有限阶 Hecke $L$-函数的 $\operatorname{Re}(s) > 7/8$ 无零点主陈述；主论文的后续数论应用与 10 月 5 日的 $11/12$ 姊妹论文均未被 Comparator 覆盖。
3. **工具链版本隔离**：外部源码锁定 Lean `v4.34.1`（与本仓 `v4.36.0` 跨两个小版本），且包含 2,926 个文件，切勿直接拷贝 `.lean` 源码入本仓。
4. **强度定位提醒**：对 $\zeta(s)$ 与 Dirichlet $L$-函数而言，本条目的 $\operatorname{Re}(s) > 7/8$ 在数学结论上严格弱于 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 与 `openai-2026-erh-dedekind-zeta`（均至 $\operatorname{Re}(s) > 1/2$），主要作为 2026 年 10–11 月文献依赖溯源与对比参照条目归档。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/003.md` 形式化边界与 Comparator JSON 配置（`cfg_QRH`、`cfg_Dir78`），未通读 `paper.pdf`/`paper2.pdf` 全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — `lean/docs/003.md` 声称对全部正模与全部特征一致成立，但未在本地重审 Challenge 签名文件与 PDF 细节；
  - `log_and_boundary_terms`: `CAVEAT` — 明确排除 $s = 1$ 主特征极点，但未做纸笔逐步核验；
  - `sign_and_parity`: `N/A` — $L$-函数右半平面非零性问题，非筛法奇偶估计；
  - `effectiveness_clarity`: `PASS` — 无零半平面边界 $\operatorname{Re}(s) > 7/8$（及姊妹篇 $11/12$）为显式有理常数；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 配置限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑核查；
  - `scaling_edge_cases`: `CAVEAT` — $s = 1$ 主特征极点与 Hecke 域 $\mathbb{Q}(\sqrt{-3})$ 边界已在说明中注明，未人工逐条复核 Lean 定义细节；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，论文后续应用未纳入 Comparator，`11/12` 姊妹篇未形式化；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与文件规模（2,926 个 `.lean` 文件），未本地编译亦未编写 Python 验算脚本。

## 7. L3 正文与源码获取指引

- 主预印本 PDF（`2026-09-30`，$\operatorname{Re}(s) > 7/8$）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf`
- 姊妹预印本 PDF（`2026-10-05`，alternate $11/12$ proof）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/paper2.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/003.md`（模块 `OAI/NumberTheory/DirichletL/`）
- 关联条目：[`openai-2026-landau-siegel-zeros-exclusion`](./openai-2026-landau-siegel-zeros-exclusion.md) · [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) · [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md) · [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md)（后续 ERH 强化见 `openai-2026-erh-dedekind-zeta`）
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
