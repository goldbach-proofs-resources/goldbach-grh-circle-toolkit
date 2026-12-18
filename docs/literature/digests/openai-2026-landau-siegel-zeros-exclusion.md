# Uniform exclusion of Landau–Siegel zeros (`openai-2026-landau-siegel-zeros-exclusion`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-landau-siegel-zeros-exclusion`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 003b（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；预印本 `2026-10-01` `paper.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；常数 $c > 0$ 非显式；本次按约定免做纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）；常数 $c > 0$ **非显式**（`constants_effective: false`）
- **关联障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) · [`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md)、[`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

Landau–Siegel 零点问题是解析数论中困扰近一个世纪的核心障碍：对导子 $q \ge 3$ 的本原非主实 Dirichlet 特征 $\chi \pmod q$，经典 Page–Siegel 界只能排除 $1 - \beta \ll_\varepsilon q^{-\varepsilon}$（且常数非有效），无法给出形如 $1 - \beta \ge c / \log q$ 的一致对数无零区。作为 OpenAI Math Release 家族 003 的第二篇主预印本（2026 年 10 月 1 日），本文宣称证明 Landau–Siegel 零点的一致排除：存在绝对常数 $c > 0$，使全部导子 $q \ge 3$ 的本原非主实特征（含偶特征与奇特征）的实零点 $\beta \in (0, 1)$ 均满足 $(1 - \beta)\log q \ge c$。

与同家族 2,926 文件的 $\operatorname{Re}(s) > 7/8$ 证明（[`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md)）及后续的 GRH 形式化（[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)、`openai-2026-erh-dedekind-zeta`）相比，本条目的独立价值在于其面向实零点专门构建了**仅 306 个 `.lean` 文件**的轻量形式化路径（`OAI/NumberTheory/SiegelZeros/`，主模块命名提示采用 `WeightedTorusJets` 架构），为后续需要局部化审读或理解无 Siegel 零点机制的研究者提供了比完整 GRH/QRH 规模小一个数量级的入口。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/003.md` 与 `cfg_Siegel` Comparator 配置：

1. **Landau–Siegel 零点一致对数排除定理**：存在绝对常数 $c > 0$，对一切导子 $q \ge 3$ 的本原非主实 Dirichlet 特征 $\chi$ 及 $L(s, \chi)$ 的任意实零点 $\beta \in (0, 1)$，均有
   $$1 - \beta \ge \frac{c}{\log q} \quad \Longleftrightarrow \quad (1 - \beta)\log q \ge c.$$
2. **形式化范围边界（`lean/docs/003.md` 原文确认）**：
   - 覆盖偶实特征与奇实特征两种宇称；
   - **未给出常数 $c$ 的显式数值**（`constants_effective: false`）；
   - 仅排除 $(1 - c/\log q, 1)$ 内的实零点，**不单独排除 $(0, 1)$ 其余位置的实零点**（后者在更大半平面上须结合 QRH 或 GRH）。
3. **Comparator 接口与工程规模**：
   - Challenge 模块：`ComparatorChallenges.SiegelZeros`（`lean/ComparatorChallenges/SiegelZeros.lean`）；
   - Solution 模块：`OAI.NumberTheory.SiegelZeros.Main`（目录 `OAI/NumberTheory/SiegelZeros/` 共 **306 个 `.lean` 文件**，Lean `v4.34.1`）；
   - 校验定理：`OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap` 与 `OAI.SiegelZeros.WeightedTorusJets.dirichletRealZeroBound_proof`；
   - 公理白名单：`["propext", "Classical.choice", "Quot.sound"]`，但 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **与实非零性及显式算术级数素数分布的关系**：在经典解析数论中，消除 Landau–Siegel 零点可直接移除 Siegel–Walfisz、Bombieri–Vinogradov 有效常数与算术级数主弧余项中的例外模数 $q_1$ 分支（避免 Deuring–Heilbronn 补偿带来的非有效常数污染）；但请注意本定理本身的绝对常数 $c > 0$ 尚未显式提取，因此无法直接代入全显式数值界。
- **与本仓工具库衔接**：
  - 对应本仓 [`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)（实轴与实特征 $L$-函数非零性基础设施）与 [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)；
  - 在需要无条件排除 $\operatorname{Re}(s) > 1/2$ 全部零点（自动涵盖所有 $\beta \in (1/2, 1)$ 实零点）的本仓形式化任务中，工程上仍以 [`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md) 衔接的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 为主底座；
  - 同样须警惕：即使彻底消除 Landau–Siegel 零点乃至假定全模 GRH，二元哥德巴赫猜想的 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) 与 [`B10-even-odd-character-covariance`](../../route_barriers_2026.json) 障碍依然存在。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 未评审预印本与未启用 `nanoda`**：`provenance_tier` 为 `HIGH_RISK_PREPRINT_OR_AI`，`formalization.yaml` 标记 `review: status: unchecked`，Comparator 关闭了 `enable_nanoda`。
2. **常数非显式**：未提取 $c$ 的显式数值下界（甚至未在说明中宣称 $c$ 的可计算性），切勿当作显式无零区常数直接用于数值区间认证。
3. **结论覆盖范围精确边界**：本定理仅排除实零点靠近 $1$ 的对数邻域 $(1 - c/\log q, 1)$，不涉及复零点亦不排除远离 $1$ 的实零点；且工具链为 Lean `v4.34.1`（早于本仓 `v4.36.0`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/003.md` 形式化边界与 Comparator JSON 配置（`cfg_Siegel`），未通读 `paper.pdf` 全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 说明宣称对所有 $q \ge 3$ 本原非主实特征及奇偶宇称一致成立，但未在本地逐行核对 Lean 签名与证明；
  - `log_and_boundary_terms`: `CAVEAT` — 导子下界 $q \ge 3$ 避免了 $\log 1 = 0$ 与 $q = 2$ 无本原特征退化，但未做纸笔推导检查；
  - `sign_and_parity`: `CAVEAT` — `lean/docs/003.md` 明确指出包含奇偶两种特征宇称，未人工复核两种宇称的分案细节；
  - `effectiveness_clarity`: `CAVEAT` — 明确未给出显式常数 $c$（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑；
  - `scaling_edge_cases`: `CAVEAT` — 明确限定 $q \ge 3$ 与实零点 $\beta \in (0, 1)$，但未人工抽查 Lean 中导子与本原性定义对齐；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，须每周跟踪更新；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与 306 文件规模，未本地编译亦未做 Python 验算。

## 7. L3 正文与源码获取指引

- 预印本 PDF（`2026-10-01`）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026/paper.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/003.md`（模块 `OAI/NumberTheory/SiegelZeros/`）
- 关联条目：[`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md) · [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)（后续 ERH 强化见 `openai-2026-erh-dedekind-zeta`）
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
