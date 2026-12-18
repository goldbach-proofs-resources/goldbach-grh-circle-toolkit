# The additive indecomposability of the primes (`openai-2026-ostmann-inverse-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-ostmann-inverse-goldbach`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + 超大规模 Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 013（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；预印本 `2026-09-24` `paper.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；7,716 个 `.lean` 文件为本批最大体量；本次按约定免做纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）；纯定性加性结构不可能性定理（`constants_effective: null`）
- **关联障碍与模块**：[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`RecentGoldbachSieveMomentsKit`](../../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

1956 年 Ostmann 提出著名的**逆哥德巴赫猜想（inverse Goldbach conjecture）**：素数集 $\mathbb{P}$ 能否在允许有限个元素增删的意义下，分解为两个非平凡非负整数子集之和 $A + B$（$|A|, |B| \ge 2$）？此前 Elsholtz、Tao、Elsholtz–Harper 等人已结合大筛法、Selberg 筛法与加性组合技术大幅收窄 $A, B$ 的计数函数区间（并排除三项和集等情形），但一般两项无穷加项情形长期悬而未决。

OpenAI Math Release 家族 013 预印本（2026 年 9 月 24 日）宣称无条件证毕 Ostmann 逆哥德巴赫猜想：对任意两个至少含两个元素的非负整数集 $A, B \subseteq \mathbb{Z}_{\ge 0}$，和集 $A + B$ 与素数集 $\mathbb{P}$ 的对称差 $(A + B) \triangle \mathbb{P}$ 必为无穷集。仓库为此构建了多达 **7,716 个 `.lean` 文件**的 `OAI/NumberTheory/Ostmann/` 形式化工程（Batch 8A 中文件数最多）。在哥德巴赫研究图谱中，本条目代表素数集加性结构的「逆问题」里程碑，但须明确区分其与正向二元强哥德巴赫猜想（$\mathbb{P} + \mathbb{P}$ 覆盖所有 $\ge 4$ 偶数）在逻辑上相互独立。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/013.md` 与 `cfg_Ostmann` Comparator 配置：

1. **Ostmann 逆哥德巴赫定理（完整版）**：
   - 对任意 $A, B \subseteq \mathbb{Z}_{\ge 0}$ 且 $|A| \ge 2, |B| \ge 2$，对称差 $(A + B) \triangle \mathbb{P}$ 为无穷集，即不存在与素数集仅相差有限个元素的集合可写为非平凡和集 $A + B$；
   - Comparator 校验定理：`OAI.Ostmann.inverseGoldbach`（`ComparatorChallenges.OstmannComplete` $\leftrightarrow$ `OAI.NumberTheory.Ostmann.Complete`），另配套 `ComparatorChallenges.OstmannPrimes`（`lean/ComparatorChallenges/OstmannPrimes.lean`，`lean/docs/013.md` 标为 *Additive indecomposability of the primes up to finite changes*）。
2. **两无穷加项不可能性特例**：
   - 单独导出两无穷加项情形 `OAI.Ostmann.twoInfiniteSummandsImpossible`（对应 Ostmann 猜想中最困难的核心分支，因任一加项有限时较易用算术级数/大素数间隔排除）。
3. **工程规模与公理设置**：
   - 目录 `OAI/NumberTheory/Ostmann/` 共 **7,716 个 `.lean` 文件**（Lean `v4.34.1`）；
   - `cfg_Ostmann` 公理白名单严格为 `["propext", "Quot.sound", "Classical.choice"]`，但设置 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **加性组合与筛法碰撞**：逆哥德巴赫问题在经典文献中依赖大筛法、Selberg 筛法上界与加性结构反演（通过模 $p$ 剩余类占有率与和集基数上界导出素数分布矛盾），与素数加性矩及稀疏集筛法界共享底层方法论。
- **与本仓工具库衔接**：
  - 对应本仓 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) 与 [`RecentGoldbachSieveMomentsKit`](../../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)，并在加性组合路线谱系中关联 [`B12-green-tao-and-moments`](../../route_barriers_2026.json)；
  - 对本仓导航而言，本条目补齐了「素数加性结构逆问题」与「正向哥德巴赫表示」的对照坐标系。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 未评审预印本与未启用 `nanoda`**：`provenance_tier` 为 `HIGH_RISK_PREPRINT_OR_AI`，`formalization.yaml` 标记 `review: status: unchecked`，`cfg_Ostmann` 设 `enable_nanoda: false`。
2. **切勿混淆「逆哥德巴赫猜想」与「二元强哥德巴赫猜想」**：Ostmann 定理说的是 $\mathbb{P}$ 不能（至多差有限集）分解为 $A + B$（$|A|, |B| \ge 2$），这是素数集的**加法不可分解性**；它既不解决也不直接缩减正向二元哥德巴赫猜想的奇偶障碍或圆法次弧缺口。
3. **7,716 文件体量与工具链差异**：`OAI/NumberTheory/Ostmann/` 是 Batch 8A 中规模最庞大的 Lean 目录（7,716 个 `.lean` 文件，锁定 Lean `v4.34.1`，早于本仓 `v4.36.0`），人工通读及本地全量重编译开销极大。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/013.md` 形式化边界与 Comparator JSON 配置（`cfg_Ostmann`），未通读 `paper.pdf` 全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — `lean/docs/013.md` 明确覆及任意 $A, B \subseteq \mathbb{Z}_{\ge 0}$ 且 $|A|, |B| \ge 2$ 及两无穷加项特例，但未逐行核对 Lean 签名中对称差与有限集的精确定义；
  - `log_and_boundary_terms`: `CAVEAT` — 未审读正文中的筛法与大筛对数界细节；
  - `sign_and_parity`: `CAVEAT` — 素数 $2$ 的偶性对小有限修改和集的边界影响未做人工检查；
  - `effectiveness_clarity`: `N/A` — 纯定性存在性/不可能性命题（对称差无穷），不涉及显式常数；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 配置限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑；
  - `scaling_edge_cases`: `CAVEAT` — 平凡情形 $|A| = 1$ 或 $|B| = 1$（平移素数集）由 $|A|, |B| \ge 2$ 正确排除，但未核对 Lean 声明；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，须每周跟踪更新；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与 7,716 文件规模，未本地编译亦未做 Python 验算。

## 7. L3 正文与源码获取指引

- 预印本 PDF（`2026-09-24`）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/the-additive-indecomposability-of-the-primes-September-24-2026/paper.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/013.md`（模块 `OAI/NumberTheory/Ostmann/`）
- 关联条目：[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) · [`openai-2026-jacobsthal-quadratic-bound`](./openai-2026-jacobsthal-quadratic-bound.md)
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
