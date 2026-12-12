# TauCeti: Collaborative AI-Authored Formal Mathematics Library in Lean 4 (`tauceti-2026-lean-math-library`)

## 1. 元信息与适用定位

- **规范 ID**：`tauceti-2026-lean-math-library`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Tau Ceti Project Contributors（由 Lean FRO 与 Mathlib Initiative 联合孵化），[`TauCetiProject/TauCeti`](https://github.com/TauCetiProject/TauCeti)（Apache-2.0，Lean `v4.37.0-rc1`，53,217 个 `.lean` 文件，锁定提交 `53445a2072f8b02edac1151bc367cc3c4a725463`，2026-12-11）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Apache-2.0 许可完全兼容，三仓治理架构与 `TauCeti/NumberTheory/` 解析数论目录经 GitHub API 实测核验；须高度注意其快速滚动 `v4.37.0-rc1` 工具链超前于本仓 `v4.36.0`、53,217 文件体量庞大、AI 编撰定义须经声明级空真/垃圾值复审，且本次未本地编译）
- **核心假设**：以通用形式化基础数学库定位，总体属无条件（`unconditional`）基础设施；常数有效性随具体子模块而异（`constants_effective: null`）
- **关联障碍与模块**：无直接阻塞障碍；模块 [`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)、[`DirichletSeriesAbelTailKit`](../../../lean/GoldbachCircleToolkit/DirichletSeriesAbelTailKit.lean)、[`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`ChebyshevThetaKit`](../../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean)

## 2. 核心问题与一页导读

随着大模型与 Lean 4 证明搜索能力高速跃升，如何把大量 AI 生成的形式化基础数学沉淀为可复用、与 Mathlib 兼容且免受垃圾值/空真陈述污染的公共基础设施，成为 2026 年形式化数学生态的关键课题。**Tau Ceti** 由 Lean FRO 与 Mathlib Initiative 共同孵化，确立了「**人类控路线图、AI 写实现、AI 对抗审稿、自动队列合并**」的大规模协作范式：截至 2026-12-11 已积累 **53,217 个 `.lean` 文件**，与作为独立项目档案库的 Lean Pool 互补，并已沉淀出涵盖圆法、Chebyshev、Burgess、Abel 求和、殆素数与自守形式的活跃数论目录。

## 3. Lean 已证核心与显式假设边界总表

### 三仓协作治理架构（核对自 README）

| 仓库 | 责任主体 | 核心职能 |
| :--- | :--- | :--- |
| `TauCetiProject/TauCetiRoadmap` | 人类主导与审阅 | 撰写并审核路线图（明确聚焦基础数学，主动避让前沿研究登记与学生项目意向） |
| `TauCetiProject/TauCeti` | AI 代理编撰 | 全部 Lean 4 实现（Apache-2.0；跟随 Mathlib `master` 每小时自动跟进依赖） |
| `TauCetiProject/TauCetiReview` | 人类写 rubric / AI 执行 | **对抗式审稿**（专门猎捕误形式化、空真陈述与「地毯下藏包袱」），配合自动合并队列 `gerat` |

### `TauCeti/NumberTheory/` 实测活跃目录摘录（GitHub API 2026-12-11 实时核验）

直接列举 `TauCeti/NumberTheory/` 目录已确认存在以下与哥德巴赫及解析数论高度相关的模块/子目录：
- **圆法、指数和与素数分布**：`CircleMethod/`、`Chebyshev/`、`ExponentialSum/`、`FareySequence.lean`、`Discrepancy/`、`EffectiveBounds/`、`Explicit/`、`ExplicitBounds/`；
- **特征、Dirichlet 级数与筛法/殆素数**：`AddCharacter/`、`DirichletCharacter/`、`ArithmeticDirichletSeries/`、`ArithmeticFunction/`、`EulerProduct/`、`Burgess/`、`AbelSummation.lean`、`AlmostPrime.lean`、`Admissible/`、`Divisors.lean`；
- **自守形式与代数数论支撑**：`AutomorphicForms/`、`CuspTruncationSet.lean`、`ClassNumberOne/`、`BinaryQuadraticForm/`、`Enclosure/`。

## 4. 关键方法机制与本仓工具库衔接

- **质量门禁与缓存体系**：CI 对改动模块运行完整 Mathlib 环境 linter、docstring、抑制检查与公理审计（`lake test` / `lake lint` 限制单新文件 $\le 1{,}250$ 行），并独立维护公共预构建 olean 缓存（`scripts/lake-cache-get.sh`）与每 3 小时自动刷新的 `doc-gen4` API 文档（`https://taucetiproject.org/docs/`）。
- **版本锁定安全规范**：README 特别规定下游项目**绝不应锁定未打标签的 `main` 提交**（未经安全审计），而应锁定带安全审计的 toolchain tag（如 `v4.36.0`）或每日快照 `main-YYYY-MM-DD`。
- **与本仓的对照与复用边界**：本仓在 `v4.36.0` 下独立维护精简纯 Mathlib 引擎（如 [`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)、[`DirichletSeriesAbelTailKit`](../../../lean/GoldbachCircleToolkit/DirichletSeriesAbelTailKit.lean)、[`CoprimeRamanujanExponentialKit`](../../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean)、[`ChebyshevThetaKit`](../../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean)），遵循 `CONTRIBUTING.md` 绝不整文件镜像 `TauCeti` 的 `.lean` 代码；在需要借鉴其基础数论 API 设计（例如 Ramanujan 和、Type-I 界或除数界）时，应先比对 `docs/SOURCE_SHA` 对应版本并用本仓 `scripts/audit_statements.py` 审计声明无垃圾值陷阱后再独立适配。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 形式化定义的先验不可信原则**：README 原话直言 *"AI formalized definitions are, a priori, untrustworthy"*，并指出真正信任需靠下游更多定理交叉印证与定义链深审计；因此绝不可仅凭 `TauCeti` 编译通过就盲目假设某声明等价于教科书定理，引用任何单条定理均须逐行核对定义链与边界条件。
2. **工具链版本超前与超大规模**：当前快照运行于 `leanprover/lean4:v4.37.0-rc1` 且每小时跟随 Mathlib `master` 滚动更新，高于本仓锁定的 `v4.36.0`；全仓已达 53,217 个 `.lean` 文件，若未命中 `scripts/lake-cache-get.sh` 公共缓存，从零源码构建将耗时数小时。
3. **无堆叠 PR 与边界红线**：本项目不负责前沿新论文的首次形式化（其 Collaboration 章节明确通过 `project-intentions` 机制避让前沿课题与学生项目），也不直接充当同行评审文献替代品。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 形式化工具核查（GitHub API `TauCetiProject/TauCeti@53445a2072f8` + 完整 383 行 README 与 `TauCeti/NumberTheory/` 目录实时核验）
- **核查范围声明**：本次核查通过 GitHub API 实测核实了锁定提交 `53445a2072f8b02edac1151bc367cc3c4a725463`（`2026-12-11T05:27:04Z`）、Apache-2.0 许可证、`leanprover/lean4:v4.37.0-rc1`、53,217 个 `.lean` 文件计数、全部 383 行 README 内容及 `TauCeti/NumberTheory/` 实时子目录清单；**未在本地克隆编译任何 `.lean` 文件，亦未逐条审计具体数论模块内部定理定义**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 大型公共库涵括数万文件，单条数论声明的量词严密性须在使用时按模块逐条审计；
  - `log_and_boundary_terms`: `N/A` — 本条目审计对象为综合数学基础设施库与治理架构，非单一解析不等式论文；
  - `sign_and_parity`: `N/A` — 同上，不涉及单一哥猜符号/奇偶不等式；
  - `effectiveness_clarity`: `CAVEAT` — 库内同时包含抽象存在性与 `EffectiveBounds`/`ExplicitBounds` 子目录，有效性须按具体声明核定；
  - `circularity_hidden_assumptions`: `CAVEAT` — 尽管启用 staging 传递公理审计与对抗式审稿，AI 编撰定义仍需下游独立核验以防空真陈述；
  - `scaling_edge_cases`: `PASS` — 独立公共 olean 缓存、`doc-gen4` 3 小时刷新与 `SOURCE_SHA` 校验机制在大规模下架构完备；
  - `citation_and_errata`: `CAVEAT` — 快速滚动非同行评审开源代码库，须严格按 toolchain tag 或 `main-YYYY-MM-DD` 快照引用；
  - `empirical_or_formal_check`: `CAVEAT` — 经 GitHub API 实测验证了文件规模（53,217 个 `.lean`）、工具链（`v4.37.0-rc1`）与 `TauCeti/NumberTheory/` 关键模块清单，未在本机执行 `lake build`。

## 7. L3 正文与源码获取指引

- 主仓锁定快照：`https://github.com/TauCetiProject/TauCeti/tree/53445a2072f8b02edac1151bc367cc3c4a725463`
- 路线图与审稿工具：`https://github.com/TauCetiProject/TauCetiRoadmap` · `https://github.com/TauCetiProject/TauCetiReview`
- 在线 API 文档：`https://taucetiproject.org/docs/`（精确提交见 `/docs/SOURCE_SHA`）
- **版权红线说明**：Apache-2.0 开源项目，完全兼容本仓 MIT/Apache-2.0 边界；遵循 `CONTRIBUTING.md` 绝不镜像任何第三方 `.lean` 源码入本仓，仅保存独立索引与治理范围审校摘要。
