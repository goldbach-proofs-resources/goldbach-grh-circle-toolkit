# An unconditional first moment for cubic Gauss sums (`openai-2026-patterson-cubic-gauss-sums`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-patterson-cubic-gauss-sums`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 数学预印本与 Lean 4 形式化发布，周更追踪**）
- **作者与出处**：OpenAI，`openai/math` Family 023（2026-09-25，Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；按约定仅核对仓内目录/README/摘要、`lean/docs/023.md` 与 `ComparatorChallenges/PattersonFirstMoment.json`，未做人工纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`——全本原 Eisenstein 素数情形，不附加额外猜想前提）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)、[`B14-frey-curves-redei-theta3-walsh`](../../route_barriers_2026.json) · [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

三次 Gauss 和（cubic Gauss sums）在素数模上的分布由 Kummer 与 Patterson 提出经典统计问题。1979 年 Heath-Brown 与 Patterson 证明归一化三次 Gauss 和的辐角在素数上均匀分布，但**不加额外平滑或条件假设的一阶矩（Patterson 第一矩猜想）**长期悬而未决——在主项尺度 $X^{5/6}/\log X$ 上分离出精确正主项并同时控制所有非零角向 Fourier 模态，需要跨越三次 theta 函数与双线性/解析数论的深层相消瓶颈。

OpenAI Math Release 的 **Family 023**（2026-09-25）宣称无条件证毕所有本原 Eisenstein 素数（含一对共轭）上的 Patterson 锐截断一阶矩渐近公式，同时给出全部整数角向模态的比较定理与任意固定非零角向模态的 $o(X^{5/6}/\log X)$ 相消。仓库同时附带 3,579 个 Lean `v4.34.1` 文件（`OAI/NumberTheory/CubicMoment/` 下 3,549 个文件与 `CubicGauss/` 下 30 个文件）及 Comparator 挑战配置 `PattersonFirstMoment.{lean,json}`。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/023.md` 与 `ComparatorChallenges/PattersonFirstMoment.json`，主要结果与形式化边界如下：

1. **锐截断一阶矩主项（`OAI.CubicFirstMoment.patterson_firstMoment`）**：对范数不超过 $X$ 的全部本原 Eisenstein 素数（包含共轭对）上的归一化三次 Gauss 和求平均，无条件给出显式正主项
   $$\frac{6}{5} c_* \frac{X^{5/6}}{\log X}, \qquad c_* = \frac{(2\pi)^{2/3}}{3\Gamma(2/3)}.$$
2. **整数角向 Fourier 模态比较（`OAI.CubicFirstMoment.patterson_angularComparison`）**：对素数辐角的任意整数 Fourier 模态给出相应的角向比较公式。
3. **非零角向模态相消（`OAI.CubicFirstMoment.patterson_angularCancellation`）**：对每个固定的非零整数角向 Fourier 模态，在第一矩尺度上证明 $o(X^{5/6}/\log X)$ 阶相消。
4. **Comparator 形式化架构与范围**：
   - 挑战模块：`ComparatorChallenges.PattersonFirstMoment`；
   - 解答模块：`OAI.NumberTheory.CubicMoment.Theta.CubicThetaMains`（代码库规模：`OAI/NumberTheory/CubicMoment/` 3,549 `.lean` + `CubicGauss/` 30 `.lean` = 3,579 `.lean`）；
   - 允许公理：`["propext", "Quot.sound", "Classical.choice"]`，但配置文件中 `enable_nanoda: false`，且 Family 023 **未列入** `lean/formalization.yaml`（全仓 `review.status` 为 `unchecked`）。
   - 定量边界：主项系数 $c_*$ 显式给出，但误差项与角向相消为渐近形式，无显式有效常数（`constants_effective: false`）。

## 4. 关键方法机制与本仓工具库衔接

- **解法模块线索**：从 `PattersonFirstMoment.json` 指向的解答模块 `OAI.NumberTheory.CubicMoment.Theta.CubicThetaMains` 与 `lean/docs/023.md` 可见，形式化证明围绕三次 theta 级数 / 元辛（metaplectic）结构与锐截断一阶矩展开；本次未审阅 `paper.pdf` 内部技术细节，不对其具体筛法或解析引理作未实证推断。
- **与本仓工具库与障碍的边界关系**：
  - 指数和矩与色散估计与本仓 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 及 [`WeilDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 属于同大类解析指数和基础设施，且三次互反 / theta 级数结构在概念上相邻于 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) 与 [`B14-frey-curves-redei-theta3-walsh`](../../route_barriers_2026.json)；
  - **关键排雷**：Patterson 三次 Gauss 和一阶矩研究的是 Eisenstein 素数上三次特征和的全局平均，**不解决**二元哥德巴赫猜想在固定目标 $N$ 上遇到的模 $N$ Kloosterman 分数退化（`B13`）或二次互反符号抵消（`B14`）；
  - 跨仓工程提醒：上游 `openai/math` 锁定 Lean `v4.34.1`（低于本仓 `v4.36.0`）且严禁复制第三方 `.lean` 代码入本仓（参见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) 与 `CONTRIBUTING.md` §7）。

## 5. 已知勘误、边界局限与排雷警示

- **未经同行评审且未独立复验**：本条目属 AI 生成的 2026-09-25 预印本，全仓 `lean/formalization.yaml` 标记 `review: status: unchecked`，且 Family 023 本身未进入 `formalization.yaml` 索引表。
- **关闭 `nanoda` 且未本地编译**：`PattersonFirstMoment.json` 明确设置 `enable_nanoda: false`，外部 3,579 个 `.lean` 文件体量庞大（仓库 `lean/README.md` 提示全量编译可能触发 Linux `vm.max_map_count` 内存映射瓶颈），本次未在本地复验其内核检查或核对 `PattersonFirstMoment.lean` 内部定义是否与经典 Patterson 陈述完全等价。
- **非有效余项**：主项系数虽显式，但 $o(X^{5/6}/\log X)$ 余项无显式有效界，不可直接用于有限区间显式数值推演。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/023.md` 形式化边界与 Comparator JSON 配置（未在本地编译外部 Lean 源码）。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据边界核查
- **核对清单与实证**：
  - 核对 `preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026/README.md`、`CONTENTS.md`（Family 023）与 `lean/docs/023.md`，确认标题、日期（2026-09-25）、主项表达式 $\frac{6}{5} c_* X^{5/6}/\log X$（$c_* = (2\pi)^{2/3}/(3\Gamma(2/3))$）及全本原 Eisenstein 素数（含共轭）范围一致；
  - 核对 `ComparatorChallenges/PattersonFirstMoment.json`，确认 `challenge_module`、`solution_module`、`theorem_names`（3 条）、`permitted_axioms`（标准三公理）及 `enable_nanoda: false`；确认 `lean/formalization.yaml` 未收录 Family 023 且全仓 `review.status` 为 `unchecked`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 仅核对摘要与 `lean/docs/023.md` 描述，未逐行审阅 `PattersonFirstMoment.lean` 与 `paper.pdf` 量化细节；
  - `log_and_boundary_terms`: `CAVEAT` — 免做人工纸笔重证与余项核验；
  - `sign_and_parity`: `N/A` — 三次 Gauss 和一阶矩问题，非筛法奇偶性估计；
  - `effectiveness_clarity`: `CAVEAT` — 主项常数显式但余项非有效，且未核对 `paper.pdf` 是否给出显式次主项；
  - `circularity_hidden_assumptions`: `CAVEAT` — 配置仅允许标准三公理，但未本地编译也未审计自定义定义与依赖链；
  - `scaling_edge_cases`: `CAVEAT` — 未手工检验小 $X$ 与共轭素数边界定义；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，未入 `formalization.yaml` 且 `review.status: unchecked`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean `v4.34.1` 源码、`enable_nanoda: false`，且按约定跳过 Python 验算脚本。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id openai-2026-patterson-cubic-gauss-sums
```
- 预印本 PDF（锁定提交 `0a7d702ba75d`）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/An-unconditional-first-moment-for-cubic-Gauss-sums-September-25-2026/paper.pdf`
- 形式化范围文档：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/023.md`
- Comparator 挑战与配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PattersonFirstMoment.lean` · `PattersonFirstMoment.json`
- 版权与合规说明：上游为 Apache-2.0 开源仓库，本仓仅保存索引与边界审计摘要，绝不镜像第三方 PDF 或 `.lean` 文件。
