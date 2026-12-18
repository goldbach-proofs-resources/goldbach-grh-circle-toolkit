# The joint Dickman law for consecutive integers (`openai-2026-joint-dickman-consecutive`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-joint-dickman-consecutive`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 012（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；预印本 `2026-09-24` `paper.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；定性自然密度无显式收敛速率；本次按约定免做纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）；无显式收敛速率常数（`constants_effective: false`）
- **关联障碍与模块**：[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`SmoothMoebiusKit`](../../../lean/GoldbachCircleToolkit/SmoothMoebiusKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

记 $P^+(n)$ 为正整数 $n$ 的最大素因子。经典的 Dickman 定理指出，单变量事件 $P^+(n) \le n^a$（$0 < a < 1$）具有自然密度 $\rho(1/a)$，其中 $\rho$ 为 Dickman 函数。Erdős 与 Pomerance 进一步提出**联合 Dickman 猜想**：相邻整数 $n$ 与 $n + 1$ 的归一化对数最大素因子 $\frac{\log P^+(n)}{\log n}$ 与 $\frac{\log P^+(n+1)}{\log n}$ 在**常自然密度（ordinary natural density）**下应当渐近独立，且每个边缘分布仍服从 Dickman 律；特别地，满足 $P^+(n) < P^+(n+1)$ 的正整数自然密度应恰为 $1/2$。

OpenAI Math Release 家族 012 预印本（2026 年 9 月 24 日）宣称在常自然密度下无条件证毕该猜想，并在 `OAI/NumberTheory/JointDickman/` 中给出 1,502 个 `.lean` 文件的形式化。在 2026 年乘性相关性前沿图谱中，本条目与同日发布的常平均二点 Chowla/Elliott 条目（[`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md)）及移位素数光滑性条目（[`openai-2026-weighted-dilation-shifted-primes`](./openai-2026-weighted-dilation-shifted-primes.md)）紧密呼应：前者处理振荡乘性函数 $\lambda(n)\lambda(n+1)$ 的常平均消去，本篇则处理光滑指示函数 $1_{P^+(n) \le n^a} 1_{P^+(n+1) \le n^b}$ 在常自然密度下的渐近独立性。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/012.md` 与 `cfg_Dickman` Comparator 配置：

1. **相邻整数联合 Dickman 定律（常自然密度）**：
   - 对任意 $0 < a, b < 1$，满足 $P^+(n) \le n^a$ 且 $P^+(n+1) \le n^b$ 的正整数 $n$ 的常自然密度收敛至 $\rho(1/a)\rho(1/b)$（无需对数平均）；
   - Comparator 校验定理：`OAI.JointDickmanPaper.joint_law`。
2. **最大素因子大小比较的对称 $1/2$ 密度**：
   - 事件 $P^+(n) < P^+(n+1)$ 与事件 $P^+(n+1) < P^+(n)$ 的常自然密度均等于 $1/2$；
   - Comparator 校验定理：`OAI.JointDickmanPaper.increasing_order` 与 `OAI.JointDickmanPaper.decreasing_order`。
3. **Comparator 接口与工程规模**：
   - Challenge 模块：`ComparatorChallenges.JointDickman`（`lean/ComparatorChallenges/JointDickman.lean`）；
   - Solution 模块：`OAI.NumberTheory.JointDickman.PaperMain`（目录 `OAI/NumberTheory/JointDickman/` 共 **1,502 个 `.lean` 文件**，Lean `v4.34.1`）；
   - 公理白名单严格为 `["propext", "Quot.sound", "Classical.choice"]`，但 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **二元光滑性相关性与常平均技术**：将相邻光滑性关联从对数密度推进至常自然密度，与常二点 Chowla（[`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md)）共享固定位移二元乘性解耦的核心难题；而在单变量 Dickman 渐近与延迟微分方程基础设施侧，可对照已形式化 Dickman $\varrho$ 渐近的 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md)。
- **与本仓工具库衔接**：
  - 对应本仓 [`SmoothMoebiusKit`](../../../lean/GoldbachCircleToolkit/SmoothMoebiusKit.lean)（光滑数分解与 Möbius 截断）与 [`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)（光滑尾界与 Rankin 技巧）；
  - 与 [`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md) 及 [`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) 互参：须注意本定理处理的是**固定相邻位移 $(n, n+1)$** 的光滑事件，而非哥德巴赫反射对 $(n, N - n)$（位移随目标 $N$ 同步增长）。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 未评审预印本与未复审标记**：`provenance_tier` 为 `HIGH_RISK_PREPRINT_OR_AI`，`formalization.yaml` 标记 `review: status: unchecked`，`cfg_Dickman` 设 `enable_nanoda: false`。
2. **无显式收敛速率且限于 $(n, n+1)$**：`joint_law` 与 `increasing_order` / `decreasing_order` 均为定性自然密度极限（未给出误差阶与有效常数，`constants_effective: false`），且未覆盖随 $N$ 增长的反射对 $(n, N-n)$。
3. **工具链版本差异**：1,502 个 `.lean` 文件锁定 Lean `v4.34.1`（早于本仓 `v4.36.0`），严禁镜像第三方源码。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/012.md` 形式化边界与 Comparator JSON 配置（`cfg_Dickman`），未通读 `paper.pdf` 全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 说明限定 $0 < a, b < 1$ 及相邻平移 $(n, n+1)$，未人工核查 Lean 中 Dickman 函数 $\rho$ 与自然密度的确切定义；
  - `log_and_boundary_terms`: `CAVEAT` — 未审读正文边界与小素因子截断余项；
  - `sign_and_parity`: `CAVEAT` — 涉及光滑性解耦而非直接符号振荡，但方法依赖二元相关性控制，本次未做正文纸笔复核；
  - `effectiveness_clarity`: `CAVEAT` — 定性密度收敛，无有效误差界（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 配置限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑；
  - `scaling_edge_cases`: `CAVEAT` — $0 < a, b < 1$ 严格排除 $0, 1$ 退化端点，$P^+(n) = P^+(n+1)$ 仅可能于 $n=1$ 或不可能发生（因 $\gcd(n, n+1)=1$），但未核对 Lean 对 $n = 0, 1$ 的处理细节；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，须持续跟踪版本更新；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与 1,502 文件规模，未本地编译亦未做 Python 验算。

## 7. L3 正文与源码获取指引

- 预印本 PDF（`2026-09-24`）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/012.md`（模块 `OAI/NumberTheory/JointDickman/`）
- 关联条目：[`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md) · [`openai-2026-weighted-dilation-shifted-primes`](./openai-2026-weighted-dilation-shifted-primes.md) · [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md)
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
