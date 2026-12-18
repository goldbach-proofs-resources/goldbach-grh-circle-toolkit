# Positive lower density of large prime gaps (`openai-2026-large-prime-gaps-density`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-large-prime-gaps-density`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 数学预印本与部分推论 Lean 4 形式化，周更追踪**）
- **作者与出处**：OpenAI，`openai/math` Family 026（2026-09-25，Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；**重要范围边界**：`lean/docs/026.md` 明示 56 个 Lean 文件仅形式化了素数比值递增推论，未直接将任意 $C>0$ 大素数间隙主定理纳入 Comparator）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：无直接关联哥德巴赫障碍（`related_barriers: []`） · [`ExplicitChebyshevMertensKit.lean`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`PrimeReciprocalBoundsKit.lean`](../../../lean/GoldbachCircleToolkit/PrimeReciprocalBoundsKit.lean)、[`SelbergSieveKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)

## 2. 核心问题与一页导读

记 $p_n$ 为第 $n$ 个素数。关于大于平均间隔常数倍的相邻素数间隙 $p_{n+1} - p_n > C \log p_n$，经典方法（如 Rankin、Ford–Green–Konyagin–Maynard–Tao）可得到极大间隙的发散增长，但**对每个固定常数 $C > 0$ 是否都有正下密度的素数指标满足 $p_{n+1} - p_n > C \log p_n$**，以及由此导出的 Erdős–Prachar 问题——**满足 $p_n/n < p_{n+1}/(n+1)$ 的指标 $n$ 是否具有正下渐近密度**——此前长期开放。

OpenAI Math Release 的 **Family 026**（2026-09-25）在预印本 `main.pdf` 中宣称对任意固定 $C > 0$ 证明了超过 $C \log p_n$ 的相邻素数间隙在全部充分大素数初段中均占正比例（下界常数依赖 $C$），并推出 Erdős–Prachar 素数比值递增指标具正下密度。但必须特别注意：**配套的 Lean 4 补充形式化（56 个 `.lean` 文件）在 `lean/docs/026.md` 中明确限定为仅覆盖 Erdős–Prachar 素数比值推论**。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/026.md` 与 `ComparatorChallenges/PrimeGaps.json`，论文宣称与形式化覆盖严格区分如下：

1. **论文主宣称（`main.pdf`，未直接作为独立任意 $C$ Comparator 陈述）**：对每个固定 $C > 0$，存在仅依赖 $C$ 的正常数下界，使得在每个充分大的素数初段中，满足 $p_{n+1} - p_n > C \log p_n$ 的相邻素数间隙均占据正比例。
2. **Erdős–Prachar 素数比值推论（`OAI.Problem344.large_gaps_and_ratio_density`）**：满足 $p_n/n < p_{n+1}/(n+1)$ 的指标集合 $n$ 具有正下渐近密度（即归一化素数序列 $p_n/n$ 的递增位置集合具正下密度）。
3. **Comparator 形式化架构与严格边界**：
   - 挑战模块：`ComparatorChallenges.PrimeGaps`；
   - 解答模块：`OAI.NumberTheory.PrimeGaps.RatioCorollary`（`OAI/NumberTheory/PrimeGaps/` 共 56 个 `.lean` 文件）；
   - `lean/docs/026.md` 原文界定：*"The formalized supplement proves that the indices $n$ for which $p_n/n < p_{n+1}/(n+1)$ have positive lower asymptotic density... This is the prime-ratio corollary associated with the paper's theorem on a positive lower density of large prime gaps."*；
   - 允许公理：`["propext", "Quot.sound", "Classical.choice"]`，`enable_nanoda: false`，未列入 `lean/formalization.yaml`（全仓 `review.status` 为 `unchecked`），下密度比例无显式有效常数（`constants_effective: false`）。

## 4. 关键方法机制与本仓工具库衔接

- **与本仓素数分布与筛法模块的关系**：本仓 [`ExplicitChebyshevMertensKit.lean`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`PrimeReciprocalBoundsKit.lean`](../../../lean/GoldbachCircleToolkit/PrimeReciprocalBoundsKit.lean) 与 [`SelbergSieveKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 提供素数显式计数、倒数和界与 Selberg 筛法基础工具（另可对照已入库的线性筛形式化条目 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md)）。
- **对哥德巴赫路线的边界**：素数大间隙的正下密度揭示了素数序列的局部稀疏涨落，但不直接推进二元哥德巴赫的偶数表法下界或突破奇偶性屏障。

## 5. 已知勘误、边界局限与排雷警示

- **严防把推论形式化误作主定理形式化**：尽管定理名写作 `OAI.Problem344.large_gaps_and_ratio_density`，解答模块名 `RatioCorollary` 与 `lean/docs/026.md` 均明示其范围是素数比值递增推论 $p_n/n < p_{n+1}/(n+1)$，不可误报为对所有 $C > 0$ 的 $p_{n+1} - p_n > C \log p_n$ 正下密度主定理已获完整 Comparator 覆盖。
- **未经同行评审且未独立核验**：2026-09-25 AI 预印本，未入 `lean/formalization.yaml`（全仓 `review.status: unchecked`），关闭了 `nanoda`，且未给出关于 $C$ 的显式密度下界。
- **版本与合规边界**：上游锁定 Lean `v4.34.1`（与本仓 `v4.36.0` 不同），不镜像第三方 `.lean` 源码或 PDF。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/026.md` 形式化边界与 Comparator JSON 配置（未在本地编译外部 Lean 源码）。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据边界核查
- **核对清单与实证**：
  - 核对 `preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/README.md`、`CONTENTS.md`（Family 026）与 `lean/docs/026.md`，确认 PDF 路径为 `main.pdf`、日期为 2026-09-25，并精准记录 `lean/docs/026.md` 界定的推论范围边界；
  - 核对 `ComparatorChallenges/PrimeGaps.json`，确认 `solution_module` 为 `OAI.NumberTheory.PrimeGaps.RatioCorollary`、`theorem_names` 为 `["OAI.Problem344.large_gaps_and_ratio_density"]`、标准三公理、`enable_nanoda: false`，且未列入 `lean/formalization.yaml`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 已记录主定理与素数比值推论的覆盖边界，但未逐行审阅 `PrimeGaps.lean` 与 `main.pdf`；
  - `log_and_boundary_terms`: `CAVEAT` — 免做人工纸笔重证与 $\log p_n$ 阈值边界核验；
  - `sign_and_parity`: `CAVEAT` — 大素数间隙通常涉及筛法或覆盖系统机制，本次未审阅 `main.pdf` 内部证明；
  - `effectiveness_clarity`: `CAVEAT` — 下密度比例对 $C$ 的依赖为非显式，且未核对全文常数；
  - `circularity_hidden_assumptions`: `CAVEAT` — 配置仅允标准三公理，但未本地编译或核查 `RatioCorollary` 依赖链；
  - `scaling_edge_cases`: `CAVEAT` — 未检验 $n=1$ 或下标偏移（0-based vs 1-based）在 Lean 陈述中的定义；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，未入 `formalization.yaml` 且 `review.status: unchecked`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean `v4.34.1` 源码、`enable_nanoda: false`，且按约定跳过 Python 验算脚本。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id openai-2026-large-prime-gaps-density
```
- 预印本 PDF（锁定提交 `0a7d702ba75d`）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf`
- 形式化范围文档：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/026.md`
- Comparator 挑战与配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PrimeGaps.lean` · `PrimeGaps.json`
- 版权与合规说明：上游为 Apache-2.0 开源仓库，本仓仅保存索引与边界审计摘要，绝不镜像第三方 PDF 或 `.lean` 文件。
