# Quasipolynomial Bounds for Arithmetic Progressions (`openai-2026-erdos-reciprocal-quasipoly-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-erdos-reciprocal-quasipoly-ap`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 数学预印本与定性推论 Lean 4 形式化，周更追踪**）
- **作者与出处**：OpenAI，`openai/math` Family 159（2026-09-23，Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean `v4.34.1`；附公开推理轨迹 `reasoning_traces/quasipolynomial-arithmetic-progressions.pdf`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；**重要范围边界**：`lean/docs/159.md` 明示定量 $r_k(N)$ 上界位于 Comparator 陈述范围之外，仅形式化了定性的 Erdős 倒数和猜想推论）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`PrimeReciprocalBoundsKit.lean`](../../../lean/GoldbachCircleToolkit/PrimeReciprocalBoundsKit.lean)、[`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md)、[`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

Erdős 倒数和猜想（Erdős–Turán 猜想，Erdős Problem #3）断言：任何正整数子集 $A \subseteq \mathbb{Z}_{\ge 1}$ 若满足 $\sum_{a \in A} 1/a = \infty$，则必包含任意有限长度 $k$ 的非常数等差数列。由于素数倒数和发散（$\sum_p 1/p = \infty$），该猜想直接蕴含 Green–Tao 素数等差数列定理，其定量核心在于将 Szemerédi 定理中无 $k$ 项等差数列子集的最大基数 $r_k(N)$ 压至比 $N/\log N$ 严格更小的尺度（继 Kelley–Meka 2023 年在 $k=3$ 取得拟多项式界之后，一般 $k \ge 4$ 长期落后于双/多对数尺度）。

OpenAI Math Release 的 **Family 159**（2026-09-23）宣称对每个固定 $k \ge 3$ 均建立拟多项式密度节省 $r_k(N) \le C_k N \exp(-c_k(\log N)^{\varepsilon_k})$，从而直接导出 Erdős 倒数和猜想。仓库同时公开了该篇的推理轨迹 PDF 与 `ComparatorChallenges/ErdosReciprocal.lean`，但 `lean/docs/159.md` 明确指出 **Comparator 仅覆盖定性的倒数和发散推论，未涵盖定量 $r_k(N)$ 上界**。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/159.md` 与 `ComparatorChallenges/ErdosReciprocal.json`：

1. **论文定量主宣称（`paper.pdf`，位于 Comparator 陈述范围之外）**：对每个固定整数 $k \ge 3$，存在仅依赖 $k$ 的正常数 $C_k, c_k, \varepsilon_k > 0$，使得 $\{1, \ldots, N\}$ 中任意不含非常数 $k$ 项等差数列的子集基数满足
   $$r_k(N) \le C_k N \exp\bigl(-c_k (\log N)^{\varepsilon_k}\bigr).$$
2. **Erdős 倒数和猜想推论（`OAI.Erdos3.manuscriptReciprocalProgressionTheorem`）**：任何倒数和发散的正整数集合对任意有限长度均包含正公差等差数列。
3. **Comparator 形式化架构与严格边界**：
   - 挑战模块：`ComparatorChallenges.ErdosReciprocal`；
   - 解答模块：`OAI.Combinatorics.Progressions.Main`；
   - `lean/docs/159.md` 原文界定：*"The selected theorem is the reciprocal-sum consequence. The paper's quantitative upper bound for the largest progression-free subset of $\{1,\ldots,N\}$ is outside this statement."*；
   - 允许公理：`["propext", "Quot.sound", "Classical.choice"]`，`enable_nanoda: false`，未列入 `lean/formalization.yaml`（全仓 `review.status` 为 `unchecked`），定量常数非显式（`constants_effective: false`）。

## 4. 关键方法机制与本仓工具库衔接

- **直接衔接 [`B12-green-tao-and-moments`](../../route_barriers_2026.json) 屏障**：
  - 结合本仓 [`PrimeReciprocalBoundsKit.lean`](../../../lean/GoldbachCircleToolkit/PrimeReciprocalBoundsKit.lean) 给出的素数倒数和显式下界（$\sum_{p \le x} 1/p \to \infty$），Erdős 倒数和猜想自动覆盖素数中的任意长等差数列（Green–Tao 情形）；
  - **关键结构边界**：正如 [`B12-green-tao-and-moments`](../../route_barriers_2026.json) 与 [`PARITY_BARRIERS_AND_2026_ROUTES.md`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md) 所系统论证，等差数列属于**有限复杂度**线性型，而二元哥德巴赫方程 $p + p' = N$ 的线性部 $(n, N-n)$ 成比例，属于**无穷复杂度**二元相关性问题；即便在所有 $k \ge 3$ 上均拥有拟多项式 Szemerédi 密度界，仍无法绕开高阶矩与稠密模型转移对单个目标偶数 $N$ 无能为力的根本障碍（不可排除密度为零的例外集）。
- **推理轨迹资源**：本条目是 `openai/math` 少数公开配套 `reasoning_traces/quasipolynomial-arithmetic-progressions.pdf` 的项目之一，便于人类研究者后续追踪其高阶加性组合架构。

## 5. 已知勘误、边界局限与排雷警示

- **定量界不在 Comparator 形式化范围内**：切勿把 `ErdosReciprocal.lean` 误读为已经形式化证毕一般 $k \ge 3$ 的拟多项式上界 $r_k(N) \le C_k N \exp(-c_k(\log N)^{\varepsilon_k})$；`lean/docs/159.md` 明确将定量上界排除在 Comparator 挑战陈述之外。
- **未经同行评审且未独立核验**：2026-09-23 AI 预印本，未编入 `lean/formalization.yaml`（全仓 `review.status: unchecked`），`ErdosReciprocal.json` 关闭了 `nanoda`，且未在本地编译或核查 `paper.pdf` 全文。
- **版本与合规边界**：上游锁定 Lean `v4.34.1`（低于本仓 `v4.36.0`），不镜像第三方 PDF 或 `.lean` 源码。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/159.md` 形式化边界与 Comparator JSON 配置（未在本地编译外部 Lean 源码）。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据边界核查
- **核对清单与实证**：
  - 核对 `preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/README.md`、`CONTENTS.md`（Family 159）与 `lean/docs/159.md`，确认日期（2026-09-23）、$r_k(N)$ 定量公式以及 `lean/docs/159.md` 关于定量上界在 Comparator 陈述之外的明确说明；
  - 核对 `ComparatorChallenges/ErdosReciprocal.json`，确认 `solution_module` 为 `OAI.Combinatorics.Progressions.Main`、`theorem_names` 为 `["OAI.Erdos3.manuscriptReciprocalProgressionTheorem"]`、标准三公理、`enable_nanoda: false`，且未列入 `lean/formalization.yaml`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 已准确记录定量 $r_k(N)$ 界在 Comparator 陈述之外的边界，但未逐行审阅 `ErdosReciprocal.lean` 与 `paper.pdf`；
  - `log_and_boundary_terms`: `CAVEAT` — 免做人工纸笔重证与 $\exp(-c_k(\log N)^{\varepsilon_k})$ 指数依赖核验；
  - `sign_and_parity`: `N/A` — 加性组合等差数列密度上界，非筛法奇偶性估计；
  - `effectiveness_clarity`: `CAVEAT` — $C_k, c_k, \varepsilon_k$ 仅依赖 $k$ 但元数据未给出显式表达式；
  - `circularity_hidden_assumptions`: `CAVEAT` — 配置仅允标准三公理，但未本地编译或核查倒数和发散定义；
  - `scaling_edge_cases`: `CAVEAT` — 未核查 $k=1,2$ 或小 $N$ 退化情形在 Lean 陈述中的边界处理；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，未入 `formalization.yaml` 且 `review.status: unchecked`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean `v4.34.1` 源码、`enable_nanoda: false`，且按约定跳过 Python 验算脚本。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id openai-2026-erdos-reciprocal-quasipoly-ap
```
- 预印本 PDF（锁定提交 `0a7d702ba75d`）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf`
- 配套推理轨迹 PDF：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/reasoning_traces/quasipolynomial-arithmetic-progressions.pdf`
- 形式化范围文档：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/159.md`
- Comparator 挑战与配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ErdosReciprocal.lean` · `ErdosReciprocal.json`
- 版权与合规说明：上游为 Apache-2.0 开源仓库，本仓仅保存索引与边界审计摘要，绝不镜像第三方 PDF 或 `.lean` 文件。
