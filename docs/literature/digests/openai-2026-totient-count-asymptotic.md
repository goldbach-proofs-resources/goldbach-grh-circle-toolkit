# An asymptotic formula for the number of totients (`openai-2026-totient-count-asymptotic`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-totient-count-asymptotic`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 数学预印本与 Lean 4 形式化发布，周更追踪**）
- **作者与出处**：OpenAI，`openai/math` Family 024（2026-09-25，Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；按约定仅核对仓内目录/README/摘要、`lean/docs/024.md` 与 `ComparatorChallenges/TotientAsymptotic.json`，未做人工纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：无直接关联哥德巴赫障碍（`related_barriers: []`） · [`TotientReciprocalSumKit.lean`](../../../lean/GoldbachCircleToolkit/TotientReciprocalSumKit.lean)、[`TotientReciprocalTailKit.lean`](../../../lean/GoldbachCircleToolkit/TotientReciprocalTailKit.lean)、[`ExplicitChebyshevMertensKit.lean`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)

## 2. 核心问题与一页导读

记 $V(x)$ 为不超过 $x$ 的不同欧拉函数值（totients，即满足 $\varphi(n)=v$ 有解的整数 $v \le x$）的个数。继 Pillai、Erdős、Maier–Pomerance 与 Ford（1998 年确定 $V(x)$ 的精确数量级）之后，寻找 $V(x)$ 的真正渐近等价公式以及回答 Erdős–Hall 提出的正则变化问题「是否对任意固定 $c > 0$ 均有 $V(cx)/V(x) \to c$」一直是乘法数论的著名难题。

OpenAI Math Release 的 **Family 024**（2026-09-25）宣称给出 $V(x)$ 的显式渐近等价公式——其主项包含一个由有限算术逼近数据均匀收敛决定的正有界相依因子（phase-dependent factor）——由此直接推出 $V(cx)/V(x) \to c$，并同步给出按最小原像 $\ell(v) = \min\{n \ge 1 : \varphi(n) = v\} \in (kx, (k+1)x]$ 分类的伴随计数渐近。配套 810 个 Lean `v4.34.1` 文件（`OAI/NumberTheory/TotientAsymptotic/`）与两份 Comparator 挑战陈述。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/024.md` 与 `ComparatorChallenges/TotientAsymptotic.json`，核心声明与形式化边界如下：

1. **总计数渐近与 Erdős–Hall 缩放极限（`OAI.TotientAsymptotic.totient_asymptotic_formula`）**：由有限算术逼近构造显式正有界相依主项，证明 $V(x)$ 与该主项之比趋于 $1$，并特别推出对每个固定 $c > 0$ 有 $V(cx)/V(x) \to c$。
2. **最小原像区间加权计数（`OAI.TotientAsymptotic.weighted_totient_asymptotic`、`coefficient_nonnegative`、`weighted_totient_one_two`）**：对满足 $kx < \ell(v) \le (k+1)x$ 的 totient $v \le x$ 建立渐近公式，证明相关系数非负，在存在 totient $d$ 满足 $kd < \ell(d)$ 时系数严格为正，并明确证出 $k=1, 2$ 两种情形的系数为正。
3. **精确零系数伴随情形（`ComparatorChallenges/TotientCompanionZero.lean`）**：当不存在 totient $d$ 满足 $kd < \ell(d)$ 时，对应的伴随计数及其系数恒为零。
4. **Comparator 形式化架构与范围**：
   - 主挑战模块：`ComparatorChallenges.TotientAsymptotic`（解答模块 `OAI.NumberTheory.TotientAsymptotic.UnconditionalMain`，4 条定理），另附 `ComparatorChallenges/TotientCompanionZero.lean`；
   - 源码规模：`OAI/NumberTheory/TotientAsymptotic/` 共 810 个 `.lean` 文件；
   - 允许公理：`["propext", "Quot.sound", "Classical.choice"]`，`enable_nanoda: false`，且 Family 024 **未列入** `lean/formalization.yaml`（全仓 `review.status` 为 `unchecked`）。

## 4. 关键方法机制与本仓工具库衔接

- **与本仓欧拉函数工具的定位差异**：本仓 [`TotientReciprocalSumKit.lean`](../../../lean/GoldbachCircleToolkit/TotientReciprocalSumKit.lean)、[`TotientReciprocalTailKit.lean`](../../../lean/GoldbachCircleToolkit/TotientReciprocalTailKit.lean) 与 [`ExplicitChebyshevMertensKit.lean`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 服务于圆法奇异级数、模 $q$ 倒数和尾项与显式有限区间不等式；而 Family 024 关注的是欧拉函数像集计数 $V(x)$ 的渐近行为与最小原像分布（可与同系列无 Lean 形式化的 Family 011 欧拉函数纤维大小问题对照关注）。
- **不可替代关系**：本条目既无显式有效误差常数（`constants_effective: false`），亦不直接给出奇异级数或素数对下界；仅作前沿乘法数论背景与 Lean 4 形式化参照，绝不替代本仓已编译的显式有限和模块。

## 5. 已知勘误、边界局限与排雷警示

- **未经同行评审与独立复验**：2026-09-25 AI 预印本，未编入 `lean/formalization.yaml`（全仓 `review.status: unchecked`），`TotientAsymptotic.json` 设置 `enable_nanoda: false`，且本地核对未涵盖 `TotientCompanionZero.json` 的独立配置文件。
- **渐近主项依赖有限数据极限**：主项的相依因子由有限算术逼近的均匀极限刻画，元数据未声明任何显式误差项收敛速度，不适用于需显式常数界定的工程证明。
- **版本与合规边界**：上游锁定 Lean `v4.34.1`（与本仓 `v4.36.0` 不同），且遵守 `CONTRIBUTING.md` §7 严禁镜像任何第三方 `.lean` 文件。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/024.md` 形式化边界与 Comparator JSON 配置（未在本地编译外部 Lean 源码）。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据边界核查
- **核对清单与实证**：
  - 核对 `preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/README.md`、`CONTENTS.md`（Family 024）与 `lean/docs/024.md`，确认 PDF 文件名、日期（2026-09-25）、$V(cx)/V(x) \to c$ 与 $k=1,2$ 及精确零系数伴随陈述；
  - 核对 `ComparatorChallenges/TotientAsymptotic.json`，确认 `solution_module` 为 `OAI.NumberTheory.TotientAsymptotic.UnconditionalMain`，含 4 条主定理名称（`totient_asymptotic_formula`、`weighted_totient_asymptotic`、`weighted_totient_one_two`、`coefficient_nonnegative`），标准三公理，`enable_nanoda: false`，且未列入 `lean/formalization.yaml`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 仅核对 `lean/docs/024.md` 与摘要，未逐行审阅两份 Comparator `.lean` 文件中的相依主项定义；
  - `log_and_boundary_terms`: `CAVEAT` — 免做人工纸笔重证与收敛率核验；
  - `sign_and_parity`: `N/A` — 欧拉函数像集计数问题，非筛法奇偶性估计；
  - `effectiveness_clarity`: `CAVEAT` — 主项由有限算术逼近极限给出但余项收敛非显式，且未核对 PDF 细节；
  - `circularity_hidden_assumptions`: `CAVEAT` — 配置限定标准三公理，但未本地编译或核查 `TotientCompanionZero` 配置及内部定义；
  - `scaling_edge_cases`: `CAVEAT` — 文档说明了 $k=1,2$ 与无解零系数边界，但未独立验证；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，未入 `formalization.yaml` 且 `review.status: unchecked`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean `v4.34.1` 源码、`enable_nanoda: false`，且按约定跳过 Python 验算脚本。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id openai-2026-totient-count-asymptotic
```
- 预印本 PDF（锁定提交 `0a7d702ba75d`）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/An-asymptotic-formula-for-the-number-of-totients-September-25-2026.pdf`
- 形式化范围文档：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/024.md`
- Comparator 挑战与配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/TotientAsymptotic.lean` · `TotientCompanionZero.lean` · `TotientAsymptotic.json`
- 版权与合规说明：上游为 Apache-2.0 开源仓库，本仓仅保存索引与边界审计摘要，绝不镜像第三方 PDF 或 `.lean` 文件。
