# AdjacentVarianceKit

**性质**：本 PR 独立编写的纯 Mathlib Lean 4.36.0 模块（不复制任何第三方源码、不改编上游代码），按 Apache-2.0 发布（见 [LICENSE](../../LICENSE)）。
**校验状态**：锁定 Mathlib（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）下编译通过，`exit 0`；本模块与示例共 8 条公开声明（另有私有辅助声明与示例辅助声明）的纯内核公理足迹均为 `[propext, Classical.choice, Quot.sound]`。

[模块](../../lean/GoldbachCircleToolkit/AdjacentVarianceKit.lean) · [示例](../../lean/Examples/AdjacentVarianceKitDemo.lean) · [目录条目](../catalog.d/AdjacentVarianceKit.json) · [许可证](../../LICENSE)

## 一、内容

对有限集 `s`、函数 `f : α → ℝ` 与实数 `a`：若每个 `x ∈ s` 满足 `f x = a` 或 `f x = a + 1`，则 `s` 上的总体方差不超过 `1 / 4`。

按源码声明顺序：

1. `finVariance`：总体方差定义
   `(∑ x ∈ s, (f x - mean) ^ 2) / s.card`，其中 `mean = (∑ x ∈ s, f x) / s.card`。
2. `finVariance_le_sum_sq_sub_const`：**核心不等式**。对任意常数 `c`，
   `finVariance s f ≤ (∑ x ∈ s, (f x - c) ^ 2) / s.card`。
   证明用恒等式
   `∑ (f x - mean)^2 = ∑ (f x - c)^2 - s.card * (mean - c)^2`，
   右端第二项非负。
3. `finVariance_eq_sum_sq_sub_const_iff`：**等号刻画**。对非空 `s`，
   `finVariance s f = (∑ x ∈ s, (f x - c) ^ 2) / s.card ↔ c = 均值`；
   由上面的恒等式除以 `s.card > 0` 得到。
4. `finVariance_le_quarter_of_adjacent`：**两点方差界**。取 `c = a + 1/2`，
   每个平方偏差恰为 `1/4`，除以 `s.card` 得 `≤ 1/4`。
   界取到**当且仅当两类取值各占一半**（此时 `s.card` 为偶数）：
   若比例为 `p` 的点取 `a + 1`，方差为 `p(1 − p)`，仅 `p = 1/2` 时等于 `1/4`；
   非等分时不取到（如 `3, 3, 4` 的方差为 `2/9`）。
5. `finVariance_intCast_le_quarter_of_adjacent`：整数取值推论。若 `g : α → ℤ`
   在 `s` 上只取 `a` 与 `a + 1`，则实值函数 `x ↦ (g x : ℝ)` 的方差 `≤ 1/4`。

**用途**：层内统计量（如交集大小 `#(A ∩ B)`）只取两个相邻整数时，方差上界
立即可用；不需要构造概率测度，也不依赖测度论 API。

## 二、Mathlib 已有引理清单（先利用，不重复发明）

| 引理 | 用途 |
| :--- | :--- |
| `ProbabilityTheory.variance_le_sq_of_bounded` | **测度版 Popoviciu 不等式**：`a ≤ X ≤ b` 时 `variance X μ ≤ ((b - a) / 2) ^ 2`；需要概率测度、`AEMeasurable` 与 `∀ᵐ` 假设 |
| `sum_div_card_sq_le_sum_sq_div_card`（`Algebra/Order/Chebyshev.lean`） | Jensen 型平方和不等式 `((∑ f) / #s) ^ 2 ≤ (∑ f ^ 2) / #s`；与本模块的方差—常数偏差界不同 |
| `Finset.sum_add_distrib`、`Finset.sum_sub_distrib` | 和的分拆 |
| `Finset.sum_const`、`nsmul_eq_mul` | 常数和 `∑ c = #s * c` |
| `Finset.mul_sum` | 提取公因子 |
| `div_le_div_of_nonneg_right` | 同分母除法单调 |
| `Finset.card_pos` | 非空集基数正 |

**同仓已有（toolkit 内部重叠，评审指出）**：

| 引理 | 关系 |
| :--- | :--- |
| `GoldbachCircleToolkit.WeightedCovariance.weighted_centering_identity`（`WeightedCovarianceKit`） | 加权内积空间版的配方恒等式 `∑ w i ‖p + c i‖² = W‖p + c̄‖² + ∑ w i ‖c i − c̄‖²`。取权重 `w ≡ 1`、`E = ℝ`、`p = −c` 即得本模块的恒等式 `∑ (f − mean)² = ∑ (f − c)² − s.card · (mean − c)²` |
| `GoldbachCircleToolkit.WeightedCovariance.weighted_unknown_shift_lower`（同上） | 由该恒等式得到的偏移下界；取 `w ≡ 1`、`E = ℝ` 即得本模块的核心不等式（方差写成成对差形式） |

本模块是上述定理的**无权重、实值、`Finset` 特例**；保留自包含初等证明而不 import
`WeightedCovarianceKit`，是因为 goldbach 主仓禁止 `import GoldbachCircleToolkit.*`，
本模块需要能作为单文件片段导出复用。**本 Kit 的增量**是：无权重 `Finset` 形式、
显式等号刻画 `finVariance_eq_sum_sq_sub_const_iff`，以及两点假设
（`f x = a ∨ f x = a + 1`）下的 `≤ 1/4` 推论与取到条件。测度版 Popoviciu 不能直接
给出 Finset 求和形式；本模块的证明只用有限和代数。

## 三、复用与去重

在干净 `main`（`e277d81`，索引 `6648f26`）上：

- `python scripts/lemma_index.py related ...` → 4 条定理中 2 条有 ≥ 0.4 的相关结果：
  最高分 **0.51**，命中
  `GoldbachCircleToolkit.SignedFoldedLagsKit.FrequencyBlocks.sq_weighted_sum_le_weighted_sum_sq`
  （加权 Jensen：`(∑ w i * u i)^2 ≤ ∑ w i * (u i)^2`，`∑ w = 1`）；
  次高 0.48 为 `DigitGateMomentsKit.FiberPairs.sq_masked_mass_le_selected_pairs`，
  0.44 为同族 `sq_masked_mass_le_total_pairs`。三者都是平方和型 Jensen/成对质量不等式，
  不含方差、均值或两点假设，**陈述不同**。
- 两点界另命中 0.41 `FiniteCoverage.support_bound_eq_iff_constant`（另一个平方和等号
  刻画，无方差/两点假设）；新增等号刻画最高 0.30
  `SpectralMultiplicity.real_pairwise_sq_diff`（成对差平方和恒等式，与方差相关但陈述不同）。
- `python scripts/lemma_index.py dupcheck <base> <head>`：4 条新定理中仅 1 条 ≥ 0.45，
  无 Lean 反证，未发现同陈述重复。
- **评审补充的同仓重叠**：文本索引未命中（< 0.3）——0.51/0.48 都是 Jensen 型不等式；
  维护者在 `main` 上用关键词 `variance` 检索发现
  `WeightedCovarianceKit.weighted_centering_identity` 已覆盖着色恒等式的加权内积空间
  版本。已按评审要求在模块头部与 §二 写明该关系及保留自包含证明的理由（片段导出约束），
  并把本 Kit 的增量限定为无权重 `Finset` 形式、等号刻画与两点推论。

## 四、生成与复核声明

```
生成模型: DeepSeek V4.1 Flash Free
Harness: OhMyOpenCode
```

- **人工复核范围**（提交方执行）：逐条核对 4 条定理的陈述与证明脚本；核对 `main` 上的去重检索；核对模块与示例的编译退出码、严格 LF、公理审计输出。**证明正文的逐行数学复核留给代码评审。**
- 示例文件 `lean/Examples/AdjacentVarianceKitDemo.lean` 端到端验证两件事：
  `{0, 1}` 上取值 `3, 4` 的方差恰为 `1/4`（界可取到）；
  `{0,1,2,3}` 上取值 `3, 4` 的方差由主定理给出 `≤ 1/4`。

## 五、边界声明

- 本模块只给出**有限总体方差的两个初等界**，不声称解决任何开放问题，也不涉及任何公开任务题面、评分或未验收内容。
- **`s.Nonempty` 为什么必要**：空集时 `s.card = 0`，Lean 的 `0 / 0 = 0` 会让 `finVariance ∅ f` 取值为 `0`；命题虽真，却只是除法零约定的产物。数学上方差对空总体无定义，故显式要求非空。
- **两点假设不可去掉**：若 `f` 取值 `{0, 3}`（`a = 0`），均值为 `3/2`、方差为 `9/4 > 1/4`。两点假设保证每个值与中点 `a + 1/2` 的距离恰为 `1/2`，从而每个平方偏差恰为 `1/4`。
- `finVariance_le_sum_sq_sub_const` **不需要**两点假设，对任意 `f` 与任意常数 `c` 成立；两点界只是取 `c = a + 1/2` 的推论。区间假设 `a ≤ f x ≤ a + 1` 也可推出同一 `≤ 1/4` 结论（把等号换成 `≤`），本模块只固定任务所需的逐点析取形式。
- 本模块不引用任何文献结论，不使用任何外部公理；常量只来自 Mathlib。
