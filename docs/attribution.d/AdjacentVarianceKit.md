# AdjacentVarianceKit

**性质**：本 PR 独立编写的纯 Mathlib Lean 4.36.0 模块（不复制任何第三方源码、不改编上游代码），按 Apache-2.0 发布（见 [LICENSE](../../LICENSE)）。
**校验状态**：锁定 Mathlib（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）下编译通过，`exit 0`；本模块与示例共 7 条声明（含辅助声明）的纯内核公理足迹均为 `[propext, Classical.choice, Quot.sound]`。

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
   右端第二项非负；等号当且仅当 `c` 就是均值。
3. `finVariance_le_quarter_of_adjacent`：**两点方差界**。取 `c = a + 1/2`，
   每个平方偏差恰为 `1/4`，除以 `s.card` 得 `≤ 1/4`；非空时界可取到。
4. `finVariance_intCast_le_quarter_of_adjacent`：整数取值推论。若 `g : α → ℤ`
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

**Mathlib 中没有的（本 Kit 的增量）**：
`Finset` 级、无测度论的「方差 ≤ 对任意常数的均方偏差」不等式，以及显式两点假设
（`f x = a ∨ f x = a + 1`）下的 `≤ 1/4` 推论。测度版 Popoviciu 不能直接给出
Finset 求和形式；本模块的证明只用有限和代数。

## 三、复用与去重

在干净 `main`（`6648f26b77440b288c39fcfc1733196f695a556d`）上：

- `python scripts/lemma_index.py related main-index.json.gz --file lean/GoldbachCircleToolkit/AdjacentVarianceKit.lean`
  → 3 条定理中 1 条有 ≥ 0.45 的相关结果：最高分 **0.51**，命中
  `GoldbachCircleToolkit.SignedFoldedLagsKit.FrequencyBlocks.sq_weighted_sum_le_weighted_sum_sq`
  （加权 Jensen：`(∑ w i * u i)^2 ≤ ∑ w i * (u i)^2`，`∑ w = 1`）；
  次高分 0.48 为 `DigitGateMomentsKit.FiberPairs.sq_masked_mass_le_selected_pairs`。
  两者都是平方和型 Jensen 不等式，不含方差、均值或两点假设，**陈述不同**。
- 其余命中（`--min-score 0`）在 0.44 以下，为不同的覆盖/计数引理或同族 Jensen 不等式。
- `python scripts/lemma_index.py dupcheck` 对 3 条新定理无 Lean 反证，未发现同陈述重复。

## 四、生成与复核声明

```
生成模型: DeepSeek V4.1 Flash Free
Harness: OhMyOpenCode
```

- **人工复核范围**（提交方执行）：逐条核对 3 条定理的陈述与证明脚本；核对 `main` 上的去重检索；核对模块与示例的编译退出码、严格 LF、公理审计输出。**证明正文的逐行数学复核留给代码评审。**
- 示例文件 `lean/Examples/AdjacentVarianceKitDemo.lean` 端到端验证两件事：
  `{0, 1}` 上取值 `3, 4` 的方差恰为 `1/4`（界可取到）；
  `{0,1,2,3}` 上取值 `3, 4` 的方差由主定理给出 `≤ 1/4`。

## 五、边界声明

- 本模块只给出**有限总体方差的两个初等界**，不声称解决任何开放问题，也不涉及任何公开任务题面、评分或未验收内容。
- **`s.Nonempty` 为什么必要**：空集时 `s.card = 0`，Lean 的 `0 / 0 = 0` 会让 `finVariance ∅ f` 取值为 `0`；命题虽真，却只是除法零约定的产物。数学上方差对空总体无定义，故显式要求非空。
- **两点假设不可去掉**：若 `f` 取值 `{0, 3}`（`a = 0`），均值为 `3/2`、方差为 `9/4 > 1/4`。两点假设保证每个值与中点 `a + 1/2` 的距离恰为 `1/2`，从而每个平方偏差恰为 `1/4`。
- `finVariance_le_sum_sq_sub_const` **不需要**两点假设，对任意 `f` 与任意常数 `c` 成立；两点界只是取 `c = a + 1/2` 的推论。区间假设 `a ≤ f x ≤ a + 1` 也可推出同一 `≤ 1/4` 结论（把等号换成 `≤`），本模块只固定任务所需的逐点析取形式。
- 本模块不引用任何文献结论，不使用任何外部公理；常量只来自 Mathlib。
