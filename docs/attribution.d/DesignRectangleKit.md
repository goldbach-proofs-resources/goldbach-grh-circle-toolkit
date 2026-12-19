# DesignRectangleKit

- **Contributor and license.** `nickname-debug-friend`, Apache-2.0 (see [LICENSE](../../LICENSE)).

**性质**：本 PR 为 **adapted**（改编，非独立重写）。6 条声明及其证明脚本改编自上游 Apache-2.0 Lean 仓库的 `Conjectures/LogRank/` 目录；只改命名空间与定理名，证明逻辑逐步照搬。按 Apache-2.0 发布（见 [LICENSE](../../LICENSE)）。
**校验状态**：锁定 Mathlib（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）、Lean `4.36.0` 下编译 `exit 0`；官方 `verify.py` 纯内核公理足迹为 `[propext, Classical.choice, Quot.sound]`（无 `sorryAx`/`ofReduceBool`）。

[模块](../../lean/GoldbachCircleToolkit/DesignRectangleKit.lean) · [示例](../../lean/Examples/DesignRectangleKitDemo.lean) · [目录条目](../catalog.d/DesignRectangleKit.json) · [许可证](../../LICENSE)

## 一、上游版权与许可声明（adapted 保留）

- 上游 `Conjectures/LogRank/` 各源文件以 `import Mathlib` 开头、无单文件版权头，其许可由上游仓库整体以 **Apache-2.0** 给出。
- 本 kit 保留该 Apache-2.0 许可与上游版权归属：改编部分的版权归上游作者，本仓库仅做命名空间/定理名迁移与模块化封装，未改变数学内容。
- 改编事实在模块头（`Adapted.` 段）与本文件同时声明；不使用“独立编写/无来源重写”的表述。

## 二、逐条来源与改编范围（仓库相对路径 `文件:行`）

| 本 kit 声明 | 上游来源 | 改编内容 |
| :--- | :--- | :--- |
| `design_second_moment` | `Conjectures/LogRank/DesignSecondMoment.lean:3-7` | 定理名 `DesignSecondMoment` → `design_second_moment`；`∀` 前束改为具名 binder（`hdeg`/`hpair`）；证明体逐步照搬 |
| `cover_area_le_sum` | `Conjectures/LogRank/CoverArea.lean:3-4` | 定理名 `CoverArea` → `cover_area_le_sum`；证明体逐步照搬 |
| `split_area_recurrence` | `Conjectures/LogRank/SplitAreaRecurrence.lean:3-4` | 定理名 `SplitAreaRecurrence` → `split_area_recurrence`；`let F` 与证明体照搬 |
| `split_area_mono_iff` | `Conjectures/LogRank/SplitAreaGain.lean:5-8` | 定理名 `SplitAreaGain` → `split_area_mono_iff`；`let F` 与证明体照搬 |
| `split_layer_family` | `Conjectures/LogRank/SplitLayerFamily.lean:12-17` | 定理名 `SplitLayerFamily` → `split_layer_family`；docstring 精简；证明体逐步照搬 |
| `interval_anchor_constant` | `Conjectures/LogRank/IntervalAnchor.lean:7-8` | 定理名 `IntervalAnchor` → `interval_anchor_constant`；上游 `let uniqueOn := …` 内联为结论中的 `∀ (w) (c), …`（其定义体原样展开）；`open scoped Fin.NatCast Fin.CommRing`、`let n := 3*k+1` 的 `NeZero n` 处理与证明体照搬 |

共同改动：命名空间统一为 `GoldbachCircleToolkit.DesignRectangle`（模块 `GoldbachCircleToolkit.DesignRectangleKit`）；补模块头/docstring 与 `adapted` 标注；6 个上游文件的 `import` 集合统一收敛为上游共同依赖的 `import Mathlib`（无新增依赖、无版本变化）。

## 三、内容（6 条公开声明，无 private helper）

1. `design_second_moment`：2-设计（每点 `d` 块、每对 `l` 块）上的二阶矩恒等式 `∑_{B∈Y} #(A∩B)² = d·#A + l·#A·(#A−1)`。
2. `cover_area_le_sum`：`k` 个矩形 `I h ×ˢ J h` 覆盖整张网格 `Fin m × Fin n` ⇒ `m·n ≤ ∑ h, |I h|·|J h|`。
3. `split_area_recurrence`：分裂面积 `F t = C(t,r)·C(n−t,c)` 的相邻比递推 `(s+1−r)(n−s)·F(s+1) = (s+1)(n−s−c)·F s`。
4. `split_area_mono_iff`：同参数下 `F s ≤ F(s+1) ↔ (s+1)·c ≤ r·(n−s)`。
5. `split_layer_family`：块 `S` 的 `r` 子集层与补集的 `c` 子集层构成面积为 `C(#S,r)·C(n−#S,c)` 的单色矩形，且逐行与逐列不交。
6. `interval_anchor_constant`：在循环群 `Fin (3k+1)` 上，若某个 `k` 点窗口的全部旋转上权重和同为 `c`，则整层 `k` 元子集的权重和亦为 `c`。

中间步骤全部为证明内联的 `have`/`calc`，模块内 **0 条 private 定理**；模块公开声明恰为上述 6 条（`verify.py` 审计口径：6 public + 21 auxiliary）。

## 四、去重说明（与已合并 kit 的差异）

- `IntersectionFibreKit` 计数“固定 `A` 在全层 `s.powersetCard k` 中恰交 `t` 点”的纤维；本 kit 的 `design_second_moment` 是**设计族上的聚合二阶矩**，`split_layer_family` 是**两个互补层构成矩形**，对象与结论均不同。
- `FiniteCoveringPigeonholeKit`/`SumBiUnionBoundKit` 给抽象加权并界与逃逸鸽巢；本 kit 的 `cover_area_le_sum` 结论是**乘积网格的面积下界**（`card_biUnion_le` + `card_product` 的特化），并非加权容量。
- `BipartiteFourCycleKit` 用二阶矩给 4-环计数上界；本 kit 的 `design_second_moment` 是无图精确恒等式，`interval_anchor_constant` 是循环群上的确定性唯一性。
- 6 条声明在上游模块均已成证，本次为**同陈述迁移**（换命名空间），非新增数学结果。

## 五、生成与复核声明

```
性质: adapted（改编上游 Apache-2.0 源，非独立重写）
Contributor: nickname-debug-friend
Model: deepseek-v4.1-flash
Harness: DeepSeek Harness
```

- **人工复核范围**（提交方执行）：逐条比对 6 条声明的陈述与上游 `Conjectures/LogRank/*.lean`（仅命名空间/定理名与 `let` 展开形式不同）；核对模块与示例的编译退出码、严格 LF/无 BOM/末尾单换行、公理足迹与示例数值实例。**证明正文的逐行数学复核留给代码评审。**
- 示例文件 `lean/Examples/DesignRectangleKitDemo.lean` 为每条公开声明给一个具体有限配置：`Fin 3` 上的三角设计、`Fin 2 × Fin 2` 的双矩形覆盖、`n=5` 的 `r=c=1` 分裂面积、`Fin 4` 上 `S={0,1}` 的分裂层族、`Fin 7` 上 `k=2` 的周期窗口。

## 六、验证记录

- 官方 `verify.py`（kit 剪枝树，锁定工具链）：`ALL CHECKS PASSED (13 public declarations + 21 auxiliary declarations verified; standard axioms only; toolchain=leanprover/lean4:v4.36.0)`；其中 `GoldbachCircleToolkit.DesignRectangleKit` = 6 public + 21 auxiliary，`Examples.DesignRectangleKitDemo` = 6 public。
- 公理足迹：全部声明均为 `[propext, Classical.choice, Quot.sound]`，无 `sorry`/`admit`/`axiom`/`unsafe`。
- 仓库离线门禁：`python .github/scripts/main_guard.py`、`python scripts/check_tool_catalog.py`、`python scripts/check_links.py`、`python -m unittest discover -s tests` 均 `exit 0`。

## 七、边界声明

- 本模块只包含初等有限组合恒等式与不等式，不声称解决任何开放问题，不含任何题目题面、任务号、评分或未验收内容。
- `split_area_recurrence` 的 `r ≤ s` 与 `c ≤ n−(s+1)` 取自上游陈述；`interval_anchor_constant` 的 `2 ≤ k` 取自上游陈述。这些前提按上游原样保留，未增未减。
- 本模块不引用任何文献结论，不使用任何外部公理；常量只来自 Mathlib。
