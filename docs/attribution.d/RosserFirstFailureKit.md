# RosserFirstFailureKit

**来源与许可。** @YueNing0327，Apache-2.0。由贡献者既有的有限筛研究代码 `RosserFirstFailure.lean` 整理，新增直接下界和调用示例。仅依赖 Mathlib，未移植第三方源码，未引入外部公理。不主张 Rosser 筛或首次失效分解的数学首创性。

**[模块](../../lean/GoldbachCircleToolkit/RosserFirstFailureKit.lean)的用途。** [RosserPackingKit](../../lean/GoldbachCircleToolkit/RosserPackingKit.lean) 用交替前缀条件分配权重；这里处理的是截断时丢掉的项。固定自然数 `n`，从左往右遍历列表，允许跳过当前项，只有整除 `n` 的项才能被选入前缀。筛法中通常按递减顺序列素数，下面的有限恒等式对任意自然数列表都成立。

- 已选奇数项、乘积为 `q` 时，选入下一项 `p` 必须满足 `q * p³ < D`，等号也停止。每次首次失效记录乘积 `q * p`、末项 `p` 和未处理的后缀。此时已选项数为偶数。
- `exact_remainder` 把完整的无命中指示分解成截断交错和与各停止分支的后缀无命中指示之和。`lower_le_clean` 给出直接下界；截断和本身可能为负。
- `signed_leaf_transfer` 允许对每个叶子的后缀指示给出下界 `U - V`，其中两项非负。若 `0 ≤ L` 且 `F ≤ L ≤ Q`，则以 `L` 计截断和、以 `F` 计正项、以 `Q` 扣负项，仍是完整指示乘 `L` 的下界。无需 `F` 非负。不补偿的叶子令 `U = V = 0`。

[调用示例](../../lean/Examples/RosserFirstFailureKitDemo.lean)验证 `n = 15`、列表 `[5, 3]` 在临界值 `D = 135` 时的截断和为 −1、余项为 1，并演示如何按后缀命中次数作一阶补偿。结论是逐点的有限界，不包含素数分布估计。

本次整理的生成模型：GPT-6。Harness：OpenAI Codex。旧稿生成环境的确切版本未核实；不声称已逐行人工复核。
