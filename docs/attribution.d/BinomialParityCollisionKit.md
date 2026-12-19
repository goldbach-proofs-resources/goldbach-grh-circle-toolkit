# BinomialParityCollisionKit

作者为 GitHub 用户 `YZ-YZ-1995`。二项分布的生成函数、奇偶质量公式及碰撞界取自作者的研究快照，经作者授权按 [Apache-2.0](../../LICENSE) 发布。移植沿用原证明，补充了独立调用示例和目录条目。

`parity_masses` 由生成函数在 1 和 −1 的取值得到奇偶两类的质量。`collision_le` 用两类质量的平方和控制同一成功次数的概率。`product_collision_le` 将上界推广到试验次数和成功概率可各不相同的独立坐标。模块只依赖 Mathlib。

本次整理与新增示例由 Codex（GPT-6 模型）辅助，原快照未记录生成工具。

[模块](../../lean/GoldbachCircleToolkit/BinomialParityCollisionKit.lean) · [示例](../../lean/Examples/BinomialParityCollisionKitDemo.lean) · [目录条目](../catalog.d/BinomialParityCollisionKit.json)
