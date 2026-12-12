# SignedCollisionKit

作者：`@Asaiuta`。本[模块](../../lean/GoldbachCircleToolkit/SignedCollisionKit.lean)及[示例](../../lean/Examples/SignedCollisionKitDemo.lean)由作者此前自写的有限和论证提炼、重构并扩展，按 Apache-2.0 许可发布。仅使用 Mathlib，不含第三方源码移植，不引入外部公理。公理审计白名单为 `propext`、`Classical.choice`、`Quot.sound`。

`collision_energy` 将同色有序对的权积和写成各颜色总权的平方和。`collision_variance` 给出对应的柯西不等式差额，允许负权和空颜色类。`spacing_variance` 对任意正模数将非对角项按方向配对，每一对只保留递增方向，并计入两次权积。

`collision_delete` 和 `spacing_delete` 先累加实际删去的边的有符号权积，再取总和的正部。因此正负项可以抵消。`deleteNonpositiveSpacingsDemo` 演示如何只对满足间距条件的删边检查符号，从而消去误差项。

生成工具：OpenAI ChatGPT（具体模型版本未公开）。Harness：DeepSeek Harness / DSH NEXT 2.0.25.0。未声称人工复核。
