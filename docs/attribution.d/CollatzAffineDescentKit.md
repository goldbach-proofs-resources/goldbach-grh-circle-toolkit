# CollatzAffineDescentKit

[工具模块](../../lean/GoldbachCircleToolkit/CollatzAffineDescentKit.lean)和[调用示例](../../lean/Examples/CollatzAffineDescentKitDemo.lean)由 StudyingFather 提交，按 [Apache-2.0](../../LICENSE) 发布。

## 方法与来源

N. Polson 与 V. Sokolov 在 [CollatzProved.lean 的 affine 定理](https://github.com/VadimSokolov/collatz/blob/2874a312a871ce3eb2de4368d3f1d16dbae27b20/lean/CollatzProved.lean#L23)中给出了压缩 Collatz 迭代的仿射恒等式。本模块沿用这一数学思路，从偶数平移保持奇偶性出发，用 Mathlib 的函数迭代独立证明等差数列上的公式与判据。未复制第三方代码。

对任意自然数 `r, k`，`iterate_dyadic_of_le` 给出 `r + 2^k * q` 在各步关于 `q` 的斜率。`first_descent_iff` 将全体自然数 `q` 的首次下降条件化为有限个常数项与斜率的比较。示例用起点 1 说明严格下降与回到起点的区别。结论只涉及指定步数内的轨道行为。

## 核验与生成工具

仅依赖 `Mathlib.Logic.Function.Iterate`，无额外公理或猜想假设。生成模型为 OpenAI GPT-6，使用 Codex CLI 0.179.0。编译和公理检查由工具执行，尚未经人工逐条审阅。
