# OneSidedAbelKit

`@Asaiuta`，Apache-2.0。由本人先前的有限调和和估计推广，数学背景是经典 Abel 分部求和。仅依赖 Mathlib，不引入外部公理。生成工具：OpenAI ChatGPT（环境未提供具体模型版本），DeepSeek Harness / DSH NEXT 2.0.25.0。未声称人工复核。

[模块](../../lean/GoldbachCircleToolkit/OneSidedAbelKit.lean)在非空自然数区间上允许带符号的序列和负的前缀上界。`weighted_le_with_remainder` 保留右端修正项；`prefix_iff_weighted` 用阶跃权给出逆向推论。[示例](../../lean/Examples/OneSidedAbelKitDemo.lean)比较两个序列的调和权尾和，不要求逐项大小关系。
