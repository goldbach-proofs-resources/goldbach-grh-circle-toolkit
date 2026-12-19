# RosserPackingKit

`@Asaiuta`，Apache-2.0。由本人的有限装箱论证推广而来，仅依赖 Mathlib，不引入外部公理。生成工具：OpenAI ChatGPT（环境未提供具体模型版本），DeepSeek Harness / DSH NEXT 2.0.25.0。未声称人工复核。

[模块](../../lean/GoldbachCircleToolkit/RosserPackingKit.lean)采用实数权重，保留三个列表与原列表之间的排列关系。`partition_three` 要求逐项的三倍权重不超过剩余总容量；`partition_rosser_tail` 允许交替检查和一段单独预留的尾部。每个箱子都满足给定上界。[示例](../../lean/Examples/RosserPackingKitDemo.lean)包含等权项和不固定的容量。

数学背景：J. D. Lichtman, [A modification of the linear sieve, and the count of twin primes](https://doi.org/10.2140/ant.2025.19.1)，式 (3-1) 的交替支撑条件。与 [DWellFactorizationKit](../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 的素数乘积二次前缀条件和中箱溢出分支不同，这里在较强的加法条件下给出无溢出的分组。本模块没有移植该文件的代码，也不涉及解析分布定理。
