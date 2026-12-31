# RomanoffMassKit

[模块](../../lean/GoldbachCircleToolkit/RomanoffMassKit.lean) · [示例](../../lean/Examples/RomanoffMassKitDemo.lean) · [文献核查](../literature/digests/ford-2023-sieve-methods.md)

由 `@fenglihpj` 贡献，使用 OpenAI GPT-6 和 Codex。Lean 代码独立实现，按 Apache-2.0 发布。文献索引和笔记的原创部分按 MIT 发布。讲义版权归原权利人。

Kevin Ford，[Sieve Methods Lecture Notes, Spring 2023](https://ford126.web.illinois.edu/sieve2023.pdf#page=23)，§2.2.4，定理 2.8 的证明，第 23–25 页，式 (2.13)–(2.14)，2026-12-29 核对。

- `sum_divisors_reciprocal_le` 用对数矩给出第 25 页所需的显式因子倒数和界，复用库内 [MertensElementaryKit](../../lean/GoldbachCircleToolkit/MertensElementaryKit.lean) 的 `sum_mangoldt_div_le`。
- `sum_reciprocal_of_order_le` 采用讲义中幂差乘积覆盖小阶模数的思想，适用于任意大于一的整数底数。
- `summable_reciprocal_order_rpow` 按阶的二进区间求和，把原文的可和性步骤扩展到阶的任意正实数次幂。

仅引用数学思想，没有搬运第三方代码或讲义原文。正式结论不包含定理 2.8 的正下密度断言。模型已核对来源、有限样本、编译结果和公理依赖，尚无人工复核。
