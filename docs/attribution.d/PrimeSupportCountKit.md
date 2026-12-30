# PrimeSupportCountKit

[模块](../../lean/GoldbachCircleToolkit/PrimeSupportCountKit.lean) · [示例](../../lean/Examples/PrimeSupportCountKitDemo.lean) · [文献核查](../literature/digests/erdos-1950-integers-power-prime.md)

由 `@fenglihpj` 贡献，使用 OpenAI GPT-6 和 Codex。Lean 代码为独立实现，按 Apache-2.0 发布。文献索引和笔记的原创部分按 MIT 发布。原刊版权归原权利人。

Paul Erdős，[On integers of the form $2^k+p$ and some related problems](https://old.renyi.hu/~p_erdos/1950-07.pdf#page=6)，Summa Brasiliensis Mathematicae 2（1950），第 8 分册，第 113–123 页。使用定理 2 证明中第 117–118 页的式 (15)–(17)，2026-12-29 核对原刊扫描页。

- `card_fixed_support_le_choose` 用正指数的累加值细化式 (16) 中对指定素因子集合的计数。
- `card_many_prime_divisors_le` 从式 (17) 抽取阶乘分母的估计，只计互异素因子，复用 [BrunPureSieveKit](../../lean/GoldbachCircleToolkit/BrunPureSieveKit.lean) 的 `esymm_le_pow_div_factorial`。
- `card_supported_le` 合并两类上界，允许任意整数分组阈值。示例从式 (15) 的幂差集合得到小乘法阶奇模数的显式计数上界。

仅引用数学思想，未搬运论文原文或移植第三方代码。没有把原文的高阶矩结论作为假设。模型已核对公式、有限样本、编译和公理依赖，尚无人工复核。
