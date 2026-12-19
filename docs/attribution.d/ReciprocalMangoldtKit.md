# ReciprocalMangoldtKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立编写。生成模型为 gpt-6.3-astra，使用 OpenAI Codex 0.177.3 生成、整理和核验。证明只用标准公理。

[主定理](../../lean/GoldbachCircleToolkit/ReciprocalMangoldtKit.lean) `log_den_lcm_mul_reciprocals`。M ≥ 1，S 为 (M, 2M+1] 内任意整数子集。将 lcm(1,…,M) 乘以 S 的倒数和，所得有理数的最简正分母的自然对数恰为 ∑ₙ∈S Λ(n)。

问题受到 OpenAI 预印本中 [Vandermonde 例子](https://github.com/openai/math/blob/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L546-L585) 和 [逐处插值](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L409-L490) 的启发。这里的初等证明仅使用 Mathlib 中整除、最小公倍数、有理数及对数的性质。

PadicValSumMinKit 处理固定素数处只有一项达到最小赋值的情形。这里从区间条件推出各项分母两两互素，直接计算总和的最简分母，同时计入所有素数幂。 [调用示例](../../lean/Examples/ReciprocalMangoldtKitDemo.lean)
