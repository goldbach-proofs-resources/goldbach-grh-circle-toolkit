# PairedMangoldtKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立编写。生成模型为 gpt-6.3-astra，使用 OpenAI Codex 0.177.3 生成、整理和核验。证明只用标准公理。

[主定理](../../lean/GoldbachCircleToolkit/PairedMangoldtKit.lean) `half_mangoldt`。对所有自然数 n，按 dk = n 且 d < k 求和，∑ (μ(d) − μ(k))(log k − log d) = 2Λ(n)。

由 Mathlib 的 `moebius_mul_log_eq_vonMangoldt` 和 `sum_moebius_mul_log_eq` 经交换因子直接推出。

MoebiusLogDivisorsKit 给出全除数和以及按阈值截断的长尾。ComplementaryDivisorSumKit 对区间中的多组因子换序。这里固定一个 n，把两个次序合为一项，平方数的对角项自动消失。 [调用示例](../../lean/Examples/PairedMangoldtKitDemo.lean)
