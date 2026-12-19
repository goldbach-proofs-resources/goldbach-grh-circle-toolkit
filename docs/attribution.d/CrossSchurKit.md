# CrossSchurKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立编写。生成模型为 gpt-6.3-astra，使用 OpenAI Codex 0.177.3 生成、整理和核验。证明只用标准公理。

[主定理](../../lean/GoldbachCircleToolkit/CrossSchurKit.lean) `cross_pairing`。有限复矩阵的 Gram 核有对称逐项上界 C 时，以 ∑ᵢ ‖fᵢ‖² ∑ⱼ Cᵢⱼ ‖gⱼ‖² 控制点乘权 f g 的平方和，并给出与第三组系数配对的估计。

思路受 [Andrew D. Droll 第 4 节](https://hexagonmath.org/pdf/2611.01394v1) 和 [Yafu Wang 的 Fejér–Schur 估计](https://hexagonmath.org/pdf/2612.00686v1) 启发。这里只使用有限求和、平方非负和 Cauchy–Schwarz 不等式。

LargeValuesRankinSieveKit 中的 `boas_bellman_bessel_sq` 使用 Gram 矩阵行和的统一上界。这里把行权和列权保留到求和结束，允许两组权集中在不同的指标上。 [调用示例](../../lean/Examples/CrossSchurKitDemo.lean)
