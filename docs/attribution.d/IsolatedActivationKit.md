# IsolatedActivationKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立编写。生成模型为 gpt-6.3-astra，使用 OpenAI Codex 0.177.3 生成、整理和核验。证明只用标准公理。

[主定理](../../lean/GoldbachCircleToolkit/IsolatedActivationKit.lean) `calibrate`。任意指标集上给定有限邻域 N(i) 及 0 ≤ xᵢ ≤ 1/2。若每个邻域内的 x 之和至多为 1/4，则存在 xᵢ ≤ tᵢ ≤ 2xᵢ，使 tᵢ ∏ⱼ∈N(i) (1 − tⱼ) = xᵢ。

把未知量写成 tᵢ = (1 + uᵢ)xᵢ，在 [0,1] 的乘积上构造单调映射，用 Mathlib 的 `OrderHom.lfp` 及其不动点等式。若 i 不属于 N(i)，在相互独立的伯努利抽样中，乘积等式给出的正是 i 被激活且邻域全未激活的概率。Lean 陈述直接证明实数方程存在解。

HallDeficiencyKit 研究有限邻域中的相异代表。这里求解每个指标上的非线性乘积方程，只要求单个邻域有限，允许方向不对称。 [调用示例](../../lean/Examples/IsolatedActivationKitDemo.lean)
