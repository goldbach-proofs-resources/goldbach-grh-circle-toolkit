# TripleCharacterMeanKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立贡献。原始证明由 AstrumNya 使用 OpenAI Codex 和 gpt-6.2-sol 编写。本次整理、示例和核验使用 OpenAI Codex 0.177.3，生成模型 gpt-6.3-astra。证明只使用 Lean 标准公理。

[主定理](../../lean/GoldbachCircleToolkit/TripleCharacterMeanKit.lean) `triple_mean_square`。在模 q 的单位群上，三组权的非主角色矩分别由 A、B、C 控制，测试函数模长至多 1，则三重卷积扣除主角色后的平方和至多为 φ(q)(ABC)²。

复用 FiberGaussCircleKit 的正交关系及正反两个方向的 Plancherel 恒等式。与 CharacterSynthesisEnergyKit 中单位模长的相位估计相比，这里允许测试函数取零，给出三重卷积投影和扣除主角色后的误差估计。 [调用示例](../../lean/Examples/TripleCharacterMeanKitDemo.lean)
