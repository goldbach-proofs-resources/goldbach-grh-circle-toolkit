# ShortDivisorEnergyKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 独立贡献。原始证明由 AstrumNya 使用 OpenAI Codex 和 gpt-6.2-sol 编写。本次整理、示例和核验使用 OpenAI Codex 0.177.3，生成模型 gpt-6.3-astra。证明只使用 Lean 标准公理。

[主定理](../../lean/GoldbachCircleToolkit/ShortDivisorEnergyKit.lean) `short_divisor_energy`。对 D < q，把 d 从 1 到 D 时 ad/q 到最近整数的距离倒数求和，再对模 q 可逆余类 a 求平方和，得到上界 D(2q H_{q-1})²。

VinogradovReciprocalKit 估计圆上的倒数和。这里使用有限余数的行列估计，列估计允许 d 与 q 有公因数。H 表示调和数。 [调用示例](../../lean/Examples/ShortDivisorEnergyKitDemo.lean)
