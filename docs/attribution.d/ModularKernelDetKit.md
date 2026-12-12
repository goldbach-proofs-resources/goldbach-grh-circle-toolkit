# ModularKernelDetKit

Copyright (c) 2026 AstrumNya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

AstrumNya 从本人已公开的[原证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/670648e1f008c6d55c99a13b737edf891ec33e65/lean/Conjectures/Goldbach/KcTargetThm12Existence/Determinant.lean#L10-L77)改编（adapted），原提交为 `670648e1f008c6d55c99a13b737edf891ec33e65`，由 [PR #9179](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9179) 合并。本模块只保留模核论证并更换命名空间。原文件无单独的版权或许可声明，遵循[上游 Apache-2.0 许可](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/670648e1f008c6d55c99a13b737edf891ec33e65/LICENSE)。原始证明由 AstrumNya 使用 OpenAI Codex 和 gpt-6.2-sol 编写。本次整理、示例和核验使用 OpenAI Codex 0.177.3，生成模型 gpt-6.3-astra。证明只使用 Lean 标准公理。

[主定理](../../lean/GoldbachCircleToolkit/ModularKernelDetKit.lean) `prime_pow_dvd_det_of_modular_kernel`。整数方阵模素数 p 后若有 k 个线性无关的右核向量，则其行列式被 p 的 k 次幂整除。

SparseFourierSpacingKit 处理两个同余式给出的二阶行列式。本模块适用于任意有限阶方阵，整除幂次由核向量族的大小给出。 [调用示例](../../lean/Examples/ModularKernelDetKitDemo.lean)
