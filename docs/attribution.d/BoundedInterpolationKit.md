# BoundedInterpolationKit

[模块](../../lean/GoldbachCircleToolkit/BoundedInterpolationKit.lean) · [示例](../../lean/Examples/BoundedInterpolationKitDemo.lean) · [文献核查](../literature/digests/gautschi-1962-vandermonde-inverses.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。Lean 文件为独立实现，按 Apache-2.0 发布。原创文献条目按文献库 MIT 许可发布。第三方版权归原权利人。

- Walter Gautschi，[On inverses of Vandermonde and confluent Vandermonde matrices](https://doi.org/10.1007/BF01386302)，Numerische Mathematik 4（1962），117–123。[第 118–119 页式 (2.1) 和定理 1 式 (3.1)](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=2)。`sum_norm_coeff_basis_le` 通过依次乘入线性因子独立证明加权的行和估计。
- OpenAI，[*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6173-L6196)，2026 年 12 月，引理 16.6，第 82 页。`exists_separated_of_measure` 与 `exists_bounded_coeff_recovery` 独立转述一元选点和插值步骤。`diskRecoveryDemo` 取显式圆盘分离度，`sampleErrorDemo` 估计观测误差。

未搬运文献原文、扫描图像或第三方代码。已由模型核查作者版图像、独立高斯整数抽验、Lean 4.36.0 编译与公理输出，尚无人工复核。依赖限于 `propext`、`Classical.choice`、`Quot.sound`。
