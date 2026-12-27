# HadamardDeterminantKit

[模块](../../lean/GoldbachCircleToolkit/HadamardDeterminantKit.lean) · [示例](../../lean/Examples/HadamardDeterminantKitDemo.lean) · [文献核查](../literature/digests/browne-egan-hegarty-ocathain-2021-hadamard.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。Lean 文件独立实现，按 Apache-2.0 发布。原创文献条目按文献库 MIT 许可发布。第三方作品版权归原权利人。

- Patrick Browne、Ronan Egan、Fintan Hegarty、Padraig Ó Catháin，[A Survey of the Hadamard Maximal Determinant Problem](https://doi.org/10.37236/10367)，2021。[arXiv:2104.06756v4](https://arxiv.org/pdf/2104.06756v4#page=2) 第 2–3 页定理 1，特别是第 3 页由式 (2) 得出的 Gram 行列式界。`norm_det_le_prod_row_norm` 证明行范数乘积界，`unitDiskDemo` 推出定理 1。
- OpenAI，[*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L504-L511)，2026 年 12 月，第 6 页定理 2.1 的子式上界。`norm_det_le_pow_of_frobenius_le` 和 `norm_det_submatrix_sub_le` 独立推导均方根界与扰动子式估计，`identityMinorDemo` 处理单位矩阵。

用半正定 Gram 矩阵和算术—几何平均不等式独立证明，未移植原文或第三方源码。已由模型核查文献、Lean 4.36.0 编译与公理输出及小规模整数枚举，尚无人工复核。新声明的公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。
