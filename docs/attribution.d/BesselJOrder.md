# BesselJOrder

[Lean 模块](../../lean/GoldbachCircleToolkit/BesselJOrder.lean) · [示例](../../lean/Examples/BesselJOrderDemo.lean) · [许可证](../../LICENSE)

本模块证明两件事。其一，在任意非零自变量处，Bessel 函数 `J_ν(z)` 作为**阶数** `ν` 的复函数在 `ν = 0` 处可微；证明走正则化超几何级数在阶数上的局部一致收敛，由 `Gamma` 倒数的可微性与 `differentiableOn_tsum_of_summable_norm` 给出。其二，`KuznetsovBesselTransformsKit` 中 Maass `J` 核的归一化因子
`π/sinh(πr) · (J_{2ir}(x) − J_{−2ir}(x))/(2i)`
在谱参数 `r = 0` 处有可去奇点，其去心极限等于 `2 · ∂_ν J_ν(x)|_{ν=0}`。

归一化约定与上游 `KuznetsovBesselTransforms.maassJKernel` 一致，即 [Deshouillers–Iwaniec (1.22)](https://eudml.org/doc/142975)（印刷页 228）。

**范围说明。** 本模块只给出**逐点**核极限，不声称窗口变换或正轴变换在 `r = 0` 处可延拓；要得到积分与极限交换，仍需另行证明一致控制或支配收敛。本模块也不把该极限等同于 `Y₀`，亦未涉及例外谱（`λ_j < 1/4` 时 `κ_j` 为纯虚数）。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
