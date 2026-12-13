# DIProposition3TwoSidedKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3TwoSidedKit.lean) · [示例](../../lean/Examples/DIProposition3TwoSidedKitDemo.lean) · [许可证](../../LICENSE)

本模块把 `DIProposition3AssemblyKit` 的有限和不等式转成 DI (1.27) 行和中间量所需的形状。`sum_offDiag_eq_two_mul_lt` 把 `s` 上的非对角双重和拆成两个序向；`sum_lt_eq_sum_shift` 把 increasing 对按差 `y − x` 重排成移位和（在两元素之差至多 `D` 的假设下）；`two_sided_row_sum_le` 把两者合起来给出

`∑_{m₁ ∈ s} ∑_{m₂ ∈ s.erase m₁} ‖b m₁‖ · ‖b m₂‖ · w ((m₁ − m₂) + (m₂ − m₁)) ≤ 2 · W · ∑_{n ∈ s} ‖b n‖²`，

所需假设为 `w ≥ 0`、`∑_{1 ≤ r ≤ D} w r ≤ W`，以及 `s` 中任意两元素之差 `y − x`（`x < y`）至多 `D`。`two_sided_gcd_row_sum_le` 是 `w r = gcd(r, c) / r` 的实例，权重和的界由调用者给出。

上游 `DIProposition3OscillatoryKit.diShiftedRowSum_le` 的 docstring 记录的行和中间量用的是具体权重 `gcd(m₁ − m₂, c) / |m₁ − m₂|`，而上面的定理用抽象非负权重 `w`；本模块负责这一转换。

**范围说明。** 本模块不界 `∑_r w r`，不使用 `gcd` 的算术，不证明 `proposition3Estimate127`，也不把 `s` 与 `DIHybridLargeSieve.dyadicIndices N` 认同。这是本仓库为 DI (1.27) 行和中间量自行补上的一步，不是 Deshouillers–Iwaniec 的印刷行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。已由独立子代理复核三轮（首轮 PARTIAL，第二轮 PASS_WITH_FINDINGS，第三轮 PASS_WITH_FINDINGS 并已修其两条 MINOR）；本轮窄范围复核（PASS，0 BLOCKER / 0 MAJOR / 0 MINOR）覆盖第三轮后的 docstring 修订、提交字节、示例与登记物料。人工复核尚未进行，待上游审阅。
