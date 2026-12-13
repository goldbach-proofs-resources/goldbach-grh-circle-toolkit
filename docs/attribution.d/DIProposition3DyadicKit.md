# DIProposition3DyadicKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3DyadicKit.lean) · [示例](../../lean/Examples/DIProposition3DyadicKitDemo.lean) · [许可证](../../LICENSE)

本模块把 `DIProposition3TwoSidedKit` 的双侧行和界放到二进块 `DIHybridLargeSieve.dyadicIndices N = {n : N < n ≤ 2N}` 上，并给出显式常数：

`∑_{m₁} ∑_{m₂ ≠ m₁} ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂| ≤ 2 · c.divisors.card · (1 + log ⌊N⌋) · proposition3CoefficientEnergy N b`，

唯一假设是 `1 ≤ c`。权重和由上游 `DIProposition3OscillatoryKit.gcd_harmonic_row_sum_le` 给出，右端能量由上游 `DIProposition3.proposition3CoefficientEnergy_eq_sum` 给出。`dyadicIndices_mem` 与 `dyadicIndices_sub_le_floor` 是仅有的两处用到索引集定义不等式的步骤。

**范围说明。** 本模块不把 `c.divisors.card · (1 + log ⌊N⌋)` 吸收进 `N^ε`，也不证明 `proposition3Estimate127`。这是本仓库为 DI (1.27) 行和中间量自行补上的一步，不是 Deshouillers–Iwaniec 的印刷行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。已由独立子代理复核（PASS，零发现）；本轮窄范围复核（PASS，0 BLOCKER / 0 MAJOR / 0 MINOR）复测了提交字节、示例与登记物料。人工复核尚未进行，待上游审阅。
