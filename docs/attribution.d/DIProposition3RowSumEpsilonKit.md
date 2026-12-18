# DIProposition3RowSumEpsilonKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3RowSumEpsilonKit.lean) · [示例](../../lean/Examples/DIProposition3RowSumEpsilonKitDemo.lean) · [许可证](../../LICENSE)

本模块把 `DIProposition3DyadicKit` 给出的显式常数 `2 · c.divisors.card · (1 + log ⌊N⌋)` 吸收成 `C · N^ε`。`one_add_log_floor_le_rpow` 给出对数因子的界 `1 + log ⌊N⌋ ≤ (1 + 1/δ) · N^δ`（`1 ≤ N`，`0 < δ`）。`dyadic_row_sum_le_rpow` 给出吸收后的形式：对每个 `ε > 0` 存在只依赖 `ε` 的 `C > 0`，使 `1 ≤ N`、`1 ≤ c`、`c ≤ N` 时

`∑_{m₁ ≠ m₂} ‖b m₁‖ · ‖b m₂‖ · gcd(|m₁ − m₂|, c) / |m₁ − m₂| ≤ C · N^ε · proposition3CoefficientEnergy N b`。

除数因子用上游 `ArithmeticDivisorConstantsKit.divisor_card_le_rpow` 取指数 `ε/2`，对数因子取同一指数，两个 `N^{ε/2}` 相乘得 `N^ε`。

**范围说明。** 本模块不证明 `proposition3Estimate127`。假设 `c ≤ N` 显式给出而非导出：上游 `DIProposition3OscillatoryKit.proposition3Estimate127` 与 `DIProposition3RangeKit.proposition3Estimate127UpperRange` 都带严格不等式 `(P.modulusC : ℝ) < N`；没有这样的界时 `c.divisors.card` 无法被 `N` 的幂控制（固定 `N` 而令 `c = 2^k`，则 `c.divisors.card = k + 1` 无界）。上游 `diShiftedRowSum_le` 的 docstring 点名缺失的移位块一步由 `DIProposition3AssemblyKit`、`DIProposition3TwoSidedKit` 与 `DIProposition3DyadicKit` 供给，本模块只做剩下的常数吸收。这是本仓库为 DI (1.27) 行和中间量自行补上的一步，不是 Deshouillers–Iwaniec 的印刷行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。已由独立子代理复核（PASS_WITH_FINDINGS，0 BLOCKER / 0 MAJOR / 1 MINOR；该 MINOR 是 docstring 用文件名而非命名空间限定名，按上游占多数的既有写法未改）；本轮窄范围复核（PASS，0 BLOCKER / 0 MAJOR / 0 MINOR）覆盖其后的 docstring 修订、提交字节、示例与登记物料。人工复核尚未进行，待上游审阅。
