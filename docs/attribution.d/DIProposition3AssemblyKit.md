# DIProposition3AssemblyKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3AssemblyKit.lean) · [示例](../../lean/Examples/DIProposition3AssemblyKitDemo.lean) · [许可证](../../LICENSE)

本模块给出 DI (1.27) 行和中间量的组合部分，共四条纯有限和不等式。对复值序列 `b` 与非负权重 `w`：

- `shifted_energy_row_sum_le`：一般形式。对任意族 `S : ℕ → Finset ℕ`、有限集 `R` 与满足 `∀ r ∈ R, ∀ m ∈ S r, m + r ∈ T` 的环境块 `T`，有 `∑_{r ∈ R} w r · ∑_{m ∈ S r} ‖b (m + r)‖² ≤ (∑_{r ∈ R} w r) · ∑_{n ∈ T} ‖b n‖²`。
- `shifted_product_row_sum_le`：同一形状的乘积形式，另需 `∀ r ∈ R, ∀ m ∈ S r, m ∈ T`，有 `∑_{r ∈ R} w r · ∑_{m ∈ S r} ‖b m‖ · ‖b (m + r)‖ ≤ (∑_{r ∈ R} w r) · ∑_{n ∈ T} ‖b n‖²`。
- `shifted_product_row_sum_le_of_subset`：上式取 `S r = {m ∈ s | m + r ∈ s}`、`T = s` 的实例。
- `shifted_product_row_sum_le_of_weight_sum`：把 `∑_{r ∈ R} w r` 换成调用者给出的任意上界 `W`。

**范围说明。** 本模块不界 `∑_r w r`，不使用 `gcd(m₁ − m₂, c)` 的算术，也不组装 `proposition3Estimate127`；四条定理都不涉及 `c`、`N`、`θ` 或尖点参数。这是本仓库为 DI (1.27) 行和中间量自行补上的一步，不是 Deshouillers–Iwaniec 的印刷行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。已由独立子代理复核两轮（首轮 PASS 带三条 MINOR 并已修，第二轮 PASS_WITH_FINDINGS）；本轮窄范围复核（PASS，0 BLOCKER / 0 MAJOR / 0 MINOR）复测了提交字节、示例与登记物料。人工复核尚未进行，待上游审阅。
