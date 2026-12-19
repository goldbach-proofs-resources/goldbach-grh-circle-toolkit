# Attribution Shard: `SixMassTruncationKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/SixMassTruncationKit.lean`](../../lean/GoldbachCircleToolkit/SixMassTruncationKit.lean)、[`lean/Examples/SixMassTruncationKitDemo.lean`](../../lean/Examples/SixMassTruncationKitDemo.lean)
- **性质与许可**：独立原创 Lean 4.36.0 代码（纯 Mathlib，Apache-2.0；作者 `@18894680580`，原始 PR #121）。仅覆盖 `L-goldbach-linnik-six-subpower-shift` 中二幂和截断至 `ε log₂ N` 后的质量上界与元组计数损失簿记部分，不含解析估计、存在性证明或任何上游 `Conjectures.*` / GRH 输入。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **内容**：定义截断长度 `truncLen`，证明 `mass_le_six_mul`（紧界 `6 · 2^L`）、`two_pow_truncLen_le`、`exists_six_mul_le_rpow`（显式阈值 `max 2 (⌈6^(2/ε)⌉ + 1)`）、`exists_mass_le_rpow`、`exists_fin_mass_le_rpow`（`Fin (truncLen ε N)` 版本）、`card_trunc_tuples`（`(L + 1)^6`）与 `truncation_loss_le`（`≤ 6 (A + 1)^5 (A - L)`）。
- **生成模型 / 工具**：原 PR #121 提交于 2026-12-02（早于分片与模型声明规范），正文未记录原作者使用的生成模型或 Harness（此处不作补填/猜测）；本 salvage PR 由维护者 `@Crescent12138` 整理为 drop-in 分片。
- **复核与迁移说明**：原 PR #121（head `ca5d196`）经 `@1942853632` 在 Lean 4.36.0 + Mathlib `fc4f59e` 下独立编译并审计 17 条常量（仅标准三公理）。迁移至零冲突 drop-in 4 文件分片布局，移除已废弃的 `verify.py` `AUDIT_DECLS` 及旧共享总表修改；经 `@Crescent12138` 确认将第 2 行模板残留版权头 `Crescent12138` 更正为作者 `18894680580`；将声明移入 `GoldbachCircleToolkit.SixMassTruncation` 子命名空间（未改动定理证明逻辑）。
