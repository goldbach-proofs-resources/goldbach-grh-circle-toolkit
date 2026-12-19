# Attribution Shard: `LinnikK6WheelTailKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/LinnikK6WheelTailKit.lean`](../../lean/GoldbachCircleToolkit/LinnikK6WheelTailKit.lean)、[`lean/Examples/LinnikK6WheelTailKitDemo.lean`](../../lean/Examples/LinnikK6WheelTailKitDemo.lean)
- **性质与许可**：原创 Lean 4.36.0 代码（纯 Mathlib，Apache-2.0；作者 `@msqiqi10`，原始 PR #122，对应 `research_handoff/reports/k6_full_modulus_margin.md`）。零外部公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
- **内容**：从零独立形式化 K=6 全模轮尾与双圆盘认证骨架：无平方轮模 Ramanujan 和精确欧拉积（`wheel_ramanujan_sum_eq`、`wheel_ramanujan_sum_re_eq`）、模 3 立方根轨道矩闭式与径向下界（`orbitMoment_four_eq`、`orbitMoment_six_eq`、`orbitMoment_five_le_sqrt`）、保留相位多项式轨道和与成本轨道恒等式（`mod3_orbit_homogBivPoly_sum`、`mod3_orbit_costPoly_sum`、`mod3WeightedPoly_swap`）、省略轨道全模 Cauchy–Schwarz 尾界（`omitted_numerator_tail_bound`、`omitted_cost_tail_bound`、`full_modulus_ratio_bridge`），以及闭双圆盘至闭上半单位圆盘的共轭对称归约与复多项式 Taylor 方格上界（`bidisk_pointwise_reduction_upperHalfDisk`、`poly_taylor_box_bound`）。
- **生成模型 / 工具**：原 PR #122 声明 `Model: Gemini 4 Neon / harness: Antigravity`。人工复核与内核审计由原 PR #122 维护者复验与 `pr-auto-gate` 完成。
- **迁移说明**：自 PR #122（head `90cfa23`）迁移至零冲突 drop-in 分片布局；将命名空间封装为 `GoldbachCircleToolkit.LinnikK6WheelTail` 并将 5 条内部 `omega3_*` 引理标记为 `private`，同时在 `orbitMoment_four_eq`/`orbitMoment_six_eq` 文档注释中显式引用 `LinnikMechanism2Mod3Kit` 的对应定理。
