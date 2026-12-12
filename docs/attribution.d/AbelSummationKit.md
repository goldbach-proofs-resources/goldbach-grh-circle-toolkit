# Attribution Shard: `AbelSummationKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/AbelSummationKit.lean`](../../lean/GoldbachCircleToolkit/AbelSummationKit.lean)、[`lean/Examples/AbelSummationKitDemo.lean`](../../lean/Examples/AbelSummationKitDemo.lean)
- **性质**：**原创** Lean 4.36.0 代码（纯 Mathlib）。
- **为何值得收录**：Mathlib 目前没有分部求和恒等式（`grep` `sum_range_by_parts` / `abel_sum` 均无命中），而它是解析数论中所有部分求和论证的基础工具。本模块在一般交换环上给出恒等式，不限定序关系。
- **主要命题**：
  - `sum_range_mul_sub`：`∑_{k<n} a k * (b (k+1) - b k) = a n * b n - a 0 * b 0 - ∑_{k<n} (a (k+1) - a k) * b (k+1)`
  - `sum_range_succ_mul_sub`：同一恒等式的 `Finset.range (n+1)` 索引形式
  - `sum_range_sub_mul_comm`：重排形式，用 `Σ aₖΔbₖ` 表示 `Σ Δaₖ bₖ₊₁`
- **来源与许可**：由 `@21dora` 为本工具库从零编写，不引用上游 `Conjectures.*`，仅依靠 Mathlib 的 `Finset.sum_range_succ`。遵循 Apache-2.0 许可发布。
- **生成与工具声明**：由 AI agent（DeepSeek Harness，模型 `deepseek-flash`）辅助完成写作；在 Lean 4.36.0 + 锁定 Mathlib 下编译通过。
- **公理审计**：三条公开声明均为标准三公理 `[propext, Classical.choice, Quot.sound]`。
