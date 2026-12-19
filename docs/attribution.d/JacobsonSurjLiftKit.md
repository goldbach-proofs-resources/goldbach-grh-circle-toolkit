# Attribution Shard: `JacobsonSurjLiftKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/JacobsonSurjLiftKit.lean`](../../lean/GoldbachCircleToolkit/JacobsonSurjLiftKit.lean)、[`lean/Examples/JacobsonSurjLiftKitDemo.lean`](../../lean/Examples/JacobsonSurjLiftKitDemo.lean)
- **性质**：**原创** Lean 4.36.0 代码（纯 Mathlib），非改编。全部证明与文档均为本 PR 从零编写。
- **来源与许可**：代码由 `@21dora` 在对《`goldbach-proofs` 研究台任务 `L-goldbach-gas-nakayama-surj-lift`》（已在 `CGandGameEngineLearner/goldbach-proofs#8386` 验收合入）攻关过程中得出；该命题脱离具体任务成立，按 [CONTRIBUTING.md](../../CONTRIBUTING.md) 第 0 节「离开具体题目也成立」的收录判据收入 Tier 1。不引用上游 `Conjectures.*`，不包含任何未验收任务的证明内容，仅靠 Mathlib 现有 API（`Ideal.quotientKerAlgEquivOfSurjective`、`TensorProduct.quotTensorEquivQuotSMul`、`Module.projective_lifting_property`、`Submodule.eq_bot_of_le_smul_of_le_jacobson`）。遵循 Apache-2.0 许可发布。
- **主要命题：** `A ⧸ ker(algebraMap A B) ≃ₐ[A] B`、`B ⊗ₜ[A] M ≃ₗ[A] M ⧸ (I • ⊤)`、`eq_top_of_sup_eq_top`（Nakayama 形式）与主定理 `exists_surjective_lift`：当 `I ≤ jacobson A` 且 `M` 有限生成时，`B`-线性满射 `(Fin r → B) → B ⊗ₜ[A] M` 可提升为 `A`-线性满射 `(Fin r → A) → M`，并在 `x ↦ 1 ⊗ₜ x` 下与原映射相容。
- **生成与工具声明**：由 AI agent（DeepSeek Harness，模型 `deepseek-flash`）辅助完成证明写作与定理化；在 Lean 4.36.0 + 锁定 Mathlib 下编译通过，`#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`。
- **公理审计**：`exists_surjective_lift`、`eq_top_of_sup_eq_top`、`tensorEquivQuot_tmul_one`、`algEquivQuot` 四条公开声明均为标准三公理。
