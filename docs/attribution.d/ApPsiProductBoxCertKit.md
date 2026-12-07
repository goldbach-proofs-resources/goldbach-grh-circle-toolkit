# Attribution Shard: `ApPsiProductBoxCertKit`

- **组件路径**：[`lean/GoldbachCircleToolkit/ApPsiProductBoxCertKit.lean`](../../lean/GoldbachCircleToolkit/ApPsiProductBoxCertKit.lean)、[`lean/Examples/ApPsiProductBoxCertKitDemo.lean`](../../lean/Examples/ApPsiProductBoxCertKitDemo.lean)
- **来源与性质**：**改编并一般化（adapted & generalized）**自 [`fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds`](https://github.com/fchvvjchvccj-cmyk/-goldbach-ap-prime-error-bounds)（commit `a7ba2a5`，Apache-2.0 许可，原作者 `@fchvvjchvccj-cmyk`，对应原仓库 `lean/Task99Certificate.lean`、`lean/Task99Grid.lean` 与 `lean/Task99Sieve.lean`）。
- **核心改动**：
  - 将原仓库中硬编码的 `1.745` 常数一般化为任意整数尺度参数 `scaledRadius : ℕ`（对应误差半径 `(scaledRadius : ℝ) / 10^10`），并补充单调放缩引理 `sqrtBoundAt_mono` 与 `sqrtBoundAt_le_const`；
  - 将三份关联模块合并为单一主题的纯 Mathlib 文件，封装进独立命名空间 `GoldbachCircleToolkit.ApPsiProductBoxCert`，并补充小规模快速内核校验示例 `ApPsiProductBoxCertKitDemo.lean`。
- **公理与合规**：零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`，公理依赖严格限定为 `[propext, Classical.choice, Quot.sound]`，遵循 Apache-2.0 许可发布。
- **生成模型声明**：Gemini（人工/自动核验 `main_guard.py`、`check_tool_catalog.py`、`check_links.py`、`unittest` 及 Lean 4.36.0 实机编译与 `#print axioms` 审计）。
