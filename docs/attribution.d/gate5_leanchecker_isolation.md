# Attribution Shard: `gate5_leanchecker_isolation`

- **组件路径**：[`scripts/ci_pr_gate.py`](../../scripts/ci_pr_gate.py)（`_compute_module_ancestors`、`_stage_olean_closure` 与 `run_gate5_lean_kernel_replay` 的 `leanchecker -v` 隔离目录重放逻辑）、[`tests/test_ci_pr_gate.py`](../../tests/test_ci_pr_gate.py)（`Gate5PrefixIsolationTest`）
- **性质与许可**：`@YiMing-N8S` 独立原创补丁，Apache-2.0 许可。仅依赖 Python 标准库。
- **复用与致谢**：从 PR `#307` 按 `@JasperHuwww` R2 评审建议独立拆出，避免 `leanchecker -v <mod>` 按 `Name.isPrefixOf` 匹配 `LEAN_PATH` 下未导入的 `<mod>.*` 子模块 `.olean` 导致单进程重复重放与 OOM；同时采纳 `@JasperHuwww` 建议将 `_compute_module_ancestors` 模块名匹配扩展为 `(?:\.[A-Za-z0-9_']+)*` 以完整捕获多层嵌套导入。
- **模型与工具声明**：Model: Gemini 4 Carbon / harness: Antigravity。在 `@YiMing-N8S` 指导下完成实现与单测核验。
