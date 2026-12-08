# Attribution Shard: `lean_ci_memory_precheck`

- **组件路径**：[`skills/lean-ci-memory-precommit/scripts/precheck.py`](../../skills/lean-ci-memory-precommit/scripts/precheck.py)、[`skills/lean-ci-memory-precommit/SKILL.md`](../../skills/lean-ci-memory-precommit/SKILL.md)、[`tests/test_precheck.py`](../../tests/test_precheck.py)
- **许可协议**：采用 [Apache-2.0](../../LICENSE) 许可。
- **原创与协作归属**：
  - 基础内存与栈溢出门禁（`skills/lean-ci-memory-precommit`，含 `exponentiation.threshold`、闭常量大移位/大幂、`PLift` 异步同步栅栏与 8 MiB 主线程栈检查、`reduce; rfl`、裸文件级 `maxHeartbeats`、巨型 hex 字面量及 Job Object `mem_gate.py` / `lean_gate.py`）由 `@kingsznhone` 在 PR `#310` 原创贡献。
  - PR `#308`（`@YiMing-N8S`，经 `@JasperHuwww` 审阅建议合并去重）在不改动 `#310` 既有门禁语义与错误级别的前提下，向 `precheck.py` 合入完整字符串/原始字符串/字符字面量与嵌套注释剥离器、Python 3.11+ 超 4,300 位十进制整数字面量安全解析保护、多文件/目录与 `--json` 输出支持，以及无重叠的 `monolithic-proof`、`broad-mathlib-simp`、`grh-import`（`--fast-track`）三项静态检查与离线单元测试集。
- **模型与工具**：PR `#308` 增量部分由 `Model: Gemini 4 Carbon / harness: Antigravity` 辅助编写。
