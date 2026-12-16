# 审计归档（`docs/audits/`）

本目录存放对**其他仓库**成果所做的源码审计。审计只记录固定 commit 上能核实的内容，不是对任何结果的数学认证。每份审计的作者、来源与模型声明写在文件本身和 `docs/attribution.d/` 中。

新增审计时：按被审计的仓库放进子目录（没有合适的子目录就新建一个）；在 `docs/catalog.d/` 登记一条 `kind: "document"`、`stage: "research-audit"` 的条目；再在下表加一行。

## 多仓库

| 日期 | 审计 | 内容 |
| :--- | :--- | :--- |
| 2026-12-09 | [跨仓库 Lean 定理审计](./2026-12-09-cross-repo-theorem-audit.md) | 对 `goldbach-proofs` 与 `Visio-Vanitas` 名下数论仓库的定理级扫描与分类 |

## `goldbach-proofs`（[`goldbach-proofs/`](./goldbach-proofs/)）

审计对象是 `CGandGameEngineLearner/goldbach-proofs`。

| 日期 | 审计 | 内容 |
| :--- | :--- | :--- |
| 2026-12-02 | [垃圾值与空真范围审计](./goldbach-proofs/2026-12-02-junk-value-audit.md) | `audit_statements.py` 的审计摘要；[完整生成报告](./goldbach-proofs/2026-12-02-junk-value-audit-full.md) |
| 2026-12-10 | [成果审查：固定快照总结](./goldbach-proofs/2026-12-10-goldbach-proofs-results.md) | 固定快照上成果的总结；机器可读证据在 [`2026-12-10-goldbach-proofs-results/`](./goldbach-proofs/2026-12-10-goldbach-proofs-results/) |
| 2026-12-10 | [跨猜想关联：阶段补审](./goldbach-proofs/2026-12-10-goldbach-cross-conjecture-followup.md) | 跨猜想审查的阶段补审；之后的逐 commit 增量见下方「快照」 |
| 2026-12-10 | [跨猜想关系：阶段三审查](./goldbach-proofs/2026-12-10-goldbach-cross-conjecture-stage3.md) | 跨猜想审查第三阶段 |
| 2026-12-10 | [反射 Chowla 与 Corrádi–Kátai 线](./goldbach-proofs/2026-12-10-reflected-chowla-stage.md) | Liouville / Möbius 反射终端与本仓路线障碍的一致性核对 |
| 2026-12-11 | [Log-rank rectangle exponent](./goldbach-proofs/2026-12-11-goldbach-logrank-cross-conjecture-stage.md) | 一个依赖链可编译、可与著名开放问题比较的候选；[证据](./goldbach-proofs/2026-12-11-goldbach-logrank-cross-conjecture-evidence.json) |
| 2026-12-11 | [素数移位奇偶信息与 Chen 推论](./goldbach-proofs/2026-12-11-goldbach-parity-chen-stage.md) | 素数采样 Möbius / Liouville 平均与 Chen 型终端的复核；[证据](./goldbach-proofs/2026-12-11-goldbach-parity-chen-stage-evidence.json) |
| 2026-12-12 | [12 月 11–12 日证明的跨猜想审计](./goldbach-proofs/2026-12-12-cross-conjecture-stage.md) | 这两天的证明能否组成其他著名猜想；[证据](./goldbach-proofs/2026-12-12-cross-conjecture-stage-evidence.json) |
| 2026-12-13 | [12 月 12–13 日跨猜想阶段审计](./goldbach-proofs/2026-12-13-cross-conjecture-stage.md) | 按命题量词、实际导入依赖与外部形式核验边界审计这两天的派生结果；[证据](./goldbach-proofs/2026-12-13-cross-conjecture-stage-evidence.json) |
| 2026-12-14 | [12 月 13–14 日跨猜想阶段审计](./goldbach-proofs/2026-12-14-cross-conjecture-stage.md) | 审计 Morton–Silverman、动力系统 Lang、一般 Skolem 与 Artin 相关端点；[证据](./goldbach-proofs/2026-12-14-cross-conjecture-stage-evidence.json) |
| 2026-12-15 | [12 月 14–15 日跨猜想阶段审计](./goldbach-proofs/2026-12-15-cross-conjecture-stage.md) | 覆盖冻结窗口内全部相关模块族，记录对猜想与著名问题有帮助的候选、条件结论、形式化和辅助结果；[证据](./goldbach-proofs/2026-12-15-cross-conjecture-stage-evidence.json) |

### 快照（[`goldbach-proofs/snapshots/`](./goldbach-proofs/snapshots/)）

2026-12-10 对上游逐个 commit 所做的增量审查，按上游 commit 前缀命名。阅读时先看上表的总结，再按需要查对应快照。

| 上游 commit | 快照 |
| :--- | :--- |
| `083921` | [增量审查：08392168 阶段报告](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-083921.md) |
| `3d1c047` | [3d1c047 阶段补记](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-3d1c047.md) |
| `5d33e23` | [5d33e23 阶段补记](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-5d33e23.md) |
| `700041` | [700041 增量阶段报告](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-700041.md) |
| `a463e952` | [a463e952 阶段报告](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-a463e952.md) |
| `cd42eb24` | [cd42eb24 阶段报告](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-cd42eb24.md) |
| `d7aeeb07` | [d7aeeb07 阶段报告](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-d7aeeb.md) |
| `dd8c7caf` | [dd8c7caf 增量审计](./goldbach-proofs/snapshots/2026-12-10-goldbach-cross-conjecture-followup-dd8c7.md) |
