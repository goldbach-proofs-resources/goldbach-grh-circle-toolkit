# Opt-in 并行内核重放预检工具（`scripts/parallel_pretest_replay.py`）

> **安全边界声明（PRETEST-ONLY / NON-AUTHORITATIVE）**：
> 本工具严格定位为 **防 DDoS 快速预筛（Pretest Filter）**，**绝不替代、也绝不修改** `verify.py`、上游 `CheckLemma.lean`、`ci_pr_gate.py` 或 `.github/scripts/main_guard.py` 中的官方单线程权威核验路径。在经人类内核专家完整审定前，任何通过本工具预检的提交仍必须由官方单线程内核重放签发最终裁决。

---

## 一、核心设计（`parallelReplay v2.1`）

1. **零妥协拓扑前沿批处理（Frontier-Level Batching）**：
   - 无临时 `axiomDecl` 占位、无定理改名、单真实 `Kernel.Environment`；
   - 显式 `UnitId.quotInit` 标签（绑定 `Eq` 依赖与 `Quot / Quot.mk / Quot.lift / Quot.ind`，杜绝名为 `Quot` 的普通声明绕过）；
   - 将互归纳块及其全部 `ctorInfo` / `recInfo` 归属到原子生成节点，并无条件保留全量 `ctorInfo` / `recInfo` 终检；
   - 基环境已满足的同签名重复定理提前放行，与官方 `Lean/Replay.lean` 对齐；
   - 仅在某条 `TheoremVal` 的全部前置依赖均已提交进真实 `env` 后，以**原名与原始 `TheoremVal`** 通过 `IO.asTask (prio := .dedicated)` 并行调用官方 C++ `env.addDeclCore`。
2. **并发内存安全与确定性诊断**：
   - 无论成功或报错，强制排空（`IO.wait`）全部 worker 任务后才退出，兼容 `region.free` 生命周期；
   - 使用结构化 `Name.quickLt` 选错，保证报错声明名跨 worker 数（1/2/4/8）100% 确定一致。
3. **零仓库污染**：
   - 临时 Lean harness 仅在仓外临时目录（或显式传入的仓外 `--cache-dir`）生成与编译，绝不向 Git 工作树写入 `.olean` / `.exe` / `unsafe` Lean 源码；
   - 每份 JSON 输出强制写入 `"authority": "PRETEST_ONLY_NON_AUTHORITATIVE"` 与 `"requires_official_replay": true`。

---

## 二、大规模实测与等价性验证摘要（Lean `v4.36.0` + Mathlib `fc4f59e5`）

经 Codex (`gpt-6.2-sol`) 两轮内核级等价性审查与 80 模块跨领域压测（12 个 Mathlib 领域 + 3 个真实主仓 `Conjectures.Goldbach.*` 模块，含 `Init.Prelude` 真实 `Quot` 与 20+ 真实归纳模块）：

- **大规模差分等价性**：完成运行的 **79/79 个模块**（9,048 个新增常量 / 7,092 条定理）与官方单线程 `base.replay` 逐常量全字段 + `quotInit` **100% 完全一致，零差异**（8 核中位加速 `1.75×`，最高 `3.31×`）；
- **真实重型哥猜证明单测**：`Conjectures.Goldbach.Rfc11Rfc12CutpointWitness`（209 常量 / 159 定理，椭圆曲线素性证书）在独立不限时运行中 207/207 常量完全一致，预热稳态单核 `36,554 ms` → 8 核 `10,968 ms`（`3.33×`，相对 1w `3.84×`）；
- **多错误确定性压测**：**576 组输入 / 2,304 次调用**（宽度最高 8,192 声明）跨 1/2/4/8 worker 与不同 `HashMap` 插入顺序，完整错误诊断 **100% 一致**。

---

## 三、命令行用法

```bash
# 查看预检 harness 指纹与非权威声明（完全离线）
python scripts/parallel_pretest_replay.py harness-info

# 对锁定 Lean 4.36.0 工程中的已编译模块执行防 DDoS 并行预检（绝不修改任何仓库文件）
python scripts/parallel_pretest_replay.py check \
  --project /path/to/goldbach-proofs/lean \
  --module Mathlib.Algebra.Polynomial.Basic \
  --workers 4 --max-workers 8 --timeout 180 \
  --diff-official
```
