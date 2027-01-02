# 零推理确定性 PR 自动门禁与 JEV 查重规范 (`ci_pr_gate.py` & `pr-auto-gate.yml`)

本文档定义 `goldbach-proofs-resources/goldbach-grh-circle-toolkit` 的**零大模型推理（Zero-LLM Reasoning）自动化审核门禁**。核心目标是将常规数学分片与文档分片 PR 的安全、防注水、防重复与 Lean 4 纯内核验算**100% 下沉为确定性程序与经典特征辅助（JEV）**，使轻量级脚本或低参数弱模型仅需核对单一布尔/枚举字段即可完成确认合入，把高阶算力与核心维护者精力解放到社区扫库与数学知识整理上。

---

## 一、六道确定性门禁流水线（`evaluate`）

每次 PR 提交（或本地执行 `python scripts/ci_pr_gate.py evaluate`）按序运行以下 6 道纯确定性检查：

| 门禁编号 | 检查内容 | 拦截级别 |
| :--- | :--- | :--- |
| `G1_STATIC_SECURITY` | 在内存中直接加载**受信基线分支（`trusted-base`）**的 `.github/scripts/main_guard.py` 扫描候选树（零磁盘改写、严格 LF 换行）；拦截双向/零宽隐形字符（Trojan Source `CVE-2021-42574`）、符号链接与 Lean 元编程/宏覆盖（`elab`、`macro`、`syntax`、`run_elab`、`@[command_elab]`、`Qq`）。 | 任一命中直接 `BLOCKED_DETERMINISTIC_FAIL` |
| `G2_LANE_TRIAGE` | 基于双树 SHA-256 精确对比（完全规避 Git 中文路径八进制转义问题），将变更划分为四条确定性通道：`SAFE_DOC_SHARD`、`SAFE_MATH_SHARD`、`RESEARCH_HANDOFF`、`PRIVILEGED_INFRA`（含 `.github/`、`scripts/`、`skills/`、`tests/`、治理根文件及任何既有文件删除）。 | 非安全分片通道强制标记 `ESCALATE_TO_HUMAN_OWNER` |
| `G3_GOVERNANCE_AND_TESTS` | 调用受信基线的 `check_tool_catalog.py`、`check_links.py`、`verify.discover_ordered_modules`（拦截循环依赖）以及隔离环境下的全量 `python -m unittest`（自动重置 `GIT_CONFIG_COUNT=0`）。 | 任一失败直接 `BLOCKED_DETERMINISTIC_FAIL` |
| `G4_MATH_QUALITY_AND_DEDUP` | **JEV 非 LLM 经典数学质量与查重辅助**（毫秒级、零 Token）：<br>1. `audit_statements.py` 空洞定理硬拦截（`V1`、`V2`、`P1`、`J13`）及结构重言式拦截（`True` 结论、`False` 前提、前提原样复读结论、`X = X` 自反式）；<br>2. 拦截纯有限常数区间玩具模块（`TOY_ONLY_MODULE`）、缺少 `Examples` 调用见证或目录分片的新模块，以及跨 `GoldbachCircleToolkit` / `TwistedPrimeSumGRH` / `Examples` 的导出限定名冲突（`#162`；CI 侧跑静态限定名扫描以控制内存峰值，本地全量内核同环境合编可通过 `python verify.py --project <lean_dir> --coexistence-check` 显式开启）；<br>3. **$\alpha$-归一化 AST 精确判重**（重命名约束变量或混用 `(h : P)` 与 `P →` 均精确命中）+ **IDF 加权 Token 2/3-gram 余弦近重复预警**（`>= 0.80` 告警；PR 新增或改动陈述的任一公开定理 `>= 0.90` 即拦截（`NEAR_DUPLICATE_THEOREM`），其 docstring 写明主线上对应定理名（如 `Red2Tools.minFac_pow_cardFactors_le`）时降为告警（`NEAR_DUPLICATE_NAMED`），规则与校准见 [`RELATED_DUPLICATE_CHECK.md`](RELATED_DUPLICATE_CHECK.md#g4s-near-duplicate-block-jev)；新模块大比例高度雷同直接拦截）；<br>4. **相关结果报告（只告警，从不拦截）**：对 PR 新增或改动的每条公开定理，`lemma_index.duplicate_check` 按所用概念与结论形状（指纹）列出主线上模块外最接近的 3 条已有定理；最高分 `>= 0.45` 时输出 `[RELATED_EXISTING:分数]` 告警（按分数最多 5 条，其余合并为一条计数），并在摘要卡片末尾附全表。设计、校准与实测见 [`RELATED_DUPLICATE_CHECK.md`](RELATED_DUPLICATE_CHECK.md)。 | 空洞/重言式/精确重复/单条近重复（`>= 0.90`，未在 docstring 写明对应定理）/跨模块重名/玩具模块直接拦截；高危退化值、近重复与相关结果输出结构化告警 |
| `G5_LEAN_KERNEL_REPLAY` | 自动计算变更 `.lean` 模块的**最小增量拓扑闭包**（采用分片示例 `lean/Examples/<Kit>Demo.lean` 的新增模块仅需编译 2 个文件），执行 `lean --json`（对变更文件要求**零编译 warning**）、**纯内核 `Lean.importModules (trustLevel := 0) (loadExts := false)` + `Core.CoreM.toIO (Lean.collectAxioms)`**（彻底免疫 `#print axioms` 宏伪造），以及 `leanchecker -v` 独立 C++ 内核重放。全部通过后，在同一构建目录里对 G4 标出的至多 6 对（新定理，最接近的已有定理）尝试 `exact`、`simpa using`、展开双方定义后的 `simpa` 与 `exact? using`（每次 200000 heartbeats，补编基线模块限 300 秒，确认文件限 300 秒，且都不超出 G5 开始后的 15 分钟，剩余不足 1 分钟则跳过）；证出时输出 `[LEAN_CONFIRMED_RESTATEMENT]` 告警。该确认只告警，失败或超时不影响本门禁结果。 | 编译报错、产生 warning、含非标准公理或 `leanchecker` 失败均直接拦截；相关结果确认只告警 |
| `G6_MERGE_CLEAN` | 通过 `git merge-tree --write-tree` 预检与 `main` 的无冲突可合并性。 | 存在冲突直接 `BLOCKED_DETERMINISTIC_FAIL` |

---

## 二、弱模型 / 轻量级值守脚本「三行铁律」操作规程（Zero-Reasoning SOP）

任何值守脚本或弱模型读取 CI 产出的摘要卡片（`$GITHUB_STEP_SUMMARY` 或 `pr-gate-verdict.json`）时，**严禁自行阅读代码推演放行理由**，严格只看 `FINAL_DECISION` 与 `WEAK_MODEL_CAN_APPROVE_AND_MERGE`：

1. **`FINAL_DECISION == "READY_TO_CONFIRM_MERGE"` 且 `WEAK_MODEL_CAN_APPROVE_AND_MERGE == true`**：
   - 含义：仅触碰安全的数学分片或文档分片，且静态安全、单测、反注水、查重与纯内核 Lean 重放全部通过。
   - 动作：**允许直接点击 Approve 并 Merge**。
2. **`FINAL_DECISION == "ESCALATE_TO_HUMAN_OWNER"`（`WEAK_MODEL_CAN_APPROVE_AND_MERGE == false`）**：
   - 含义：全量检查已通过，但触碰了 `.github/`、`scripts/`、`skills/`、`CODEOWNERS` 或删除了既有文件。
   - 动作：**严禁自动合并**，转交人类组织 `Owner` 复核确认。
3. **`FINAL_DECISION == "BLOCKED_DETERMINISTIC_FAIL"`（或 `"PENDING_LEAN_KERNEL_CI"`）**：
   - 含义：确定性门禁未通过（或本地尚未挂载 Lean 环境、需等待云端 `pr-auto-gate` 跑完）。
   - 动作：**严禁批准**；若为 `BLOCKED_DETERMINISTIC_FAIL`，直接原样粘贴 `Blocking Deterministic Issues` 列表退回作者修复。

---

## 三、命令行用法

```bash
# 1. 本地对比受信基线目录与候选工作树（仅跑静态 + 单测 + JEV 查重）
python scripts/ci_pr_gate.py evaluate --base-root /path/to/main --pr-root /path/to/pr

# 2. 本地连同 Lean 4.36.0 纯内核公理审计 + leanchecker -v 一起跑完
python scripts/ci_pr_gate.py evaluate \
  --base-root /path/to/main \
  --pr-root /path/to/pr \
  --lean-project /path/to/goldbach-proofs/lean \
  --json-out pr-gate-verdict.json \
  --fail-on-blocked

# 3. 按 PR 编号直接拉取隔离工作树校验（内置 TOCTOU 提交漂移保护）
python scripts/ci_pr_gate.py evaluate --pr 161 --fail-on-blocked

# 4. 零 Token 扫描全仓待处理 PR 队列并计算无冲突连续合并批次
python scripts/ci_pr_gate.py queue
```

## 四、提前评审与候选组复核

先用只读概览找出当前可以开始审阅的主分支 PR。命令只调用 `gh pr list`，不拉取 PR 代码，不执行测试，不批准或合并。默认最多 30 条，可按需提高上限。

```bash
python scripts/ci_pr_gate.py queue --overview --limit 50
python scripts/ci_pr_gate.py queue --overview --limit 50 --json
```

| 下一步 | 含义 |
|---|---|
| `REVIEW_NOW` | 两项必需检查均由预期工作流报告成功。即使落后 main，也可先看数学与归属。优先显示距检查通过最久的项。 |
| `SYNC_AND_RECHECK` | GitHub 显示已批准但落后 main。同步后必须按新 SHA 重查审批和所有检查。 |
| `WAIT_CHECKS` / `FIX_CHECKS` | 检查不全、未完成或需要修改。跳过的检查不能证明通过。 |
| `DRAFT` / `AUTHOR_CHANGES` / `RESOLVE_CONFLICT` | 等待作者处理。 |
| `CHECK_PROTECTION` / `REFRESH` | 保护规则仍有阻挡或快照不确定，须复核最新状态。 |
| `VERIFY_FOR_QUEUE` | 查阅 GitHub 上的独立审批和门禁回执，确认能否进入队列。概览没有逐文件所有者信息。 |

`seconds_since_checks` 从两项必需检查中较晚的完成时间计算。缺少可靠时间时为 null。它可能包含草稿时间，不能代表人工等待。完整 `queue` 还会抓取分支、核对 head、模拟候选树并报告 `OWNER_REVIEW` 或 `FIX_LOCAL_GATES`。其文本无冲突批次没有验证组合后的数学依赖。两种队列都不能签发合并许可，完整队列每项的 `weak_model_can_approve_and_merge` 均为 false。单 PR 的正式 evaluate 回执规则保持不变。

### 启用 GitHub 合并队列之前

两项必需工作流监听 [merge_group](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#merge_group) 的检查请求。组内较早的 PR 可能已经在最后一次合并的第一父提交中。工作流按事件提供的 base 和 head 核对祖先关系与实际 checkout，并从受信基准比较整个组。缺少或不一致的 SHA 必须失败。组检查需要完整历史，普通 PR 仍只取两层。

受信 main 必须先包含支持 `evaluate --merge-group` 的脚本。组检查成功只对该候选组合有效，不能替代任何单独 PR 的批准。前项失败、退出或更新后须重新检查新组合。变更不会启用队列、修改分支保护或自动合并。可先查看[组织沙箱回放](https://github.com/goldbach-proofs-resources/ci-auto-merge-sandbox/pull/7)核对审批时间对并行收益的影响。
