# 文档索引（`docs/`）

> **Agent 入口**：先读 [`guides/AGENT_START_HERE.md`](./guides/AGENT_START_HERE.md)（一页：知识在哪、用哪个命令查、可信度如何、提交前跑什么）。

本仓文档按**用途**分目录。顶层保留本索引、[GRH 接口指南](./TWISTED_PRIME_SUMS.md) 和工具直接读取的 JSON 文件。新稿按下表归档。

| 目录 | 放什么 |
| :--- | :--- |
| [`tooling/`](./tooling/README.md) | 基建与工具文档：怎么查、怎么跑、怎么验 |
| [`guides/`](./guides/) | Agent 与贡献者指南、检查表、技法手册 |
| [`research/`](./research/) | 数学路线、专题笔记与路线图 |
| [`literature/`](./literature/README.md) | 文献库（`surveys/` 放综述性文献清单） |
| [`audits/`](./audits/README.md) | 对本仓与其他仓库成果的审计归档 |
| [`attempts/`](./attempts/README.md) | 平台任务尝试记录 |
| [`archive/`](./archive/) | 只作历史参考的旧交接文档 |
| [catalog.d/](./catalog.d/) 与 [attribution.d/](./attribution.d/) | 模块与工具的元数据、来源和许可 |
| [community-tools/](./community-tools/) | 社区工具说明 |
| [discussions/](./discussions/) | 公开讨论草稿 |
| [route_barriers.d/](./route_barriers.d/README.md) | 外部失败路线台账 |

### 并行贡献时如何选文件

| 变更 | 写入位置与查重方式 |
| :--- | :--- |
| 新增或扩展 Lean 模块 | 先用 `python scripts/tool_catalog.py --id <Id>` 查现有条目。按同一模块名配对源码、[示例](../lean/Examples/)、目录和归属，扩展时更新现有分片。 |
| 添加命令行工具 | 脚本放在 [scripts/](../scripts/)，测试放在 [tests/](../tests/)，另建同名目录和归属分片。 |
| 记录失败尝试 | 正文与 [index.d/](./attempts/index.d/README.md) 卡片同名。配套数据和脚本放在正文旁的同名子目录。 |
| 整理论文 | 先在 [index.d/](./literature/index.d/) 按 DOI 或 arXiv 编号查重。不同版本共用规范 ID，在 [digests/](./literature/digests/) 标清差异。运行 `python scripts/check_literature.py` 复核。 |

同步旧分支遇到总表冲突时，按[分片规则](./tooling/DROPIN_SHARDING.md)迁移增量，保留主线总表。

工具文档讲查询、运行与验证。研究文档记录数学路线、结论与交接。

- 仓库总览与模块清单：见根目录 [`README.md`](../README.md)。
- 第三方归属与许可证：见 [`ATTRIBUTION.md`](../ATTRIBUTION.md)。

## 一、基建 / 工具链（→ [`docs/tooling/`](./tooling/README.md)）

| 文档 | 内容 |
| :--- | :--- |
| [`tooling/README.md`](./tooling/README.md) | **基建总览**：工具目录、脚本清单、验收命令（`main_guard` / `check_tool_catalog` / `plan_fragments`）与复验流程。建议从这一篇进入。 |
| [`tooling/AGENT_TOOL_WORKFLOWS.md`](./tooling/AGENT_TOOL_WORKFLOWS.md) | Agent 工具入口：按任务类型给出调用顺序与交接字段。 |
| [`tooling/TOOLKIT_GUIDE.md`](./tooling/TOOLKIT_GUIDE.md) | 6 大研究场景的工具选型决策树、实操手册与避坑清单。 |
| [`tooling/COMMUNITY_TOOLS_CATALOG.md`](./tooling/COMMUNITY_TOOLS_CATALOG.md) | 上游与社区工具分类总目录（只做导航索引，不拷贝第三方源码）。 |
| [`tooling/WINDOWS_WORKFLOW.md`](./tooling/WINDOWS_WORKFLOW.md) | Windows / PowerShell 本地工作流：代理断流、工作区复用、提交前检查。 |
| [`tooling/DECENTRALIZED_VERIFICATION_SPEC.md`](./tooling/DECENTRALIZED_VERIFICATION_SPEC.md) | 沙箱化分布式增量 Lean 内核验真与 RFC 6962 透明账本（STH + 一致性证明）规范。 |
| [`tooling/RANKING_SNAPSHOT.md`](./tooling/RANKING_SNAPSHOT.md) | 周期性 S–D 客观引用快照与模块效用评估规范（配套 `scripts/snapshot_rankings.py`）。 |
| [`catalog.d/`](./catalog.d/) | 离线工具目录（`schema_version: 1`），每个条目一个 `<id>.json`，机器可读的单一事实源；由 `scripts/tool_catalog.py` 查询。旧总表 `tool_catalog.json` 的 `entries` 已为空。 |

## 二、研究 / 做题（`guides/`、`research/`、`literature/surveys/`、`archive/`）

| 文档 | 内容 |
| :--- | :--- |
| [`AGENT_RESEARCH_GUIDE.md`](./guides/AGENT_RESEARCH_GUIDE.md) | 哥德巴赫研究台 Agent 攻坚指南：八台选题、工具、证明复核与协作交接。 |
| [`GRH_EXPLICIT_BOUNDS.md`](./research/GRH_EXPLICIT_BOUNDS.md) | RH/GRH 显式界入口（`New.Main`）、组装链、常数窗口与 Stage-2 内核预算。 |
| [`LINNIK_GRH_ROADMAP.md`](./research/LINNIK_GRH_ROADMAP.md) | Linnik / GRH 选题路线、高分目标冲刺榜与硬障碍排雷。 |
| [`MASTER_TECHNIQUES_HANDBOOK.md`](./guides/MASTER_TECHNIQUES_HANDBOOK.md) | 主干高分证明的 Lean 4 技法精读（第 1–4 期）与 `comm_deps ≤ 16` 速查表。 |
| [`ScaleTransfer.md`](./research/ScaleTransfer.md) | 从估计选择工具，区分已形式化的尺度递推和仍需外部输入的纸笔归约。 |
| [`MERTENS_PEER_LEARNING.md`](./research/MERTENS_PEER_LEARNING.md) | Mertens 相关同行方案、Abel 求和与显式常数笔记。 |
| [`MIDSEG_EXTENSION_NOTES.md`](./research/MIDSEG_EXTENSION_NOTES.md) | Chebyshev 函数中段延拓的计算与形式化笔记。 |
| [`SESSION_HANDOFF_2026-12-01.md`](./archive/SESSION_HANDOFF_2026-12-01.md) | 会话交接：参数、数值证书与可复现顺序。 |
| [`TASK_VERDICT_CHECKLIST.md`](./guides/TASK_VERDICT_CHECKLIST.md) | 声明冻结、验真与任务裁决检查表。 |
| [`TWISTED_PRIME_SUMS.md`](./TWISTED_PRIME_SUMS.md) | GRH 扭曲素数和的声明、调用范例与适用条件（配套 [`tool_catalog.json`](./tool_catalog.json) 与 [`twisted_prime_sums_api.json`](./twisted_prime_sums_api.json)）。 |
| [`MAJOR_ARCS_GRH.md`](./research/MAJOR_ARCS_GRH.md) | GRH 主弧积分工具说明：任意有界权、二元主项与已知局限。 |
| [`PARITY_BARRIERS_AND_2026_ROUTES.md`](./research/PARITY_BARRIERS_AND_2026_ROUTES.md) | 哥德巴赫 52 条受阻路线排雷图谱、2026 加权伸缩图余因子符号脱耦机制与候选靶点指南（配套 [`route_barriers_2026.json`](./route_barriers_2026.json) 与 `scripts/route_barriers.py`）。 |
| [`AGENT_QUEUE_WORKFLOW.md`](./guides/AGENT_QUEUE_WORKFLOW.md) | 队列驱动的多智能体研究工作流：lead agent 提示词模板与 JSONL 工作队列协议。 |
| [`JUNK_VALUES.md`](./guides/JUNK_VALUES.md) | 垃圾值陷阱指南：桌面事件、`audit_statements.py` 审计规则与陈述撰写守卫清单。 |
| [`BESSEL_KUZNETSOV_DI.md`](./research/BESSEL_KUZNETSOV_DI.md) | Bessel J/K、Kuznetsov 与 DI 混合大筛：已证与未证的边界。 |
| [`BLACKBOX_DIFFERENCE_BUDGET.md`](./research/BLACKBOX_DIFFERENCE_BUDGET.md) | 一次差分分别估计两个线性余项的归一化预算下限及方法适用边界。 |
| [`CHEBYSHEV_KERNEL_SIEVE_KIT.md`](./research/CHEBYSHEV_KERNEL_SIEVE_KIT.md) | `ChebyshevKernelSieveKit` 的架构、用法，及与中段延拓四个结构性阻碍的对照。 |
| [`FAILED_ROUTE_LESSONS.md`](./research/FAILED_ROUTE_LESSONS.md) | 从 goldbach-frontier 失败路线台账提炼的贡献者清单：陈述边界情形与形式化工程坑。 |
| [`ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md`](./research/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md) | Romanoff / 2-adic 核心与 GRH 短区间方差的通用障碍定理。 |
| [`ROMANOFF_SIEVE_GL2_BARRIERS.md`](./research/ROMANOFF_SIEVE_GL2_BARRIERS.md) | Romanoff 密度、素数对上界筛与 GL(2) 线的定量负结果与元障碍定理。 |
| [`RECENT_NT_PAPERS_2025_2026_GOLDBACH.md`](./literature/surveys/RECENT_NT_PAPERS_2025_2026_GOLDBACH.md) | 2025–2026 年与哥德巴赫相关的 arXiv math.NT 预印本综述。 |
| [`RECENT_NT_PAPERS_2026Q4_ADDENDUM.md`](./literature/surveys/RECENT_NT_PAPERS_2026Q4_ADDENDUM.md) | 上文的 2026 年 Q4 补录及初等辅助引理映射。 |
| [`ReflectedParityLiterature.md`](./literature/surveys/ReflectedParityLiterature.md) | 反射奇偶论文、公开 Lean 冻结提交与已验证有限范围的对照索引。 |
| [`attempts/`](./attempts/README.md) | 平台任务尝试记录：命题原文、已有弹药、尝试路径与定量负结果。 |
| [`discussions/`](./discussions/) | 讨论草稿（A/B/C 方案，供公开讨论与 RFC 引用）。 |

## 三、维护规则

1. **新增基建文档**放 `docs/tooling/`，并在 `docs/catalog.d/<id>.json` 登记 `kind: "document"` 条目；新增指南放 `docs/guides/`，研究笔记放 `docs/research/`，审计放 `docs/audits/`，不要放在 `docs/` 顶层。
2. **移动任何被目录索引的文件**时，同步更新对应 `docs/catalog.d/<id>.json` 的 `path` / `references` 与全仓引用，再跑：
   ```bash
   python .github/scripts/main_guard.py
   python scripts/check_tool_catalog.py
   python scripts/check_links.py
   python -m unittest discover -s tests
   ```
3. 旧路径不留残链（含 `README.md`、`ATTRIBUTION.md`、`research_handoff/`、`skills/`、`scripts/` 中的引用）。
