# goldbach-lean4-contributions: Machine-Verified Lean 4 Archive, Kernel-Budget Playbook, and Static Audit Toolkit (`wessell0-2026-goldbach-lean4-contributions`)

## 1. 元信息与适用定位

- **规范 ID**：`wessell0-2026-goldbach-lean4-contributions`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Yihan Wang（王祎晗，西安交通大学管理学院），[`WESSELL0/goldbach-lean4-contributions`](https://github.com/WESSELL0/goldbach-lean4-contributions)（Apache-2.0，Lean `4.36.0`，56 份已合入上游主线的 `.lean` 归档快照 + 3 个零依赖 `.py` 静态审计脚本 + `PLAYBOOK.md` + `amsart` 手稿，锁定提交 `5fba23d54a641294ba2a92e8c42c8e8ed7c97ef0`，2026-12-06）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（经核实全部 56 份归档文件均取自已合入上游主线的零 `sorry`、标准三公理提交，所附 20 分钟内核回放预算手册与 3 个零依赖静态审计脚本对 Lean 4.36.0 工程实践颇具参考价值；须明确配套 `amsart` 手稿未同行评审、旗舰定理依赖上游公共模块而非独立纯 Mathlib 包，且本次核查未本地编译 56 份快照）
- **核心假设**：无条件（`unconditional`）；混合显式有限区间界与非显式渐近存在性定理（全局标 `constants_effective: false`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`QuadraticStructuralDecompKit`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean)、[`IncidenceCollinearityKit`](../../../lean/GoldbachCircleToolkit/IncidenceCollinearityKit.lean)、[`LinearProgramPackingDualityKit`](../../../lean/GoldbachCircleToolkit/LinearProgramPackingDualityKit.lean)、[`check_guards`](../../../scripts/check_guards.py)、[`audit_statements`](../../../scripts/audit_statements.py)、[`verify_full_mathlib`](../../../scripts/verify_full_mathlib.py)

## 2. 核心问题与一页导读

`WESSELL0/goldbach-lean4-contributions` 是一个严格基于已合入上游主线（`main`）记录整理的 Lean `4.36.0` 形式化成果归档与验证工程工具库（Apache-2.0）。仓库一方面归档了跨七个解析数论与组合专题的 56 份零 `sorry`、仅用标准三公理（`propext`, `Classical.choice`, `Quot.sound`）的 `.lean` 源码快照（18 份定理证明与 38 份形式化拆解）及对应 `amsart` 技术手稿；另一方面提炼了一套可直接迁移到大型 Lean 4 项目的验证工程实践——`PLAYBOOK.md`（聚焦 20 分钟干净环境内核回放预算、导入裁剪与零公理污染清单）及 `toolkit/` 下的三份零外部依赖 Python 3 静态检查脚本。

> **合规性声明（遵循 `ATTRIBUTION.md §4`）**：经核实 `README.md` 与 `provenance/metadata.json`，本仓库归档的全部 56 份 `.lean` 快照均严格来自已合入上游主线的历史提交；本摘要仅记录公开数学定理内容与通用工程审计方法，绝不收录任何未公开细节或第三方 `.lean` 源码镜像。

## 3. 已合入核心数学定理与可复用工程工具清单

### ✅ 归档核心数学成果（均已通过上游 Lean 4.36.0 干净内核校验，0 `sorry`）

1. **二次素数一致剩余类大素因子定理**（`Conjectures.QuadraticPrimes.RedAForcedCompositeLargeFactor`，15,857 行）：存在 $X_0 \ge 3$，对一切 $X \ge X_0$ 并对 $1 \le d \le \log(2+X)$、$r < d^2$ 且 $d^2 \mid r^2+1$ 一致成立——存在奇数 $n \in (X, 2X]$ 满足 $n \equiv r \pmod{d^2}$ 及素因子 $p \mid n^2 + 1$ 使得 $n^{1323} < p^{1000}$（即 $p > n^{1.323}$，将 Merikoski / Deshouillers–Iwaniec–Friedlander 筛与谱大筛框架一致推广至模 $2d^2$ 剩余类）。
2. **平方型目标陈素数例外集幂次节省定理**（`Conjectures.Goldbach.ChenSquareTargets`）：存在 $\delta \in (0, 1)$ 与 $T \in \mathbb{N}$，对一切 $X \ge T$，至多 $X^{1-\delta}$ 个指标 $t \in [1, X]$ 无法将 $6t^2 + 4$ 写为两个陈素数之和 $p + q$（对照 [`grimmelt-teravainen-2025-chen-exceptional-set`](./grimmelt-teravainen-2025-chen-exceptional-set.md)）。
3. **显式 Chebyshev 中高段上界**：对一切实数 $x \in [10^6, 10^{10}]$，证明 $\psi(x) - x \le 0.94\sqrt{x}$（由最小导入组合两段已验上游区间证书 $[10^6, 10^8]$ 与 $(10^8, 10^{10}]$ 得到，关联本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)）。
4. **跨专题自包含定理**：涵盖孪生素数高次素数幂污染项 $o(X)$ 界（4 项）、Log-Rank 补矩阵秩与有界单色矩形覆盖（5 项）、17 个单位正方形装填的规范 $90^\circ$ 朝向与中心分离 $\|c_i - c_j\|^2 \ge 1$（4 项，关联本仓 [`LinearProgramPackingDualityKit`](../../../lean/GoldbachCircleToolkit/LinearProgramPackingDualityKit.lean)）、无三点共线贪心删点界（1 项，关联本仓 [`IncidenceCollinearityKit`](../../../lean/GoldbachCircleToolkit/IncidenceCollinearityKit.lean)）及乘性 $abc$ 平衡区间归约。

### 🛠 可直接复用的零依赖工程资产（Apache-2.0）

| 工具 / 文档 | 核心用途 | 与本仓工程脚本对照 |
| :--- | :--- | :--- |
| `PLAYBOOK.md` | 20 分钟干净环境内核回放预算优化、导入闭包裁剪、公理与语法陷阱清单 | 互补 [`TOOLKIT_GUIDE`](../../tooling/TOOLKIT_GUIDE.md) |
| `toolkit/guard_check.py` | 静态拦截 `sorry`/`admit`、自定义 `axiom`、`native_decide`、`maxHeartbeats` 改写、整库 `import Mathlib` 与 `a%b` 记号陷阱 | 互补 [`check_guards`](../../../scripts/check_guards.py) / [`audit_statements`](../../../scripts/audit_statements.py) |
| `toolkit/overlap_audit.py` | 扫描传递导入闭包中的全限定名冲突并统计 `decide +kernel` 预算 | 互补 [`verify_full_mathlib`](../../../scripts/verify_full_mathlib.py) |
| `toolkit/cut_scanner.py` | 扫描形式化依赖图以定位仅余 0–1 项前置引理的近闭合切分节点 | 互补 [`scan_open_gaps`](../../../scripts/scan_open_gaps.py) |

## 4. 核心工程启示与本仓衔接

1. **导入闭包与内核回放预算治理**：在处理数万行解析数论 Lean 文件（如 `RedAForcedCompositeLargeFactor` 或多段 $\psi(x)$ 拼接）时，限制传递导入、避免无节制引入整库 `Mathlib` 与重型 `decide +kernel` 节点，是把验证时长控制在 20 分钟预算内的关键工程经验。
2. **显式归属与 AI 披露透明性**：`provenance/metadata.json` 明确区分了自包含 Mathlib 证明与基于上游已验基础模块组合而成的定理，完整归功上游原作者并披露 AI 辅助流程，符合现代形式化数学社区的可复现审计标准。

## 5. 已知勘误、边界局限与排雷警示

- **非独立纯 Mathlib 构建包**：仓库作为归档快照库不含独立 `lakefile.lean`；核心数论定理依赖上游 `Conjectures.QuadraticPrimes.LpfBaseline` 等已合入公共模块，须挂载上游 Lean `4.36.0` 环境方可复跑编译。
- **手稿未同行评审**：`paper/main.tex` 与 `paper/red-a-report.tex` 属未同行评审技术预印本，数学界正式引用应锁定已验 Lean 声明与对应上游提交哈希。
- **版权与零镜像**：Apache-2.0 开源仓；遵循 `CONTRIBUTING.md` 绝不镜像第三方 `.lean` 源码入本仓。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 形式化工具与数学核查（GitHub API `WESSELL0/goldbach-lean4-contributions@5fba23d54a64` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 独立抽验）
- **GitHub API 实测核查记录**：
  - 锁定提交：`5fba23d54a641294ba2a92e8c42c8e8ed7c97ef0`（`2026-12-06T11:03:23Z`）；
  - 许可证与文件构成：`Apache-2.0`、56 个归档 `.lean` 文件 + 3 个 `.py` 审计脚本 + 4 个 `.md` 文档；
  - 溯源核查：审读 `README.md`、`LICENSE` 与 `provenance/metadata.json`，确认全部 56 份归档声明来自已合入上游 `main` 的提交（Lean `4.36.0`，`sorry_count = 0`，`custom_axioms = []`）。
  - **核查范围声明**：本次核查经 GitHub API 核实了锁定提交、Apache-2.0 许可、`README.md` 与 `provenance/metadata.json`，并用 Python 对三项旗舰数学结论做了小尺度经验抽验与有理指数核验；**未在本地克隆编译 56 份 `.lean` 快照或执行 3 份静态审计脚本**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 一致剩余类参数 $1 \le d \le \log(2+X)$、$r < d^2$、$d^2 \mid r^2+1$ 及区间 $[10^6, 10^{10}]$ 量词明确；
  - `log_and_boundary_terms`: `PASS` — $\log(2+X)$ 避免小 $X$ 对数退化，奇数 $n \in (X, 2X]$ 边界清晰；
  - `sign_and_parity`: `PASS` — $6t^2 + 4 \equiv 4 \pmod 6$ 与陈素数奇偶模 6 相容（对应 `Grimmelt–Teräväinen` 结构）；
  - `effectiveness_clarity`: `CAVEAT` — $[10^6, 10^{10}]$ 上 $\psi(x) - x \le 0.94\sqrt{x}$ 完全显式，而另外两项渐近定理的 $X_0, T, \delta$ 为存在性非显式；
  - `circularity_hidden_assumptions`: `PASS` — 经上游干净环境检验零 `sorry`、仅标准三公理；
  - `scaling_edge_cases`: `PASS` — $n^{1323} < p^{1000}$ 以纯整数幂避免浮点实数幂误差；
  - `citation_and_errata`: `CAVEAT` — 配套手稿未同行评审，且归档快照依赖上游环境非独立包；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 56 份 Lean 快照；Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - 小尺度经验核查（注：完整 Lean 定理证明 $[10^6, 10^{10}]$）：扫描 $[1{,}000, 100{,}000]$ 上全部整数及左极限，实测 $\max (\psi(x) - x)/\sqrt{x} = 0.710161$（取于 $x = 24{,}137$）$\le 0.94$；
    - 二次素数大素因子有理指数比较：$1323/1000 = 1.323 > 1279/1000 = 1.279$（超出 Merikoski 2022 基准 $\frac{11}{250} = 0.044$）；
    - 陈素数平方目标经验抽验：对全部 $1 \le t \le 100$（至 $6t^2 + 4 = 60{,}004$），均存在陈素数对 $(p, q)$ 满足 $6t^2 + 4 = p + q$（零例外）。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/WESSELL0/goldbach-lean4-contributions/tree/5fba23d54a641294ba2a92e8c42c8e8ed7c97ef0`
- 关联文献与工程脚本：[`grimmelt-teravainen-2025-chen-exceptional-set`](./grimmelt-teravainen-2025-chen-exceptional-set.md) · [`check_guards`](../../../scripts/check_guards.py) · [`audit_statements`](../../../scripts/audit_statements.py)
