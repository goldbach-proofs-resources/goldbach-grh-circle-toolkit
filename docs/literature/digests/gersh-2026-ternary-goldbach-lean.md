# ternary-goldbach-lean: A Lean 4 formalization of the ternary (weak) Goldbach theorem (`gersh-2026-ternary-goldbach-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`gersh-2026-ternary-goldbach-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Gershon Bialer，[`gersh/ternary-goldbach-lean`](https://github.com/gersh/ternary-goldbach-lean)（Apache-2.0，Lean `v4.32.1`，16,267 个 `.lean` 文件 + 305 个 `.py` 文件 + 278 个 `.md` 文件，锁定提交 `27df23af6a712895f22204d0d81102baa74f0ebe`，2026-09-02）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（透明审计计算信任边界的 Helfgott 三素数 Lean 4 工程，无 `sorry` 与 `native_decide`；但 FULL 模式仍含 93 条命名外部计算原子、Phala/LeanCompCert 账本尚余 75/110 项未完、工具链旧至 `v4.32.1` 且体量远重于 `calr3/ternary-goldbach`，本次核查未本地编译 16,267 个文件）
- **核心假设**：显式外部计算与有限 RH 信任边界（`finite-rh`、`conditional-other`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevKernelSieveKit`](../../../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean)、[`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

`gersh/ternary-goldbach-lean` 是较早（2026 年 7–9 月）在 Lean 4 中完成 Helfgott 三素数弱哥德巴赫定理（`Math.Problems.TernaryGoldbach.ternary_goldbach : ∀ n : ℕ, Odd n → 7 ≤ n → IsThreePrimeSum n`，对应 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)）全链路装配的超大规模工程（16,267 个 `.lean` 文件）。该项目的显著特色在于**极端透明的信任边界治理**：它严禁 `sorry` 与 `native_decide` 隐式公理，把所有超出普通 Lean 内核计算能力的有限零点验证、数值积分表与 Helfgott–Platt 有限检验显式登记为 93 条带独立对比卡片的命名外部原子，同时构建了 LeanCompCert / Phala TDX 硬件回执迁移框架与 13 个可独立编译的 `ext/` 基础设施包。

## 3. Lean 已证核心、信任边界账本与 `calr3` 横向对照

### ✅ 公开主定理与可复用 `ext/` 扩展包

- **公开主定理**：`Math.Problems.TernaryGoldbach.ternary_goldbach : ∀ n : ℕ, Odd n → 7 ≤ n → IsThreePrimeSum n`（零 `sorry`、零 `native_decide`，完整连接主弧、修复版次弧、素数幂尾项与 $10^{27}$ 有限交接）。
- **快速开发剖面**：`Math/Problems/TernaryGoldbach/Axiomatized/Statement.lean` 提供 `Axiomatized.ternary_goldbach_of_inputs`（接收 `LargeOddSmoothedInput` 与 `FiniteOddGoldbachInput` 两条显式开发假设，便于快速接口迭代，明确禁止用于发布审计）。
- **13 个 `ext/` 扩展包**：包括 `interval_arith`（`verified_interval` 策略与有理区间算术）、`quadrature_engine`、`saddle_point`、`analytic_nt`、`complex_compute`、`effective_asymptotics`、`kernel_certificates` 等，按独立 Lake 目标隔离缓存。

### ⚠️ 审计信任边界账本（截至锁定提交 `27df23af6a71` / `2026-08-31`）与 `calr3` 对比

| 维度 | `gersh/ternary-goldbach-lean` (`2026-09-02`) | [`calr3/ternary-goldbach`](./calr3-2026-ternary-goldbach-lean.md) (`2026-11-28`) |
| :--- | :--- | :--- |
| Lean 工具链 | `leanprover/lean4:v4.32.1` | `leanprover/lean4:v4.35.0` |
| `.lean` 文件数 | `16,267`（+ 305 `.py`） | `459`（依赖 `Garald1/RSBounds` 2,439 模块） |
| 主定理外部信任边界 | **FULL 模式 `96` 原子** = `3` 标准公理 + **`93` 命名外部/文献原子**（FAST 模式另加 `9` 条 `HeavyCertificateStub` 共 `105` 原子） | **仅 `2` 项显式 `Prop` 参数**（`PlattGRH` 与 `BinaryGoldbachInput`），零自定义公理，内核自证至 $10^{27}$ Proth 阶梯 |
| 回执迁移进度 | `PhalaEvidenceBoundary` 110 项（`70` 经验 + `40` 有限证书）：`10` 项 Lean 纯证、`25` 项 receipt-ready、**`75` 项 proof-incomplete** | 无外部回执层，直接通过 Comparator 复验 |

## 4. 核心证明思路与形式化切入点

1. **计算契约分层模式（Contract / Core / Sound / Full / Assumed）**：该项目为大型数值解析数论形式化总结了一套清晰的「计算提供者」接口模式，用 `PhalaEvidenceBoundary.lean` 证明只要填满 110 项类型化回执包即可仅靠标准三公理推出主定理，避免把编译时 `native_decide` 伪装成内核证明。
2. **AI 辅助形式化的诚实防幻觉经验**：README 坦诚记录了早期自主 AI 流水线频繁编造引理与空真陈述的教训，强调必须以干净源重建、可满足性核查与最新 `#print axioms` 作为唯一准绳，这与本仓 [`JUNK_VALUES`](../../guides/JUNK_VALUES.md) / [`audit_statements`](../../../scripts/audit_statements.py) 审计理念高度一致。

## 5. 已知勘误、边界局限与排雷警示

- **重型资源风险与 OOM 警告**：默认并行 `lake build` 曾在 20 核 / 119 GiB 主机触发全局 OOM；FULL 模式 21,957 个构建作业须通过 `tools/safe_lake_build.sh` 单线程（`TG_JOBS=1`）加 22 GiB cgroup 内存限额耗时约 2 小时 23 分钟完成。
- **部分历史模块隔离与未完成谓词**：README 明确指出 `ext/parabolic_cylinder` 中若干旧接口因与原文献公式不匹配已被隔离；`PhalaEvidence` 账本中 1 项 Ramaré 1 亿尺度先驱程序尚未端到端执行其声称的数学谓词。
- **旧工具链与零镜像**：锁定 `v4.32.1`（距本仓 `v4.36.0` 差 4 个大版本）；Apache-2.0 开源仓，本仓绝不镜像第三方 `.lean` 源码。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 形式化工具与数学核查（GitHub API `gersh/ternary-goldbach-lean@27df23af6a71` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 独立复算）
- **GitHub API 实测核查记录**：
  - 锁定提交：`27df23af6a712895f22204d0d81102baa74f0ebe`（`2026-09-02T01:41:42Z`，`Remove ripgrep dependency from profile audit`）；
  - 许可证与工具链：`Apache-2.0`、`leanprover/lean4:v4.32.1`、16,267 个 `.lean` 文件 + 305 个 `.py` 文件 + 278 个 `.md` 文件；
  - 源码直读：直接核查 `README.md` 与 `Math/Problems/TernaryGoldbach/Axiomatized/Statement.lean`，确认快速开发剖面显式分离为 `Axiomatized` 命名空间，且 README 完整披露 FULL/FAST 原子计数与 Phala 迁移缺口。
  - **核查范围声明**：本次核查经 GitHub API 核实了锁定提交、Apache-2.0 许可、`lean-toolchain`、`README.md` 与 `Axiomatized/Statement.lean`，并用 Python 独立验证了奇数 `[7, 5000]` 三素数存在性及信任账本加总；**未在本地克隆编译 16,267 个 `.lean` 文件或本地重跑 `safe_lake_build.sh`**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 顶层目标 `∀ n : ℕ, Odd n → 7 ≤ n → IsThreePrimeSum n` 奇偶与下限 $7$ 精确无误；
  - `log_and_boundary_terms`: `PASS` — $n = 5$ 非三素数之和、$n = 7 = 2+2+3$ 为最小奇数边界精确处理；
  - `sign_and_parity`: `PASS` — 严格限定 `Odd n`；
  - `effectiveness_clarity`: `PASS` — 全常数与有限区间切分显式有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — FULL 模式仍保留 93 条命名外部计算原子（透明可审，但远多于 `calr3` 的 2 项显式 `Prop` 参数）；
  - `scaling_edge_cases`: `PASS` — Helfgott $10^{27}$ 解析下界与 Helfgott–Platt $8.875\cdot 10^{30}$ 有限校验重叠清晰；
  - `citation_and_errata`: `CAVEAT` — 非同行评审工程、工具链停留在 `v4.32.1`，且 1 项 Ramaré 先驱程序与部分历史 `parabolic_cylinder` 接口未完/隔离；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 16,267 个 Lean 文件；Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - 全体 `2,497` 个奇数 $7 \le n \le 5{,}000$ 均可表为三素数之和（零失败），且确认 $n = 5$ 不可表为三素数之和；
    - 信任边界账本算术自洽：`3 + 93 = 96`（FULL）、`96 + 9 = 105`（FAST）、`70 + 40 = 110`（`PhalaEvidence` 域总数）且 `10 + 25 + 75 = 110`。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/gersh/ternary-goldbach-lean/tree/27df23af6a712895f22204d0d81102baa74f0ebe`
- 轻量化对照仓：[`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md) · [`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) · 原著：[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)
