# smmercuri/zeta: Certifying the Riemann hypothesis up to bounded height in Lean (`smmercuri-2026-zeta-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`smmercuri-2026-zeta-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Salvatore Mercuri, Bhavik Mehta，[`smmercuri/zeta`](https://github.com/smmercuri/zeta)（Apache-2.0，Lean `v4.35.0`，`main` 分支 346 个 `.lean` 文件 + 28 个 `.py` 文件，锁定提交 `4704234df2d97563936adcaf0b89e2f8955389f9`，2026-11-24）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Apache-2.0 许可完全兼容，Kernel 层仅依赖标准三公理、零 `native_decide`，最高已在 Cirrus 超算达成 $T = 100{,}000{,}300$ / $248{,}008{,}818$ 个零点的纯内核认证，且 `v1-1.8956e6` 直接供 [`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) 桥接使用；须明确 `1e7`/`1e8` 标签不含生成证书源码、`Native` 层引入 `native_decide`、工具链为 `v4.35.0`，且本次未本地编译）
- **核心假设**：无条件（`unconditional`）导出有限高度 RH 与单零点定理（`finite-rh`）；全常数显式有效（`constants_effective: true`）
- **关联障碍与模块**：无阻塞障碍；模块 [`ZetaCriticalLineHadamardKit`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)、[`ZetaGlobalZerosGrowthKit`](../../../lean/GoldbachCircleToolkit/ZetaGlobalZerosGrowthKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)、[`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md)

## 2. 核心问题与一页导读

在形式化解析数论中，将 [`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md) 式的有限高度黎曼猜想数值验证（历史上依赖未形式化的 C/arb 区间算术程序）搬进定理证明器内核，长期被视为高难度里程碑。`smmercuri/zeta` 设计了「Python 提议器（Proposer）$\to$ Lean 编译式原语预检器（Native Checker）$\to$ Lean 纯内核认证器（Kernel Certifier）」三层信任架构，在 Lean 4 内核中从零形式化了 Turing 方法、Riemann–Siegel $Z$-函数误差界、`Enclosure` 二分分裂区间算术库与 `Bernoulli` 库，将内核级有限高度 RH 认证一路推进到 **$T = 100{,}000{,}300$**（$248{,}008{,}818$ 个零点、6,013,448 个生成模块、66,053,993 行 Lean 代码）。

## 3. Lean 已证核心与显式假设边界总表

### 核心定理签名（`Zeta/Main.lean`，`#guard_msgs` 强制校验仅 `[propext, Classical.choice, Quot.sound]`）

```lean
def RiemannHypothesisUpTo (T : ℝ) : Prop :=
  ∀ s, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → |s.im| < T → s.re = 1/2

def SimpleZerosUpTo (T : ℝ) : Prop :=
  ∀ s, riemannZeta s = 0 → s.im ∈ Ioo 0 T → meromorphicOrderAt riemannZeta s = 1
```

### 已认证 Frontier 高度与算力成本（逐行核对自 README）

| 高度 $T$ | 分支 / 标签 | 认证零点数（至紧邻上 Gram 点） | Kernel 核时 | Kernel ms/零点 | 证书与数据归档 |
|---:|---|---:|---:|---:|---|
| `10,011` | `main` / `v1-1e4` | `10,156` | `0.13 h` | `46` | 完整在仓；全局 Comparator 已通过 |
| `100,013` | `1e5` / `v1-1e5` | `138,090` | `2.5 h` | `65` | 完整在仓；全分片 Comparator 已通过 |
| `1,000,449` | `1e6` / `v1-1e6` | `1,748,002` | `79 h` | `164` | 完整在仓；全分片 Comparator 已通过 |
| `1,895,609` | `1.8956e6` / `v1-1.8956e6` | — | — | — | 直接桥接 [`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) |
| `10,001,072` | tag `v1-1e7` | `21,138,563` | `3,161 h` | `538` | Zenodo `10.5281/zenodo.24090489` |
| `100,000,300` | tag `v1-1e8` | `248,008,818` | `139,753 h` | `2,029` | Cirrus 超算 128 节点；Zenodo `10.5281/zenodo.24085182` |

## 4. 关键方法机制与本仓工具库衔接

- **内核工程优化**：元程序预先算出所有区间端点与部分和，内核仅用 GMP 自然数整数字面量比较核验不等式；通过辅助引理密封（sealing）复用 $\log n, 1/\sqrt{n}, \pi$，用 `mainSumRS_step2` 步进两项把每项引理调用从 18 次大幅压缩；按 $\min(200, \lfloor 2.75/(2.4\cdot 10^{-5}\nu)\rfloor)$（$\nu = \lfloor\sqrt{t/(2\pi)}\rfloor$）控内存 $\le 3.35$ GB/worker，并经 125 扇入分组树聚合所有 `BatchSpec`（$10^8$ 使用 3 层分组树）。
- **五大内置库与外部依赖**：`Zeta`（辐角原理、Hadamard 分解、Euler–Maclaurin、Riemann–von Mangoldt、Riemann–Siegel、Turing 方法）、`Enclosure`（`exp/log/sin/cos/arctan/pi/sqrt` 内核区间算术）、`Bernoulli`（含 Kummer 正则素数扫描）、`Native`（编译型 `NativeEval` + `native_decide` 快速预检）以及外部锁定分叉 `PrimeNumberTheoremAnd`（矩形留数、Borel–Carathéodory）。
- **与本仓生态衔接**：其 `v1-1.8956e6` 与 [`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) 及 [`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md) 构成显式素数界的形式化底座链；理论层与本仓 [`ZetaCriticalLineHadamardKit`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)、[`ZetaGlobalZerosGrowthKit`](../../../lean/GoldbachCircleToolkit/ZetaGlobalZerosGrowthKit.lean) 及 [`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean) 高度对应。

## 5. 已知勘误、边界局限与排雷警示

1. **高高度标签缺证书源码与超高复现成本**：因 GitHub 容量限制，`v1-1e7` 与 `v1-1e8` 标签内 `Zeta/Main.lean` 仍停留在 $10^4$，必须另行从 Zenodo 下载零点数据并用 `scripts/gen_certificates.sh` 重建；`1e8` 纯内核全量重跑需约 `139,753` CPU 核时与 TB 级中间存储（构建脚本支持按批次压缩或丢弃 private `.olean` 及 `.setup.json`）。
2. **Comparator 全局检验受 Lean 4 哈希退化限制**：受 `lean4#15686`（大二进字面量模 $2^{64}$ 哈希碰撞）影响，超过 $10^4$ 无法运行单次全局 `comparator/run.sh --force`，目前 $10^5$ / $10^6$ 为完整分片 Comparator 验证，且尚无 Comparator 目标检验 `SimpleZerosUpTo` 本身。
3. **信任层边界与工具链差**：务必严格区分 `Zeta.*`（纯内核三公理）与 `Native.*`（每批引入一条 `native_decide` 公理）；仓库锁定 `leanprover/lean4:v4.35.0`（本仓为 `v4.36.0`），绝不镜像第三方 `.lean` 源码入本仓。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 形式化工具核查（GitHub API `smmercuri/zeta@4704234df2d9` + 完整 README 审计 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) Riemann–von Mangoldt 零点数与缩放公式验算）
- **核查范围声明**：本次核查经 GitHub API 实测核实了锁定提交 `4704234df2d97563936adcaf0b89e2f8955389f9`（`2026-11-24T14:11:24Z`，`zeta v1`）、Apache-2.0 许可证、`leanprover/lean4:v4.35.0`、`main` 分支 346 个 `.lean` 文件 + 28 个 `.py` 文件、全部 501 行 README（含定理签名、信任模型、Frontier 表格与 Zenodo DOI），并用 Python 独立交叉检验了全部零点计数与算力表格；**未在本地克隆编译任何 Lean 文件或重跑 Comparator**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — `RiemannHypothesisUpTo T` 准确排除平凡零点 $-2(n+1)$ 与极点 $s = 1$，`SimpleZerosUpTo T` 精确使用 `meromorphicOrderAt = 1`；
  - `log_and_boundary_terms`: `PASS` — Note 1 明确说明认证零点数计至紧邻 $T$ 上方的第一个 Gram 点 $g$（解释略高于 $N_{\mathrm{RvM}}(T)$ 1–2 个零点）；
  - `sign_and_parity`: `PASS` — `ZIntervalRS.Certificate` 要求 `I.fstVal * I.sndVal < 0` 且两端点绝对值严格大于 `hardyZErrorBoundRS`；
  - `effectiveness_clarity`: `PASS` — 所有区间、高度、算力与内存公式全显式；
  - `circularity_hidden_assumptions`: `PASS` — Kernel 层以 `#guard_msgs` 强制仅 `[propext, Classical.choice, Quot.sound]`，Native 层信任边界单独透明标注；
  - `scaling_edge_cases`: `PASS` — 批尺寸公式、125 扇入分组树深度与存储弃置策略全链路自洽；
  - `citation_and_errata`: `CAVEAT` — 非同行评审期刊论文，工具链锁定 `v4.35.0`（本仓为 `v4.36.0`），且 `1e7`/`1e8` 标签需配 Zenodo 归档；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 Lean 源码；但 [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 对全部 5 个 Frontier 高度精确校验了 Riemann–von Mangoldt 主项 $N_{\mathrm{RvM}}(T) = \frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8}$：
    - $T = 10{,}011$：实测 `10,156` vs $N_{\mathrm{RvM}} = 10{,}155.87$（$|\Delta| = 0.13$，相对差 $1.25\times 10^{-5}$）；
    - $T = 100{,}013$：实测 `138,090` vs $N_{\mathrm{RvM}} = 138{,}088.58$（$|\Delta| = 1.42$，相对差 $1.03\times 10^{-5}$）；
    - $T = 1{,}000{,}449$：实测 `1,748,002` vs $N_{\mathrm{RvM}} = 1{,}748{,}001.45$（$|\Delta| = 0.55$，相对差 $3.13\times 10^{-7}$）；
    - $T = 10{,}001{,}072$：实测 `21,138,563` vs $N_{\mathrm{RvM}} = 21{,}138{,}561.62$（$|\Delta| = 1.38$，相对差 $6.52\times 10^{-8}$）；
    - $T = 100{,}000{,}300$：实测 `248,008,818` vs $N_{\mathrm{RvM}} = 248{,}008{,}815.90$（$|\Delta| = 2.10$，相对差 $8.48\times 10^{-9}$）；
    - 同步验证了全部 5 行的 CPU-ms/零点表值与 `v1-1e8` 缩放参数（$\nu = 3{,}989$、批大小 `28`、$125^3 < 6{,}013{,}448 < 125^4$）。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/smmercuri/zeta/tree/4704234df2d97563936adcaf0b89e2f8955389f9`
- Zenodo 零点与 Comparator 归档：`v1-1e7`（`https://doi.org/10.5281/zenodo.24090489`）· `v1-1e8`（`https://doi.org/10.5281/zenodo.24085182`）
- 关联生态条目：[`garald1-2026-rsbounds-lean`](./garald1-2026-rsbounds-lean.md) · [`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md) · [`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)
- **版权红线说明**：Apache-2.0 开源仓库，完全兼容本仓 MIT/Apache-2.0 边界；遵循 `CONTRIBUTING.md` 绝不镜像任何第三方 `.lean` 源码或数据文件，仅保存独立核查索引与官方指针。
