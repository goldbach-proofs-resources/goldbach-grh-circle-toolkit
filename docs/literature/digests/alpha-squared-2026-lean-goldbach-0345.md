# Lean-Goldbach: A Lean 4 proof of the 0.345 bound on the binary Goldbach exceptional set (`alpha-squared-2026-lean-goldbach-0345`)

## 1. 元信息与适用定位

- **规范 ID**：`alpha-squared-2026-lean-goldbach-0345`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Alpha Squared Labs，[`alpha-squared-labs/Lean-Goldbach`](https://github.com/alpha-squared-labs/Lean-Goldbach)（Apache-2.0，Lean `v4.35.0`，1,026 个 `.lean` 文件、0 个 `.py` 文件，锁定提交 `a6bda044bbd8c179aca1031c19e93a379beed934`，2026-12-02）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（在 Dirichlet GRH 下将二元哥德巴赫例外集界由经典的 $X^{1/2}$ 大幅推进至 $X^{69/200+\varepsilon}$（`0.345`）的里程碑 Lean 4 工程；须明确其「无条件」声明仅因导入未同行评审的 `lsernau/grh-lean@72fead102f66`，自然语言证明未公开，锁定 `v4.35.0` 且单文件峰值内存 `18.57 GB`，本次核查未本地编译全部 1,026 个文件）
- **核心假设**：核心数学证明显式条件于 Dirichlet GRH（`grh`，即 `DirichletLZerosOnLine`）；常数**非有效**（`constants_effective: false`，存在性常数 $C(\varepsilon)$）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)、[`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean)、[`RecentGoldbachSieveMomentsKit`](../../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)

## 2. 核心问题与一页导读

设 $E(X)$ 为 $4 \le n \le X$ 中不能表为两素数之和的偶数个数，设 $G(n) = \sum_{p+q=n} (\log p)(\log q)$（有序素数对，含 $p=q$），并设 $E_t(X)$ 为 $4 \le n \le X$ 中满足 $G(n) < t\, n\mathfrak{S}_2(n)$ 的低表法偶数个数。在 Dirichlet GRH 条件下，Hardy–Littlewood (1924) 证得 $E(X) \ll_\varepsilon X^{1/2+\varepsilon}$，Goldston (1992) 提紧至 $X^{1/2}(\log X)^3$，此前三十余年始终未能突破 $1/2$ 指数；无条件方面由 [`estermann-1938-goldbach-almost-all`](./estermann-1938-goldbach-almost-all.md)、[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)、[`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)（`0.72`）直至 2026 年 `7/10` 渐进。`alpha-squared-labs/Lean-Goldbach` 在 Lean 4.35.0 中完整形式化了一条突破 GRH 经典 $1/2$ 基准的新路线：以 `CubeRootCase.saving31Over200` 相对 $1/2$ 再省 `31/200`，在 Dirichlet GRH 下得到
$$E(X) \le E_{49/100}(X) \ll_\varepsilon X^{69/200+\varepsilon} \qquad \left(\frac{69}{200} = 0.345 = \frac{1}{2} - \frac{31}{200}\right),$$
并附带结构更简洁的 `TwoFifths` 入口（相对 $1/2$ 省 $1/10$，得 $E(X) \le E_{4/25}(X) \ll_\varepsilon X^{2/5+\varepsilon}$）。

## 3. Lean 已证核心与条件/无条件边界总表

### ✅ 经 GitHub 源码核查的条件于 Dirichlet GRH 核心定理（默认构建目标 `LeanGoldbach`）

| 声明与位置 | 精确数学陈述 | 显式前提 |
| :--- | :--- | :--- |
| `LeanGoldbach.lowRepresentationCount_bound_69_200` (`LeanGoldbach/CubeRootExceptionalSet.lean:204`) | $\forall \varepsilon > 0,\ \exists C > 0,\ \forall X \ge 2,\ E_{49/100}(X) \le C\, X^{69/200 + \varepsilon}$ | `hGRH : DirichletLZerosOnLine` |
| `LeanGoldbach.exceptionCount_bound_69_200` (`LeanGoldbach/CubeRootExceptionalSet.lean:209`) | $\forall \varepsilon > 0,\ \exists C > 0,\ \forall X \ge 2,\ E(X) \le C\, X^{69/200 + \varepsilon}$ | `hGRH : DirichletLZerosOnLine` |
| `LeanGoldbach.TwoFifths.lowRepresentationCount_bound` / `exceptionCount_bound` (`LeanGoldbach/TwoFifths.lean`) | 简化入口：$E(X) \le E_{4/25}(X) \ll_\varepsilon X^{2/5 + \varepsilon}$ | `hGRH : DirichletLZerosOnLine` |

### ⚠️ 经上游 `lsernau/grh-lean` 实例化的「无条件」封装（显式构建目标 `+LeanGoldbach.FromGRH`）

- `LeanGoldbach/FromGRH.lean`（第 14–22 行）与 `LeanGoldbach/TwoFifthsFromGRH.lean`（第 11–18 行）直接把 `lsernau/grh-lean@72fead102f66`（对应本库 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）中的 `LFunction_eq_zero_re` 传入上述条件定理，从而生成仅含 Lean 标准三公理的 `exceptionCount_bound_69_200_fromGRH` 等 4 条封装声明。
- **严谨信任边界判断**：由于 `lsernau/grh-lean` 属未经同行评审的 AI 辅助超大规模形式化（虽然经 6 个内核检查器复验），下游数学研究与本仓引用**必须将核心可独立审计成果明确界定为「Dirichlet GRH 条件下的 $69/200$ 证明」**，切勿省略 `grh-lean` 依赖而笼统按传统同行评审无条件定理引用。

## 4. 核心证明思路与形式化切入点

1. **三支柱技术路线**：
   - **Farey 弧光滑显式公式**：在 Farey 弧上以特征正交性与实频 Gallagher 引理控制零点和的均方（对接本仓 [`FareySobolevKit`](../../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)）；
   - **格点堆积按秩计数（Lattice-Packing Rank Count）**：借鉴 Alpöge 原始开发中的格点差集堆积与格指数体积比较，控制双线性大值同时出现次数；
   - **带符号 Buchstab 粗糙数比较与 Bessel 不等式**：在 Dirichlet 卷积下用截断对数与 Buchstab 密度估计对有限区域分类作直接/补偿匹配（`CubeRootExceptionalSet.lean` 覆盖低阶 arity $\le 9$、分组层 $10\text{–}24$ 与 `Region25`），经 Bessel 不等式将均方界转化为例外集计数界（对接本仓 [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean) 与 [`RecentGoldbachSieveMomentsKit`](../../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)）。
2. **与单点二元哥猜的距离（`B09`）**：尽管把 GRH 例外集指数由 `0.500` 压至 `0.345` 是重大进展，均方/Bessel 例外集机制本质上无法排除有限甚至稀疏无穷多个例外偶数，距全大偶数二元哥猜（$E(X) = O(1)$）仍隔着 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) 单点屏障。

## 5. 已知勘误、边界局限与排雷警示

- **散文证明私有未公开**：README 明确告知 AI 撰写的散文证明可读性差、目前保持私有（仅限邮件索取），且 README 提及的 `0.343`（$343/1000$，阈值 $1/100$）纸面更强版亦无公开预印本。
- **重型内存与版本差异**：锁定 `leanprover/lean4:v4.35.0`（Mathlib `56a005855ea1`，本仓为 `v4.36.0`），全库 1,026 个 `.lean` 文件（含 4 个保留原许可声明改编自 `TauCetiProject/TauCeti` 的文件），作者实测单线程逐文件检查的单文件峰值常驻内存达 **`18.57 GB`**（`18,571,198,464 bytes`）。
- **版权与零镜像**：Apache-2.0 开源仓；遵循 `CONTRIBUTING.md` 绝不镜像第三方 `.lean` 源码入本仓。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 形式化工具与数学核查（GitHub API `alpha-squared-labs/Lean-Goldbach@a6bda044bbd8` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 独立复算）
- **GitHub API 实测核查记录**：
  - 锁定提交：`a6bda044bbd8c179aca1031c19e93a379beed934`（`2026-12-02T03:52:32Z`，`build: add S3-backed Lean cache support`）；
  - 许可证与工具链：`Apache-2.0`、`leanprover/lean4:v4.35.0`、1,026 个 `.lean` 文件、0 个 `.py` 文件；`lakefile.toml` 锁定 `mathlib@56a005855ea17e0b...` 与 `lsernau/grh-lean@72fead102f66...`（`subDir = "grh"`）；
  - 核心源码直读：直接核对 `README.md`、`LeanGoldbach/FromGRH.lean`、`LeanGoldbach/CubeRootExceptionalSet.lean`（第 199 行确认 `CubeRootCase.saving31Over200.exponent = (69 / 200 : ℝ)`，第 204/209 行确认 `DirichletLZerosOnLine` 显式前提）与 `LeanGoldbach/TwoFifthsFromGRH.lean`。
  - **核查范围声明**：本次核查经 GitHub API 核实了锁定提交、Apache-2.0 许可、`lean-toolchain`、`lakefile.toml` 与上述 4 个顶层文件，并用 Python 独立验算了指数算术与小尺度经验计数 $E_{49/100}(10{,}000)$；**未在本地克隆编译全部 1,026 个 `.lean` 文件，也未获取私有散文证明**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\forall \varepsilon > 0,\ \exists C > 0,\ \forall X \ge 2$ 量词及有序素数对 $G(n)$ 定义精确清晰；
  - `log_and_boundary_terms`: `PASS` — 明确约定 $4 \le n \le X$，避开 $n = 2$ 非表法边界，且证明 $E(X) \le E_{49/100}(X)$ 包含关系；
  - `sign_and_parity`: `PASS` — 仅统计偶数中心且对带符号 Buchstab 补偿做了严格上下界控制；
  - `effectiveness_clarity`: `CAVEAT` — 常数 $C(\varepsilon)$ 为纯存在性非显式（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — 默认目标显式挂 `DirichletLZerosOnLine` 无隐含假设，但 `FromGRH.lean` 依赖未同行评审的 `lsernau/grh-lean`；
  - `scaling_edge_cases`: `PASS` — 二进区段到累计计数转换与 `69/200 = 1/2 - 31/200` / `2/5 = 1/2 - 1/10` 标度一致；
  - `citation_and_errata`: `CAVEAT` — 未同行评审、散文证明未公开、且工具链锁定 `v4.35.0`；
  - `empirical_or_formal_check`: `CAVEAT` — 未在本地编译 1,026 个 Lean 文件；Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - 精确有理指数阶梯：$343/1000\ (0.343) < 69/200\ (0.345 = 1/2 - 31/200) < 2/5\ (0.400 = 1/2 - 1/10) < 1/2\ (0.500) < 7/10\ (0.700) < 18/25\ (0.720) < 879/1000 < 457/500\ (0.914)$；
    - 全体 4,999 个偶数 $4 \le n \le 10{,}000$ 经验核查（带 $C_2$ 严格尾界检验无边界歧义）：$E(10{,}000) = 0$，$E_{4/25}(10{,}000) = 2$（仅 `{4, 6}`），$E_{49/100}(10{,}000) = 12$（仅 `{4, 6, 8, 10, 12, 14, 18, 20, 30, 38, 42, 68}`，在 $68 < n \le 10{,}000$ 上零违例）。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/alpha-squared-labs/Lean-Goldbach/tree/a6bda044bbd8c179aca1031c19e93a379beed934`
- 关联上游 GRH 仓：[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) · 经典例外集对照：[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) · [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)
