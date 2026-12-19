# selberg-sieve4: A formalisation of the Selberg sieve in Lean 4 (`amellendijk-2024-selberg-sieve4`)

## 1. 元信息与适用定位

- **规范 ID**：`amellendijk-2024-selberg-sieve4`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Arend Mellendijk，[`amellendijk/selberg-sieve4`](https://github.com/amellendijk/selberg-sieve4)（Apache-2.0，Lean `v4.7.0-rc2`，20 个 `.lean` 文件，锁定提交 `64530a38a1e7e32357e1be8462dbfce5e445919a`，2024-05-27）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（精简清晰的教学级 Selberg 筛 Lean 4 形式化，`MainResults.lean` 与 `BrunTitchmarsh.lean` 零 `sorry` 且 Python 独立验证显式 Brun–Titchmarsh 不等式；实测捕获 `TwinPrime.lean:34` 含未完成 `sorry` 与一维密度误置，且锁定过时工具链 `v4.7.0-rc2`，不建议直接跨版本接入本仓）
- **核心假设**：无条件（`unconditional`）；显式常数（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json) · [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`SelbergApp`](../../../lean/GoldbachCircleToolkit/SelbergApp.lean)、[`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)

## 2. 核心问题与一页导读

`amellendijk/selberg-sieve4` 是从 Lean 3 仓库 `FLDutchmann/selberg-sieve` 移植而来的早期 Lean 4 Selberg 筛法形式化（仅 20 个 `.lean` 文件），参考 Heath-Brown 讲义（`arXiv:math/0209360`）建立了抽象 `SelbergSieve` 结构及其基本定理，进而用不到 300 行代码推出 Chebyshev 阶素数计数上界 $\pi(x) \ll x/\log x$ 与显式 Brun–Titchmarsh 型区间素数上界。对于学习如何用 Mathlib `ArithmeticFunction` 与乘性策略编写经典筛法极具教学价值；但在工程复用层面，它停留在 2024 年 5 月的 Lean `v4.7.0-rc2`，且孪生素数应用文件未完工。

## 3. Lean 已证核心与未完成目标区分总表

### ✅ 经源码直读确认无 `sorry` 的已证定理（`SelbergSieve/MainResults.lean` & `BrunTitchmarsh.lean`）

1. **Selberg 筛基本定理**（`fundamental_theorem_simple`，`MainResults.lean:17–21`）：对任意 `s : SelbergSieve`，
   $$s.\text{siftedSum} \le \frac{s.\text{totalMass}}{s.\text{selbergBoundingSum}} + \sum_{\substack{d \mid s.\text{prodPrimes} \\ d \le s.\text{level}}} 3^{\omega(d)} |s.\text{rem}(d)|.$$
2. **Chebyshev 素数计数上界**（`primeCounting_isBigO_atTop` 与 `primeCounting_le_mul`，`MainResults.lean:23–27`）：$\pi(N) = O(N/\log N)$。
3. **显式 Brun–Titchmarsh 区间上界**（`primesBetween_le`，`MainResults.lean:29–33` 及 `BrunTitchmarsh.lean:267–276`）：对任意实数 $x > 0, y > 0, z > 1$，
   $$\#\{p\ \text{prime} : x \le p \le x + y\} \le \frac{2y}{\log z} + 6z(1 + \log z)^3.$$

### ⚠️ 实测捕获的未完成模块（`SelbergSieve/Applications/TwinPrime.lean`）

- 直接检视 `SelbergSieve/Applications/TwinPrime.lean` 发现两处未完工证据：
  1. 第 34 行含硬 `sorry`：`nu_pos_of_prime := fun p hp _ => sorry`；
  2. 第 32 行密度函数仍误置为一维素数密度 `nu := (ζ : ArithmeticFunction ℝ).pdiv .id`（即 $\nu(p) = 1/p$），而非筛 $n(n+2)$ 所需的二维孪生素数密度（奇素数 $2/p$、$p=2$ 取 $1/2$）。README 末尾列出的 Brun 孪生素数上界 $\pi_2(x) \ll x/(\log x)^2$ 与倒数收敛均尚未证明。

## 4. 与本仓 `v4.36.0` Selberg 筛模块的工程对照

| 功能需求 | `amellendijk/selberg-sieve4` (`v4.7.0-rc2`) | 本仓纯 Mathlib 模块 (`v4.36.0`) |
| :--- | :--- | :--- |
| 抽象 Selberg 二次型与最优权 | `SelbergSieve/Selberg.lean`（旧版 Mathlib） | [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) + [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) |
| 无平方轮模与移位筛应用 | 无轮模/移位二幂桥 | [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) + [`SelbergApp`](../../../lean/GoldbachCircleToolkit/SelbergApp.lean) |
| 孪生素数二维上界 | ❌ `TwinPrime.lean:34` 有 `sorry` 且未证毕 | ✅ [`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean) 已在 `v4.36.0` 完备落地 |

因此本仓下游开发应直接调用本仓自研模块，而将 `amellendijk/selberg-sieve4` 定位为历史参考与教学对照。

## 5. 已知勘误、边界局限与排雷警示

- **切勿当作已证 Brun 孪生素数库引用**：仓库 `TwinPrime.lean:34` 含 `sorry` 且 Brun 定理未证。
- **工具链严重过时（`v4.7.0-rc2`）**：自 2024-05-27 起停更，与本仓 `v4.36.0` 相差 29 个 Lean/Mathlib 版本，不经全面重写无法编译通过。
- **版权与零镜像**：Apache-2.0 开源仓；遵循 `CONTRIBUTING.md` 绝不镜像第三方 `.lean` 源码。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 形式化工具与数学核查（GitHub API `amellendijk/selberg-sieve4@64530a38a1e7` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 独立复算）
- **GitHub API 实测核查记录**：
  - 锁定提交：`64530a38a1e7e32357e1be8462dbfce5e445919a`（`2024-05-27T01:02:23Z`，`readme changes`）；
  - 许可证与工具链：`Apache-2.0`、`leanprover/lean4:v4.7.0-rc2`、20 个 `.lean` 文件；
  - 源码直读：逐行审读 `README.md`、`SelbergSieve/MainResults.lean`、`SelbergSieve/Applications/BrunTitchmarsh.lean`（确认零 `sorry` 且末尾自带 `#print axioms primesBetween_le`）及 `SelbergSieve/Applications/TwinPrime.lean`（实锤捕获第 34 行 `sorry` 与第 32 行 `1/p` 密度未改）。
  - **核查范围声明**：本次核查经 GitHub API 审读了上述关键文件，并用 Python 独立验证了 `primesBetween_le` 与 Selberg 界和下界；**未在本地安装旧版 Lean `v4.7.0-rc2` 复跑完整编译**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — `primesBetween_le` 对 $x > 0, y > 0, z > 1$ 量词明确，闭区间 `[⌈x⌉, ⌊x+y⌋]` 基数转换严谨；
  - `log_and_boundary_terms`: `PASS` — `BrunTitchmarsh.lean` 对取整误差 $|R_d| \le 5$ 及 $z \le z(1+\log z)^3$ 处理严密；
  - `sign_and_parity`: `PASS` — Selberg 筛仅提供上界（与 `B01` 奇偶性兼容）；
  - `effectiveness_clarity`: `PASS` — `primesBetween_le` 全部常数（`2`, `6`）显式有效；
  - `circularity_hidden_assumptions`: `PASS` — `MainResults.lean` 与 `BrunTitchmarsh.lean` 仅依赖 Mathlib 无额外公理；
  - `scaling_edge_cases`: `PASS` — 要求 `1 < z` 避免 $\log z = 0$ 除零；
  - `citation_and_errata`: `CAVEAT` — 非同行评审库、锁定 `v4.7.0-rc2` 且 `TwinPrime.lean:34` 含未完成 `sorry`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 `v4.7.0-rc2`；Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - `primesBetween_le` 6 组显式网格均严格成立：例如 $[10{,}000, 60{,}000]$ 实有 `4,828` 个素数，严格小于 RHS `61,117.36` ($z=50$)、`127,376.44` ($z=100$)、`318,689.96` ($z=200$)；$[1{,}000, 11{,}000]$ 实有 `1,167` 个素数，严格小于 `10,847.18` ($z=10$)、`17,477.06` ($z=25$)、`40,667.59` ($z=50$)；
    - Selberg 界和下界核查（$P = 210, y = 49$）：$S = \frac{41}{12} \approx 3.416667 > H_7 = \frac{363}{140} \approx 2.592857$。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/amellendijk/selberg-sieve4/tree/64530a38a1e7e32357e1be8462dbfce5e445919a`
- 现代线性筛进阶对照：[`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) · 本仓 `v4.36.0` 模块：[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) · [`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)
