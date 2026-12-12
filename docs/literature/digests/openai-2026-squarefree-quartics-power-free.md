# Squarefree values of quartics and power-free values of polynomials (`openai-2026-squarefree-quartics-power-free`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-squarefree-quartics-power-free`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + 紧凑 Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 020（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；预印本 `2026-09-24` `manuscript.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；余项 $o_f(X)$ 常数非有效；本次按约定免做纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）；主密度 $c_f > 0$ 为局部 Euler 乘积，但余项 $o_f(X)$ **非有效**（`constants_effective: false`）
- **关联障碍与模块**：[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`SquarefreeMobiusSieveKit`](../../../lean/GoldbachCircleToolkit/SquarefreeMobiusSieveKit.lean)、[`PolynomialMoebiusKit`](../../../lean/GoldbachCircleToolkit/PolynomialMoebiusKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

多项式取无平方因子（或一般 $k$-次幂自由）值是解析数论与算术几何交界处的经典难题。Erdős (1953) 与 Hooley (1967) 解决了三次多项式无平方因子值与 $d$ 次多项式 $(d-1)$-幂自由值；Browning 将高次情形推进至 $(d-2)$-幂自由值但遗留低次区间 $4 \le d \le 8$，其中最具标志性的门槛正是**四次不可约整多项式的无平方因子值猜想（$d = 4, k = 2$）**。

OpenAI Math Release 家族 020 预印本（2026 年 9 月 24 日）宣称结合数域分解、带自适应辅助素数的行列式方法与显式低次几何，攻克 $4 \le d \le 8$ 的 $(d-2)$-幂自由值正密度渐近公式，从而与 Browning 高次定理拼接覆盖**全部次数 $d \ge 4$**（特别无条件证明四次不可约整多项式无平方因子值具有预期的正 Euler 乘积密度）。尤为突出的是，其配套 Lean 4 形式化目录 `OAI/NumberTheory/PowerFree/` 仅有 **63 个 `.lean` 文件**，是 `openai/math` 中最紧凑、最便于未来人工审读与独立编译复验的项目之一。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/020.md` 与 `cfg_PowerFree` Comparator 配置：

1. **全次数 $d \ge 4$ 不可约整多项式的 $(d-2)$-幂自由值正密度定理**：
   - 设 $f \in \mathbb{Z}[x]$ 为在 $\mathbb{Q}$ 上不可约、次数 $d \ge 4$ 的整系数多项式，令 $k = d - 2$，并假设不存在素数 $k$-次幂 $p^k$ 整除一切 $f(n)$（必要局部无固定因子条件）；
   - 则满足 $f(n)$ 为 $k$-次幂自由的正整数 $n \le X$ 的个数渐近为
     $$c_f X + o_f(X),$$
     其中 $c_f > 0$ 为由局部因子构成的收敛 Euler 乘积；
   - 特别当 $d = 4$（$k = 2$）时，给出全体无固定素数平方因子的不可约整四次多项式的无平方因子值渐近密度。
2. **形式化边界（`lean/docs/020.md` 原文确认）**：
   - 允许 $f(n) < 0$（按绝对值/整环幂自由计数），但**排除 $f(n) = 0$**；
   - **不要求** $f$ 首一（monic）、本原（primitive），亦无系数高度限制。
3. **Comparator 接口与工程规模**：
   - Challenge 模块：`ComparatorChallenges.PowerFreeValues`（`lean/ComparatorChallenges/PowerFreeValues.lean`）；
   - Solution 模块：`OAI.NumberTheory.PowerFree.Main`（目录 `OAI/NumberTheory/PowerFree/` 仅 **63 个 `.lean` 文件**，Lean `v4.34.1`）；
   - 校验定理：`OAI.QuarticPowerFree.allDegrees`；
   - 公理白名单严格为 `["propext", "Quot.sound", "Classical.choice"]`，但 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **证明组合路线（摘要所述）**：在 $4 \le d \le 8$ 区间结合数域理想分解（number-field factorization）、带自适应辅助素数的行列式方法（determinant estimates with adaptive auxiliary primes）与显式低次几何估计，再与高次 Browning 定理衔接覆盖全部 $d \ge 4$。
- **与本仓工具库衔接**：
  - 直接衔接本仓 [`SquarefreeMobiusSieveKit`](../../../lean/GoldbachCircleToolkit/SquarefreeMobiusSieveKit.lean)（无平方因子与 Möbius 筛）和 [`PolynomialMoebiusKit`](../../../lean/GoldbachCircleToolkit/PolynomialMoebiusKit.lean)（多项式值上的 Möbius / 筛法工具）以及 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)；
  - 在多项式算术序列与筛法矩语境下，可与 [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md)、[`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md) 及 [`B12-green-tao-and-moments`](../../route_barriers_2026.json) 互参；同时 63 文件的极紧凑 Lean 体量使其成为后续深入抽查 `openai/math` 形式化风格的高性价比样本。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 未评审预印本与未启用 `nanoda`**：`provenance_tier` 为 `HIGH_RISK_PREPRINT_OR_AI`，`formalization.yaml` 标记 `review: status: unchecked`，`cfg_PowerFree` 设 `enable_nanoda: false`。
2. **余项 $o_f(X)$ 非有效**：尽管主项密度 $c_f > 0$ 为显式收敛局部乘积，误差项 $o_f(X)$ 依赖 $f$ 且未给出显式收敛速度（`constants_effective: false`）。
3. **工具链版本差异与符号约定**：外部 Lean 锁定 `v4.34.1`（早于本仓 `v4.36.0`）；复用声明时须注意允许负值但排除零值 $f(n) = 0$ 的形式化约定。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/020.md` 形式化边界与 Comparator JSON 配置（`cfg_PowerFree`），未通读 `manuscript.pdf` 全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — `lean/docs/020.md` 明确无首一、本原与系数高度限制，覆盖所有 $d \ge 4$ 不可约整多项式，但未人工核对 Lean 声明；
  - `log_and_boundary_terms`: `CAVEAT` — 未审读行列式估计与辅助素数区间截断余项；
  - `sign_and_parity`: `N/A` — 多项式幂自由值筛法与行列式计数，不涉及 Liouville/Möbius 奇偶符号抵消；
  - `effectiveness_clarity`: `CAVEAT` — $c_f$ 为局部乘积，但余项 $o_f(X)$ 非有效（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑；
  - `scaling_edge_cases`: `CAVEAT` — 明确说明允许负值并排除 $f(n) = 0$，未核对 $d \ge 9$ 衔接 Browning 步是否在 Lean 中一并自足证明；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，须每周跟踪更新；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与 63 文件规模，未本地编译亦未做 Python 验算。

## 7. L3 正文与源码获取指引

- 预印本 PDF（`2026-09-24`）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/020.md`（模块 `OAI/NumberTheory/PowerFree/`，63 个 `.lean` 文件）
- 关联条目：[`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md) · [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md)
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
