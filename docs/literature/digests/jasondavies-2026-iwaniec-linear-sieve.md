# iwaniec-linear-sieve: Lean 4 formalisation of Iwaniec's linear sieve (1971) and Jacobsthal's problem (1978) (`jasondavies-2026-iwaniec-linear-sieve`)

## 1. 元信息与适用定位

- **规范 ID**：`jasondavies-2026-iwaniec-linear-sieve`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Jason Davies，[`jasondavies/iwaniec-linear-sieve`](https://github.com/jasondavies/iwaniec-linear-sieve)（Apache-2.0，Lean `v4.35.0`，83 个 `.lean` 文件 + 1 个 `.py` 文件，锁定提交 `84dfeff69393f31bbdcd126531f0ad8976069dad`，2026-10-22；Palomar Registry `PALOMAR-2026-10-22-000021` v1 对应提交 `c8d0154`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（高规格 Lean 4 线性筛与 Jacobsthal 问题完整形式化，库与 `Solution.lean` 零 `sorry`、仅标准三公理，且捕获并修复了原发表论文 `[I71, Lemma 5]` 与 `[I78, Lemma 1]` 两处真实印刷错误；我们的 Python 延迟微分方程与 Simpson 积分独立证伪了 `[I71, Lemma 5]` 原印公式；注意事项为锁定 `v4.35.0` + Lean module 系统、Palomar 注册覆盖较早提交 `c8d0154`、常数非显式，且本次核查未本地编译 83 个文件）
- **核心假设**：无条件（`unconditional`）；渐近常数**非显式**（`constants_effective: false`，存在性量词 $\exists C$）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json) · [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`DisjointBuchstabClosureKit`](../../../lean/GoldbachCircleToolkit/DisjointBuchstabClosureKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)

## 2. 核心问题与一页导读

`jasondavies/iwaniec-linear-sieve` 在 Lean 4.35.0 + Mathlib 中完整形式化了 Henryk Iwaniec 的两篇筛法经典论文：
1. **`[I71]`** H. Iwaniec, *On the error term in the linear sieve*, *Acta Arith.* **19** (1971), 1–30（`DOI: 10.4064/aa-19-1-1-30`）：筛限（sifting limit）处的 Rosser–Iwaniec 线性筛，主项余项达 $O(1/\log y)$（Thm 4）、支集规模 $O(y/\log^2 y)$（Thm 5），以及全套筛函数 $f, F, \mathfrak{M}, \mathfrak{W}$、Buchstab 函数 $\omega(\infty) = e^{-\gamma}$ 与 Dickman $\varrho$ 渐近；
2. **`[I78]`** H. Iwaniec, *On the problem of Jacobsthal*, *Demonstratio Math.* **11** (1978), 225–231（`DOI: 10.1515/dema-1978-0121`）：移位筛（Lemma 1）与 Jacobsthal 问题上界——若 $m$ 个连续整数每个都能被给定的 $r \ge 2$ 个素数之一整除，则 $m \le C(r\log r)^2$（`iwaniecBound`）。

为满足筛限处素数和相对误差 $o(1/\log x)$ 的要求，仓库以模块前缀 `IwaniecLinearSieveVendor` 局部内嵌了来自 [`kontorovich-tao-2024-pnt-plus`](./kontorovich-tao-2024-pnt-plus.md)（`PrimeNumberTheoremAnd`）的 14 文件 `StrongPNT` 闭包（含 de la Vallée Poussin 素数定理与 Mertens 第三定理常数 $e^{-\gamma}$）。

## 3. Lean 已证核心与形式化捕获的发表论文勘误

### ✅ 核心形式化定理（库与 `Solution.lean` 零 `sorry`，仅 `propext` / `Classical.choice` / `Quot.sound`）

- **`Challenge.lean` 与 `Solution.lean` 架构**：按 Palomar Registry 规范，`Challenge.lean` 故意保留 8 处 `sorry` 作为仅依赖 Mathlib 的声明面（由 Comparator 校验常量同源性），真正证明全部在 `Solution.lean` 与 `IwaniecLinearSieve/*` 中零 `sorry` 完成：
  - `iwaniecBound` / `iwaniec_corollary`（`[I78, Corollary]`）：$m \le C(r\log r)^2$；
  - `iwaniec_theorem`（`[I78, Theorem]`）：长 $\ge c \prod (1 - 1/q_i)^{-1} r^2 \log r$ 的区间至少含 $r^2$ 个与 $\prod q_i$ 互素的整数；
  - `theorem1_full`、`corollary_upper`、`corollary_lower`、`theorem2`（$C_0(r) \ll r^2 \log^2 r$）、`theorem3_fst`、`theorem3_snd`（`[I71]` 全部主定理，且把原假设 `(*)` 削弱为仅对无平方因子 $d$ 成立）。

### 🔍 形式化发现的两处原发表论文真实勘误（均已独立复验！）

1. **`[I71, Lemma 5]` 区间 $[3, 5]$ 上的 $F(s)$ 印刷符号错误**：
   - 原文 `[I71, Lemma 5]` 印刷为 $F_{\mathrm{printed}}(s) = s - 6 + 2e^\gamma\!\left(1 - \int_1^{s-2}\frac{\log t}{t+1}\, dt\right)$；
   - 正确公式（`Challenge.lean:160–161` 证毕）实为
     $$F_{\mathrm{correct}}(s) = 2e^\gamma\!\left(1 + \int_1^{s-2}\frac{\log t}{t+1}\, dt\right) - s.$$
   - **独立微积分与数值证伪**：两式虽在 $s = 3$ 处重合于 $2e^\gamma - 3 \approx 0.56214484$，但在 $(3, 5)$ 上线性筛函数 $F(s) = \sum_{i \ge 1} g_{2i+1}(s)$ 必须满足延迟微分方程 $F'(s) = -\frac{f(s-1)}{s-1} < 0$（其中 $f(u) = u - 2e^\gamma \log(u-1)$），故 $F(s)$ 严格单调递减；而原印公式求导得 $F_{\mathrm{printed}}'(s) = +\frac{f(s-1)}{s-1} > 0$，**导数恰恰完全反号**，导致 $F_{\mathrm{printed}}(s)$ 在 $[3, 5]$ 上错误递增至 `1.11558762`（真值递减至 `0.00870205`）！
2. **`[I78, Lemma 1]` 上下界条件不等号颠倒**：原文把上界 `(3)` 的条件 `(+) σ_m ≤ Σ μ(n)` 与下界 `(4)` 的条件 `(-) σ_m ≥ Σ μ(n)` 印反；下界及 Rosser 权应用实际需要 `σ_m ≤ Σ_{n|m} μ(n)`。此外，`BLUEPRINT.md` 还补齐了 `[I71, Lemma 10]` 单调性缺口、`Corollary 3` 及 `Theorem 4` 归纳松弛阶 $(\log L)^2/L^2$ 修正，并在 `[I78, §3]` 中以添加 $N_0 r$ 个大素数的技巧补全了小 $r$ 情形。

## 4. 核心证明思路与形式化切入点

1. **直接证明 $\mathfrak{M}(s)$ 渐近并反推 Dickman 函数**：不同于 `[I71]` 借华罗庚专著引用 Dickman $\varrho$ 渐近，本仓库直接在延迟方程上以显式上下解 $\exp(-\Phi_1), \exp(-\Phi_{-5})$ 证出 `bigM_asymp`，再反推 de Bruijn 的 `dickman_asymp`，大幅减少了外部文献依赖。
2. **与本仓 Buchstab / 筛法模块对接**：本仓库完整落地了延迟微分方程 Picard 迭代（`Delay.sol`）与 Buchstab $\omega(\infty) = e^{-\gamma}$，与本仓 [`BuchstabLevelKit`](../../../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean)、[`DisjointBuchstabClosureKit`](../../../lean/GoldbachCircleToolkit/DisjointBuchstabClosureKit.lean) 及筛法专著 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)、[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) 高度互补。

## 5. 已知勘误、边界局限与排雷警示

- **版本差与 Lean module 系统约束**：锁定 `leanprover/lean4:v4.35.0`（本仓 `v4.36.0`）且启用 Lean module system；内置的 `IwaniecLinearSieveVendor` 保留了 `PrimeNumberTheoremAnd` 原声明名，同一 `.lean` 文件不可同时导入两份库。
- **Palomar 登记提交滞后**：`PALOMAR-2026-10-22-000021` v1 登记于 `c8d01549d2ae...`，当前 HEAD `84dfeff69393...` 在此之后更新了 README 注册记录。
- **存在性非显式常数**：所有顶层界中的常数 $C, c_0, e_1$ 均为存在性非显式常数。
- **版权与零镜像**：Apache-2.0 开源仓；遵循 `CONTRIBUTING.md` 绝不镜像第三方 `.lean` 源码。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 形式化工具与数学核查（GitHub API `jasondavies/iwaniec-linear-sieve@84dfeff69393` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 独立证伪 `[I71, Lemma 5]` 与 Jacobsthal 复算）
- **GitHub API 实测核查记录**：
  - 锁定提交：`84dfeff69393f31bbdcd126531f0ad8976069dad`（`2026-10-22T10:41:01Z`，`Record the Palomar registration in the README`）；
  - 许可证与工具链：`Apache-2.0`、`leanprover/lean4:v4.35.0`、83 个 `.lean` 文件 + 1 个 `.py` 文件 + 3 个 `.md` 文件；
  - 源码直读：审读 `README.md`、`lakefile.toml`、`Challenge.lean`、`IwaniecLinearSieve.lean` 与 `IwaniecLinearSieve/Jacobsthal/Theorem.lean`（确认 `iwaniec_theorem`、`iwaniec_corollary` 零 `sorry` 及小 $r$ 素数扩充引理 `exists_superset_card_eq_gt` / `prod_superset_ge`）。
  - **核查范围声明**：本次核查经 GitHub API 核实了锁定提交与上述核心文件，并用 Python 独立证伪 `[I71, Lemma 5]` 印刷公式、核验延迟微分方程导数及复算 `[I78]` 小 $r$ Jacobsthal 函数值；**未在本地克隆编译 83 个 `.lean` 文件或本地重跑 `lake comparator`**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 多重集 `Multiset ℤ` 建模、`k >= 1` vs `k = 0` 精确区分、无平方因子削弱假设 `(*)` 严谨；
  - `log_and_boundary_terms`: `PASS` — 补全 $1 \le s < 3$ 时的修正项 $(3 - s)^+$ 与 $z \le y^{1/\xi(y)}$ 小 $z$ 情形；
  - `sign_and_parity`: `PASS` — 准确捕获并修复 `[I71, Lemma 5]` 与 `[I78, Lemma 1]` 两处符号/不等号反号勘误；
  - `effectiveness_clarity`: `CAVEAT` — 主定理常数 $C, c_0, e_1$ 为存在性非显式；
  - `circularity_hidden_assumptions`: `PASS` — `IwaniecLinearSieve.Jacobsthal` 最小化导入链，仅依赖标准三公理；
  - `scaling_edge_cases`: `PASS` — 小 $r$ 情形通过扩充大素数严格消除 `z` 过小边界；
  - `citation_and_errata`: `CAVEAT` — 非同行评审库、锁定 `v4.35.0`，且 Palomar v1 登记提交早于 README HEAD；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 83 个 Lean 文件；Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - `[I71, Lemma 5]` 勘误证伪（$M = 2000$ 复化 Simpson 积分，$2e^\gamma - 3 = 0.56214484$）：
      - $s = 3.0$: $F_{\mathrm{correct}} = 0.56214484$，$F_{\mathrm{printed}} = 0.56214484$（端点重合）；
      - $s = 3.5$: $F_{\mathrm{correct}} = 0.22817745$，$F_{\mathrm{printed}} = 0.89611222$；
      - $s = 4.0$: $F_{\mathrm{correct}} = 0.08656621$，$F_{\mathrm{printed}} = 1.03772346$；
      - $s = 4.5$: $F_{\mathrm{correct}} = 0.02914707$，$F_{\mathrm{printed}} = 1.09514260$；
      - $s = 5.0$: $F_{\mathrm{correct}} = 0.00870205$（严格递减 $> 0$），$F_{\mathrm{printed}} = 1.11558762$（错误递增！）；
    - 延迟微分方程中心差分导数校验（$s \in \{3.5, 4.0, 4.5\}$）：$F_{\mathrm{correct}}'(s) = -f(s-1)/(s-1) < 0$（误差 $< 10^{-9}$），而 $F_{\mathrm{printed}}'(s) = +f(s-1)/(s-1) > 0$（精确反号）；
    - `[I78]` Jacobsthal 连续可被前 $r$ 个素数整除的最大游程 $m = j(P_r) - 1$：$r = 2 \to m = 3$（比值 `1.5610`）、$r = 3 \to m = 5$（`0.4603`）、$r = 4 \to m = 9$（`0.2927`）、$r = 5 \to m = 13$（`0.2007`）、$r = 6 \to m = 21$（`0.1817`）。

## 7. L3 正文与源码获取指引

- 锁定提交浏览：`https://github.com/jasondavies/iwaniec-linear-sieve/tree/84dfeff69393f31bbdcd126531f0ad8976069dad`
- Palomar Registry 登记页：`https://palomar-registry.org/entry?id=PALOMAR-2026-10-22-000021&version=1`
- 关联文献与依赖仓：[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) · [`kontorovich-tao-2024-pnt-plus`](./kontorovich-tao-2024-pnt-plus.md)
