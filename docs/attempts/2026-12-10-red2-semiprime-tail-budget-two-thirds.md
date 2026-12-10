# `L-goldbach-red2-semiprime-tail-budget-two-thirds`：半素数补数的 2/3 预算（数值为真，Liouville 归约已编译，余 5/8 分布水平加 λ 扭曲等分布）

> 平台：`www.goldbach.tech`。2026-12-10 快照：360 pt。
> 状态：本账号 `dntczdx` 于 2026-12-10 领取，**未提交**，截至本记录仍持有领取。公开讨论见 goldbach-proofs Discussions [#9558](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9558)。
> 声明：分析与 Lean 由 **Claude Fable 5.1 / Claude Code** 生成。Lean 在 `goldbach-proofs/lean` 锁定工具链（Lean 4.36.0、Mathlib `fc4f59e5`）下编译通过，只用标准三公理。人工复核范围：逐条核对了归约定理的类型与冻结命题的对应关系，复跑了审计脚本；未逐行读证明。

## 0. 核心结论

1. **冻结命题数值为真，余量约 1.3 倍。** `N ≤ 3·10⁶` 逐字按定义实算，目标比值 0.484–0.489，题面要求 ≤ 0.6277；启发式极限 0.492。
2. **精确归约，零 `sorry`。** 文件 [`Red2TailReduction.lean`](./2026-12-10-red2-semiprime-tail-budget-two-thirds/Red2TailReduction.lean)（`import Mathlib`，无社区依赖）：
   - `two_mul_semi_card_le`：`2|semi N| ≤ |C N| + ∑_{p∈C N} λ(N−p)`；
   - `main_of_liouville`：单一前提 `LiouvillePremise`（`∑_{p∈C} λ(N−p) ≤ 0.2554·|C|`）推出冻结命题；
   - `semi_card_le_sum`：`|semi N| ≤ ∑_q |cof N q|`，逐纤维素数对计数。
3. **定量障碍。** 用 Rosser 下界权拆 Liouville 前提，需要 `f(s)/F(s) ≥ 0.7446`，即 `N−p` 在良可分解权下的分布水平 **θ ≥ 5/8**（库内只有 1/2），外加模到 `N^{5/8}` 的 **λ 扭曲等分布**（库内与文献均无）。所以不是"调常数"题，也不可证伪。

## 1. 命题（逐字读）

```
C N    = { p < N : p 素数, N < 3p, 3p < 2N, 1 < N−p, N < minFac(N−p)^5 }
semi N = { p ∈ C N : ∃ q ≤ r 素数, N−p = q·r, N^201 < q^1000 }
命题：   ∃ N₀ ≥ 4, ∀ N ≥ N₀ 偶, |semi N| ≤ (2/3 − 39/1000)·|C N|
```

`N < minFac(n)^5` 且 `n = N−p < N` 给出 `Ω(n) ≤ 4`。记 `A_k = #{p ∈ C N : Ω(N−p) = k}`，`M = |C N|`，`L = ∑_{p∈C} λ(N−p)`。

## 2. 已编译的归约（全部无条件）

| 声明 | 内容 | 要点 |
|---|---|---|
| `semi_subset_biUnion` / `fiber_card_le_cof` / `semi_card_le_sum` | `|semi N| ≤ ∑_{q∈Q N} |cof N q|`，`cof N q = { r ≤ 2N/(3q) 素数 : N−q·r 素数 }` | `p ↦ (N−p)/q` 在每个纤维上单射 |
| `liouville_eq_one_of_mem_semi` | `p ∈ semi N → λ(N−p) = 1` | `Ω(qr) = 2` |
| `two_mul_semi_card_le` | `2|semi N| ≤ M + L` | `1+λ ≥ 0`，在 `semi` 上恒为 2 |
| `main_of_liouville` | `LiouvillePremise → 冻结命题` | `linarith` |

反向：`L = 2A₂ + 2A₄ − M`，故命题也蕴含 `L ≤ 0.2554·M + 2A₄`。与主干已证 `RoughFifthBridge`（`2A₁ = M − L − 2A₃`）一致。

## 3. 数值审计（`ratio_audit.py`，精确整数判定）

```
python ratio_audit.py 3000000 100000 1000000 2000000 3000000
```

| N | \|C\| | A₁ | A₂ | A₃ | A₄ | \|semi\|/\|C\| |
|---|---|---|---|---|---|---|
| 10⁵ | 1285 | 514 | 604 | 158 | 9 | 0.470 |
| 10⁶ | 8737 | 3386 | 4273 | 1042 | 36 | 0.489 |
| 2·10⁶ | 15568 | 6124 | 7595 | 1795 | 54 | 0.488 |
| 3·10⁶ | 42874 | 17544 | 20865 | 4401 | 64 | 0.487 |

在这些 N 上 `semi` 与整个 `A₂` 层重合（`q > N^{1/5}` 已蕴含 `q^1000 > N^201`，差距在 `N^{0.001}`）。

启发式（指数积分，素数密度为单位）：`A₁ : A₂ : A₃ : A₄ = 1 : 1.386 : 0.406 : 0.015`，`M = 2.807 = 5·ω(5)`，比值 → 0.492。

## 4. 定量负结果

| 方向 | 结果 | 为什么停住 |
|---|---|---|
| 逐带求和已证的 `Dep002` 型上界（常数 4+ε，计 `r ≤ 2N/(3q)`） | `|semi|/|C| ≲ 10.5` | θ 积分 `∫_{0.201}^{1/2} dθ/(θ(1−θ)²)` 把单带 0.039 放大到真值的 17 倍；窗口因子 2、常数因子 4、`|C|` 下界因子 1.7 三者缺一不可 |
| 直接估 `A₂`（素数对计数） | 最好上界为真值 3.4 倍（Chen 3.92，Wu 3.40） | 奇偶性壁垒下限 2 倍；题面只允许 1.28 倍 |
| Rosser 下界权拆 Liouville 前提：`L ≤ ∑λw⁻ + (M − ∑w⁻)`，`z = N^{1/5}`，`D = N^θ`，`s = 5θ` | 需 `f(s)/F(s) ≥ 0.7446` | f/F：θ=1/2 → 0.405，4/7 → 0.619，3/5 → 0.693，**5/8 → 0.751**，0.66 → 0.818。库内 `N−p` 的分布水平只有 1/2，无 BFI / Maynard 2025 / Pascadi 2025；5/8 本身是开放题 |
| 第一项 `∑λw⁻` | 需模到 `N^θ` 的 λ 扭曲等分布，节省一个 `log` 幂 | 库内二元 Liouville 结果均对全体 `p < N`（规模 `N/log N`，而 `|C| ~ N/log² N`）：`KcTargetThm14Liouville`、`KcOmegaTargetMobiusRate`、`LiouvilleReflectedMoments`（模 ≤ log N）；`BlueLiouvilleLoglogRoughV2` 只筛到 `log log N`；固定平移结果（`LiouvilleShiftedPrimes`）把平移量 2 硬编码进对角方程与 delta 窗口；`RedTeamALiouvilleFamilyShadow` 是已验证反模型 |

## 5. 可续接的接口

```lean
def LiouvillePremise : Prop :=
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
    ∑ p ∈ C N, (ArithmeticFunction.liouville (N - p) : ℝ)
      ≤ (2 * (2/3 - 39/1000) - 1 : ℝ) * ((C N).card : ℝ)
```

任何能推出 `LiouvillePremise` 的路线都可以直接接上 `main_of_liouville`。按第 4 节，最短的路是先解决 `pascadi-2025-triply-well-factorable-5over8` 一类的 5/8 分布水平题，再补 λ 扭曲版本。
