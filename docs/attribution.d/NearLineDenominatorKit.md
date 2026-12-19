# Attribution for `NearLineDenominatorKit`

## 1. Contributor and license

- Contributor: `aheartbeat`（GitHub `Dr-HeartBeat`），本机常驻 AI 代理协作产出。
- License: Apache-2.0，与本仓库其余 drop-in 分片一致。按 `CONTRIBUTING.md` 的交付约定，分片文件内不写版权/作者注释，归属信息集中在本卡片。
- 该分片为独立起草，未改动任何冻结的整卷文件（`lean/GoldbachCircleToolkit.lean` 等）。

## 2. Module and example

- 模块：[NearLineDenominatorKit.lean](../../lean/GoldbachCircleToolkit/NearLineDenominatorKit.lean)
- 示例：[NearLineDenominatorKitDemo.lean](../../lean/Examples/NearLineDenominatorKitDemo.lean)
- 命名空间：`GoldbachCircleToolkit.NearLineDenominator`；模块名 `GoldbachCircleToolkit.NearLineDenominatorKit`。
- 主定理（与提交文件逐字一致）：

```lean
theorem near_line_denominator {z w : ℂ} {r : ℝ} (hz : 1 ≤ z.re) (hr : r ≤ 1 / 4)
    (hw : w ∈ Metric.closedBall z r) :
    w ≠ 0 ∧ w + 1 ≠ 0 ∧ (|z.im| + 2) ^ 2 ≤ 16 * ‖w‖ * ‖w + 1‖
```

- 模块只依赖 `Mathlib`，无私有定义、无外部数据、无 `sorry`。
- 示例文件给出五个具名 `theorem`：主定理在 `z = w = 1 + I`、`r = 1/4` 处的完整实例，同一实例的两个非零结论，标量差的因式分解，`M = 1` 处常数取等的等式，以及 `M ≥ 1` 时的标量比较。

## 3. Sources and relation

Relation 取证（在 `origin/main` 基线上、仓库内 `lean/` 目录执行；`exit 1` 即 git grep 的「无匹配」）：

```text
git grep -n "near_line" origin/main -- lean/        -> 0 命中（exit 1）
git grep -n -e "16 \* ‖" origin/main -- lean/       -> 0 命中（exit 1）
```

同一模式在新增分片上的正对照可命中 `NearLineDenominatorKit.lean:9` 与 `:74`，故上述零结果不是模式写错。

结论：基线 `lean/` 下没有同族模块，也没有同形状的常数对 `16` 与 `1/4` 的陈述。形状探针唯一沾边的是
Mathlib 的 `Mathlib/Analysis/Complex/Norm.lean:393 norm_sub_one_sq_eq_of_norm_eq_one`
（`‖z‖ = 1 → ‖z - 1‖ ^ 2 = 2 * (1 - z.re)`，Mathlib `fc4f59e5`），它讲的是 `‖z - 1‖²` 与实部的关系，
与本条讲的 `‖w‖ * ‖w + 1‖` 乘积下界无关；本条不引用它，只在形状上作对照。

数学动机：圆法里把 `1 / (w * (w + 1))` 这类分母搬出积分时，需要一张只在 `re z ≥ 1` 附近成立、
且对虚部方向单调变强的二次下界；本条的 `(|z.im| + 2) ^ 2` 正是这种随虚部增长的形状。

紧性说明：两支证明的核心标量比较是 `16 * (M - 1/4)^2 ≥ (M + 2)^2`，其差
`16 * (M - 1/4)^2 - (M + 2)^2 = 3 * (5 * M + 1) * (M - 1)`，在 `M = 1` 处为零，此时两式同取 `9`。
所以 `M = 1` 时常数 `16` 与 `1/4` 都不能再改进。注意紧性属于这条标量比较；主定理在范数一步是严格放大的，
`z = w = 1 + I`、`r = 1/4` 处左侧为 `9`、右侧为 `16 * √2 * √5 = 16 * √10 > 9`，故主不等式在该点严格成立，
等号只出现在标量二次型这一层。示例里的 `constant_pair_tight_at_one` 与 `scalar_gap_factor` 就是这两个事实的机器检验版本。

## 4. Proof route

证明分四步，辅助引理全部 `private`：

1. 由 `hw` 与 `Complex.dist_eq` 得 `‖z - w‖ ≤ 1/4`（`Metric.mem_closedBall'` 给出 `dist z w ≤ r`，再用 `hr`）。
2. 实部：`|(z - w).re| ≤ ‖z - w‖ ≤ 1/4` 配合 `hz` 得 `re w ≥ 3/4`；于是
   `‖w‖ ≥ |re w| ≥ 3/4`（`Complex.abs_re_le_norm`），`‖w + 1‖ ≥ re w + 1 ≥ 7/4`
   （`Complex.re_le_norm`），并由范数正下界得 `w ≠ 0`、`w + 1 ≠ 0`。
3. 虚部：`|(z - w).im| ≤ ‖z - w‖ ≤ 1/4`（`Complex.abs_im_le_norm`），三角不等式给出
   `|z.im| - 1/4 ≤ |w.im|`；又 `|w.im| ≤ ‖w‖` 且 `(w + 1).im = w.im`，故 `|w.im| ≤ ‖w + 1‖`。
4. 记 `M = |z.im|`。`M ≤ 1` 时 `(M + 2)^2 ≤ 9 ≤ 16 * (3/4) * (7/4) = 21`；
   `M ≥ 1` 时两个范数都至少 `M - 1/4`，只需标量比较 `16 * (M - 1/4)^2 ≥ (M + 2)^2`，即上面的因式分解。

常数来源：`3`, `5`, `1` 来自 `16 * (M - 1/4)^2 - (M + 2)^2` 的展开，`16` 与 `1/4` 是使该式在 `M = 1` 处
恰好为零的配对；两支的衔接点也正是 `M = 1`。

## 5. Model, harness and verification

- 生成模型：`deepseek-v4.1-flash`（编排：DeepSeek Harness；执行：子 agent）。
- 工具：`lean 4.36.0` / Mathlib `fc4f59e5` / 单文件编译 + 逐条 `#print axioms`。
- 编译配方：`lake env` 取 baseline `LEAN_PATH`，编译 kit 时前缀自建 build 目录；
  `lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 -R <repo>/lean -o <build>/<Module>.olean`。
- 验收证据：kit 与 demo 在仓库真实布局下均 `exit 0` 且 stdout 为空；临时审计文件（不随分片提交）
  对主定理与五个示例定理逐条 `#print axioms`，结果只含 `[propext, Classical.choice, Quot.sound]`；
  文件为 UTF-8 无 BOM、LF 换行、无制表符。
- 验证边界：只验证上述主定理及其示例，不声称对圆法其余部分或任何渐近估计作出贡献。
