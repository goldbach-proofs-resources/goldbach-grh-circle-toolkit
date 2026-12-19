# SectorStripCountKit

[模块](../../lean/GoldbachCircleToolkit/SectorStripCountKit.lean) · [调用示例](../../lean/Examples/SectorStripCountKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 面向「多项式在自然数格点扇形上诱导单射 / 双射」这类计数论证的两族工具，共 47 条声明。

* **原始展开（`strip_raw_*`，8 个阶数）。** 设 `Q = sliceOne (homogeneousComponent d f)` 在 `r` 处有 `j` 重根，`u := n - r * m`，`t := n / m - r`。把 `f(m, n)` 按 `m` 的幂次展开到指定阶，余项统一控制成 `(Σ B_k |u|^k + C₀) * m ^ (d - k)`。

  | 阶数 | 引理 | 额外条件 |
  |---|---|---|
  | `m^(d-1)` | `strip_raw_d1_gen` | `Q = (X - C r) * R`（单根） |
  | `m^(d-2)` 下界 | `strip_raw_d2_gen` | `Q = (X - C r)^2 * R`，`P₁ = (X - C r) * S₁` |
  | `m^(d-2)` 上界 | `strip_raw_d2_upper` | 同上 |
  | `m^(d-2)` 归一化 | `strip_raw_d2` | 同上，加 `φ` 下界 |
  | `m^(d-3)` 下界 | `strip_raw_d3_gen` | 同 `d2` |
  | `m^(d-3)` 下界（`u⁴` 正号） | `strip_raw_d3_gen_pos` | `R = (X - C r)^2 * S₅`，`S₅ ≥ ε` |
  | `m^(d-3)` 下界（`u³` 正号） | `strip_raw_d3_gen_cube` | `R = (X - C r) * S₉`，`S₉ ≥ ε`，`u ≥ 0` |
  | `m^(d-4)` 下界 | `strip_raw_d4_gen` | 同 `d2` |

* **条带计数（`strip_card_le_*`，15 个宽度/条件组合）。** 在扇形 `{z | z.2 ≤ α * z.1}` 上，对 `{z | f(z) ≤ N}` 与一条带 `{z | |z.2 - r * z.1| < w}` 的交给出 `O(N ^ β)` 上界。宽度 `w` 取固定值 `η`、`K m^(1/3)`、`K √m` 或 `δ m`，指数 `β` 从 `1/(d-1)` 到 `3/4`。

  `strip_card_le_d2_far_d4` 与 `strip_card_le_d2_pos_d4` 用几何平均 `min(a, b) ≤ √(a b)` 把 `d = 4` 的外区域计数从朴素的 `O(N)` 降到 `O(N^(3/4))`：`u` 同时满足 `|u| < δ m` 与 `|u| ≤ (2N / (c m^(d-2)))^(1/2)`，两者的几何平均 `≤ δ^(1/2) (2/c)^(1/4) N^(1/4)` 与 `m` 无关。

* **辅助基础设施。** `sectorLe`、`sectorInv`、`sectorInv_spec`、`exists_bound_Icc`、`card_Icc_strip_le`、`card_strip_finset_le`、`strip_mem_bounds`、`sum_Icc_inv_sqrt_le`、`sqrt_add_le`、`sliceOne_top_nonneg`。

* **依赖。** 本模块 `import GoldbachCircleToolkit.PolynomialSectorGrowthKit`，复用其 `sliceOne`、`sliceOne_eval`、`eval_homogeneous_ray` 与 `eval_eq_sum_pow_mul_slice`。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**开放**的 Goldbach 研究台任务时提炼的。本文件与模块**不含**该任务的冻结陈述、题面参数或任何证明内容；模块中的定理都是脱离该任务仍成立的通用数学工具（多项式按 `m` 的幂次展开、条带与扇形的格点计数、紧区间上的多项式界）。

**生成声明。** 生成模型：MiniMax-M4（minimax-cn/MiniMax-M4）；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零错误零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。
