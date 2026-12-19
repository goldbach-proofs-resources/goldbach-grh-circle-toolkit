# PolynomialSectorGrowthKit

[模块](../../lean/GoldbachCircleToolkit/PolynomialSectorGrowthKit.lean) · [调用示例](../../lean/Examples/PolynomialSectorGrowthKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 面向「多项式在格点扇形上诱导双射」这类计数论证的初等工具：

* **增长界。** `abs_eval_le`：若每个坐标绝对值不超过 `M`，则 `|eval x f| ≤ (Σ_s |coeff s|) · M ^ d`；`abs_eval_sub_top_le`：低阶部分 `|f - f_d| ≤ C · M ^ (d-1)`。
* **齐次分解与射线。** `homogeneousComponent_top_ne_zero`（非零多项式的顶次齐次分量非零）、`eval_homogeneous_ray`（`d` 次齐次 `F` 满足 `F(x,y) = x^d · F(1, y/x)`）、`eval_smul_eq_sum` 与 `eval_eq_sum_pow_mul_slice`（沿缩放点按齐次分量展开求值）、`top_homogeneous_nonneg_of_ray`（射线上取非负值 ⟹ 主部非负）。
* **主项分解。** `eval_eq_leading_plus_error`：`f(m,n) = m^d · P_d(n/m) + E`，其中 `|E| ≤ C · ((1+α)m)^(d-1)` 对 `n` 一致。
* **一元切片与零点结构。** `sliceOne f` 把二元多项式的第一个变量设为 `1` 得到一元多项式，配 `sliceOne_eval`、`sliceOne_ne_zero`（齐次非零输入的切片非零）、`sliceOne_roots_finite`（切片根集有限）与 `exists_strip_generic`（在 `[0, α]` 上要么靠近某个根、要么有正下界）。
* **Lipschitz 界。** `exists_lipschitz_on_Icc`：多项式在紧区间上 Lipschitz；`abs_eval_sub_le_of_deriv_bound_on` 给出导数界到差商界的桥接。
* **扇形格点计数、条带计数与注入计数。** `sector`、`rectangle_subset_sector`、`rectangle_card_ge`（矩形 `[R/2,R] × [0, ⌊α(R/2)⌋₊]` 落在扇形内且至少 `αR²/8` 个点）；`strip_subset_Icc` 与 `card_strip_le`（宽度 `2δ` 的条带至多 `2δm+2` 个格点）；`exists_value_ge_card_sub_one` 与 `card_le_of_injOn_nat`（像被单射限制在短区间内的有限集基数界）；`two_le_of_quadratic_le_pow`（二次下界对抗线性函数的幂 ⟹ 指数 `≥ 2`）。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**开放**的 Goldbach 研究台任务时提炼的。本文件与模块**不含**该任务的冻结陈述、题面参数或任何证明内容；模块中的定理都是脱离该任务仍成立的通用数学工具（多项式增长界、齐次分解、一元化归约、零点结构、Lipschitz 界、格点与注入计数）。

**生成声明。** 生成模型：MiniMax-M4（minimax-cn/MiniMax-M4）；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。
