# CoveringSystemKit

[模块](../../lean/GoldbachCircleToolkit/CoveringSystemKit.lean) · [调用示例](../../lean/Examples/CoveringSystemKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 一组同余类 `a i (mod m i)` 若覆盖全体整数，称为覆盖系统。本模块提供这类系统的初等工具（无任何解析输入）：

* `covering_periodic`：覆盖条件以 `lcm m` 为周期，故只需检验一个周期内的剩余类；
* `card_class`：在完整周期 `m * t` 中，模 `m` 的单个剩余类恰好出现 `t` 次；
* `density_ge_one`：覆盖系统满足 `1 ≤ ∑ i, 1 / m i`（在一个周期上作并集界）；
* `sum_range_mul_bij` 与 `counting_decomp`：带余除法给出的 `range (Q' * P) ≃ range Q' × range P` 双射，用于把未覆盖的计数沿周期的因子分解 `Q = p ^ e * Q'` 拆开；
* `dvd_lcm_univ`、`lcm_univ_pos`、`dvd_sub_emod`：基础引理。

这些是 covering-system 论证（Erdős 及其后续工作）的标准初等零件，Mathlib 目前没有任何 covering-system 结果。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**现已关闭/已释放**的 Goldbach 研究台任务时提炼的：该任务的题面与部分证明均已公开发布，本文件不含该任务的任何参数形状或原始命题。

**生成声明。** 生成模型：deepseek-flash；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。
