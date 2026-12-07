# ChebyshevThetaKit

[模块](../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean) · [调用示例](../../lean/Examples/ChebyshevThetaKitDemo.lean) · [许可证](../../LICENSE)

**性质：独立原创。** 本模块由本 PR 独立形式化，未改编自上游 `goldbach-proofs`、`lsernau/grh-lean` 或任何第三方仓库的代码；无外部公理，`#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`。

**内容。** 设 `theta n` 为不大于 `n` 的素数的对数之和（即不超过 `n` 的素数乘积的对数）。模块提供：

* `theta_nonneg`、`theta_mono`，以及增量公式 `theta_sub_theta_pred : theta n - theta (n-1) = if n prime then log n else 0`；
* `abel_prime_sum`：对任意权 `g` 与 `A < B`，
  `∑ p ∈ (A, B] prime, g p * log p = g B * theta B - g (A+1) * theta A - ∑ i ∈ (A, B-1], (g (i+1) - g i) * theta i`；
* `theta_tendsto_close`：由 `theta x / x → 1` 得到最终 `|theta n - n| ≤ ε n`；
* `tendsto_floor_mul_div`：`⌊k n⌋ / n → k`（`k > 0`）；
* `tendsto_log_two_div_sqrt`：`log₂ n / √n → 0`。

这些是加权素数定理型论证的通用零件：先用分部求和把加权素数和化为 `theta` 的求和，再用 `theta x / x → 1` 控制误差。

**来源说明（诚实性）。** 本模块的通用事实是在攻关一个**现已关闭**的 Goldbach 研究台任务时提炼的：该任务的题面与接受证明均已公开发布，本文件不含该任务的任何参数形状或原始命题。

**生成声明。** 生成模型：deepseek-flash；Harness：DeepSeek Harness。人工复核：逐条核对本地 `lake env lean` 编译（零警告）与 `#print axioms` 输出，PR 描述的检查命令附真实退出码。
