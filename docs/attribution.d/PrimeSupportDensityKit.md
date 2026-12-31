# PrimeSupportDensityKit

[模块](../../lean/GoldbachCircleToolkit/PrimeSupportDensityKit.lean) · [因子计数示例](../../lean/Examples/PrimeSupportDensityKitDemo.lean) · [小阶素数应用](../../lean/Examples/LowOrderSeriesKitDemo.lean) · [文献核查](../literature/digests/kurlberg-pomerance-2005-multiplicative-orders.md)

由 `@fenglihpj` 贡献，使用 OpenAI GPT-6 和 Codex。Lean 证明为独立实现，按 Apache-2.0 发布。文献索引与独立摘要的原创内容按 MIT 发布。原文版权归原权利人。

Pär Kurlberg、Carl Pomerance，[On the periods of the linear congruential and power generators](https://doi.org/10.4064/aa119-2-2)，Acta Arithmetica 119(2)（2005），149–169。定位按 [arXiv:math/0405120v2](https://arxiv.org/pdf/math/0405120v2#page=5)，第 5–6 页引理 6 式 (3)，2026-12-30 复核。

- `sum_log_cube_le_of_prime_count` 从素数计数假设推出有限集合的对数三次矩上界。独立论证使用完整素数幂和余下因子的有序分解。
- `sqrt_mul_log_cube_le` 给出分割点处的初等实数不等式。
- `card_mul_log_cube_le_of_prime_count` 将两者结合为式 (3) 的有限版本，保留显式的因子倒数和。与 `LowOrderSeriesKit` 合用可取得与截断位置无关的上界。

原文以不同素因子数作归纳。这里的矩估计、分解重排与数值常数均由本次独立给出，没有形式化式 (4) 的中间断言。未复制论文正文或移植第三方代码。模型已核对原文、有限枚举、编译和公理依赖，尚无人工复核。
