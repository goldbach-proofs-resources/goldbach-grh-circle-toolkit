# LowOrderSeriesKit

[模块](../../lean/GoldbachCircleToolkit/LowOrderSeriesKit.lean) · [示例](../../lean/Examples/LowOrderSeriesKitDemo.lean) · [文献核查](../literature/digests/kurlberg-pomerance-2005-multiplicative-orders.md)

由 `@fenglihpj` 贡献，使用 OpenAI GPT-6 和 Codex。Lean 证明独立实现，按 Apache-2.0 发布。文献索引和笔记的原创内容按 MIT 发布。论文版权归原权利人。

Pär Kurlberg、Carl Pomerance，[On the periods of the linear congruential and power generators](https://doi.org/10.4064/aa119-2-2)，Acta Arithmetica 119(2)（2005），149–169。定位按 [arXiv:math/0405120v2](https://arxiv.org/pdf/math/0405120v2#page=5)，第 5–6 页引理 6 和式 (2)。2026-12-29 核对。

- `sum_le_of_order_majorant` 复用 [SmallOrderBoundsKit](../../lean/GoldbachCircleToolkit/SmallOrderBoundsKit.lean) 的 `log_lcm_le_sum_orders`，对每个确切的阶分别应用乘积界。
- `summable_log_weight_of_order_le` 独立推广引理 6 的素数倒数和步骤。允许两两互素的合数，保留任意严格低于门槛指数的对数权重。
- `hasSum_and_hasProd_of_prime_support` 将式 (2) 独立抽象为任意素数集上的收敛定理，用 Mathlib 的有限素数集欧拉乘积逼近。

示例包括引理 6 的小阶素数集、显式素数计数和同一极限的级数与乘积。没有移植第三方源码、复制论文正文或假定文献结论。模型已核对原文、有限样本、编译和公理依赖，尚无人工复核。
