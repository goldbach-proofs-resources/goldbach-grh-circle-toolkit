# SmallOrderBoundsKit

[模块](../../lean/GoldbachCircleToolkit/SmallOrderBoundsKit.lean) · [示例](../../lean/Examples/SmallOrderBoundsKitDemo.lean) · [文献核查](../literature/digests/kurlberg-pomerance-2005-multiplicative-orders.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。Lean 证明独立实现并按 Apache-2.0 发布。文献索引与笔记中的原创内容按文献库 MIT 许可发布。第三方作品版权归原权利人。

Pär Kurlberg、Carl Pomerance，[On the periods of the linear congruential and power generators](https://doi.org/10.4064/aa119-2-2)，Acta Arithmetica 119(2)（2005），149–169。以下定位按 [arXiv:math/0405120v2](https://arxiv.org/pdf/math/0405120v2#page=4)，2004-05-24。

- `order_index_dvd_lcm` 和 `carmichael_mul_prod_order_dvd` 从第 4–5 页引理 5 的证明独立抽取整除关系，允许各局部模数分别取精确素数幂的任一因数。
- `log_lcm_le_sum_orders` 从第 5 页引理 6 证明的首段提取有限覆盖估计，并保留互异的阶。示例给出仅用素数模阶的下界和两两互素模数的计数界。

仅使用原文的数学思想，没有复制论文正文或移植第三方代码。模型核查了原文、Lean 4.36.0 编译、公理依赖和小模数枚举，尚无人工复核。
