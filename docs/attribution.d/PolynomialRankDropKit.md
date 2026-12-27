# PolynomialRankDropKit

[纯 Mathlib 模块](../../lean/GoldbachCircleToolkit/PolynomialRankDropKit.lean) · [示例](../../lean/Examples/PolynomialRankDropKitDemo.lean) · [文献核查](../literature/digests/chen-ye-2026-partition-rank.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。证明、示例与笔记为独立实现。Lean 文件采用 Apache-2.0，原创文献条目采用文献库 MIT 许可。第三方原文版权归各自权利人。

- Qiyuan Chen 与 Ke Ye，[arXiv:2611.30721v2](https://arxiv.org/pdf/2611.30721v2#page=6)，第 6 页引理 4.1。`pow_dvd_det_of_eval` 和 `sum_rank_drop_le` 保留每个特化点的实际秩损失。示例给出引理中的统一秩上界推论。
- OpenAI，[*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L488-L508)，2026 年 12 月，第 6 页定理 2.1 的子式展开。`pow_dvd_det_of_dvd_sub` 将整除步骤推广到整环间的单射。示例处理清除二进分母后的整数子式。

两篇均按预印本引用。没有假设论文结论，未移植第三方源码。Lean 4.36.0 依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。已由模型核对引文、运行编译、依赖审计和有限样例核查，尚无人工复核。
