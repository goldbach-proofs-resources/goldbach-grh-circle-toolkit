# FrobeniusApproximationKit

[模块](../../lean/GoldbachCircleToolkit/FrobeniusApproximationKit.lean) · [示例](../../lean/Examples/FrobeniusApproximationKitDemo.lean) · [文献核查](../literature/digests/blum-hopcroft-kannan-2020-foundations.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。Lean 证明与示例独立编写，按 Apache-2.0 发布。原创文献条目按文献库 MIT 许可发布。未收录教材文本、图表或第三方实现。

- Avrim Blum、John Hopcroft、Ravindran Kannan，[Foundations of Data Science，第 3 章](https://doi.org/10.1017/9781108755528.003)，Cambridge University Press，2020。[作者版](https://ttic.edu/blum/book.pdf#page=47) §3.5，引理 3.5 和定理 3.6，第 47–48 页。`singular_tail_le_frobenius_sq` 与 `exists_best_rank_le` 独立给出误差下界和实现最小值的截断构造，允许实数和复数。
- OpenAI，[*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L480-L489)，2026 年 12 月，第 6 页定理 2.1 的证明。`rank_defect_mul_le` 推广核上的误差估计，`identityRankDemo` 恢复单位块的秩下界。预印本的完整双误差结论未在此验证。

Lean 4.36.0 对新声明的公理审计仅含 `propext`、`Classical.choice` 和 `Quot.sound`。已自动核查文献定位、证明和小矩阵样例，尚无人工复核。
