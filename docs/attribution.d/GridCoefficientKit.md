# GridCoefficientKit

[模块](../../lean/GoldbachCircleToolkit/GridCoefficientKit.lean) · [示例](../../lean/Examples/GridCoefficientKitDemo.lean) · [文献核查](../literature/digests/schauz-2008-grid-coefficients.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。Lean 文件独立实现，按 Apache-2.0 发布。原创文献索引与笔记按文献库 MIT 许可发布。第三方版权归各自权利人。

- Uwe Schauz，[Algebraically Solvable Problems: Describing Polynomials as Equivalent to Explicit Solutions](https://doi.org/10.37236/734)，The Electronic Journal of Combinatorics 15(1)，#R10，2008。编号按 [*Quantitative Combinatorial Nullstellensatz*，arXiv:1212.5694v1](https://arxiv.org/pdf/1212.5694v1#page=14) 第 14–16 页。
- `coeff_eq_sum_of_moments` 从定理 3.2 的证明独立提取单项式上的线性检验。`coeff_eq_sum_grid_of_leading` 与 `coeff_eq_sum_grid_top` 分别证明定理 3.2(i) 和 3.3(i) 的域版本。两个示例分别演示次数盒内插值与布尔差分。

查重时还发现 [Cslib Frontier 文档](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/Additive/CombinatorialNullstellensatzDysonAndRegularSubgraph.html) 列出支撑极大指标下的网格公式。未引入该库、移植其代码或复制论文原文。已按文献独立证明并核对 Lean 编译、公理依赖及小素域样本，尚无人工复核。
