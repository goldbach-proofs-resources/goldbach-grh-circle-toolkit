# AbelianCodeCutRankKit

[模块](../../lean/GoldbachCircleToolkit/AbelianCodeCutRankKit.lean) · [示例](../../lean/Examples/AbelianCodeCutRankKitDemo.lean) · [文献核查](../literature/digests/forney-trott-2004-dual-group-codes.md)

`@fenglihpj` 贡献。生成模型为 OpenAI GPT-6，使用 Codex。声明、证明、示例和笔记独立编写，无移植源码。Lean 文件按仓库 Apache-2.0 许可发布，原创文献索引与笔记按文献库 MIT 许可发布。原论文版权归原权利人。

- G. D. Forney, Jr. 和 M. D. Trott（2004），[§V-A，第 12 页](https://arxiv.org/pdf/cs/0408038v1#page=12)，定理 5.1 之前的状态商与定理 5.2 的单侧描述启发了 `rank_cutMatrix_range`。用两个同态的像定义码，允许重复参数。
- OpenAI，[Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7367-L7383)（2026 年 12 月，未同行评审），定理 A.1 第 92 页与式 (A.7) 第 96 页是 `rank_cutMatrix_mul_card` 的来源。用代表列和单位子矩阵处理任意非平凡交换环上的仿射码。未使用该文的高斯切口公式。

Lean 4.36.0 只依赖 Mathlib，公理依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。自动核对了原文定位、有限样例与声明依赖，尚无人工复核。
