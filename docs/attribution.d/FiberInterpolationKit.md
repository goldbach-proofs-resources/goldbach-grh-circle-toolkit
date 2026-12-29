# FiberInterpolationKit

[模块](../../lean/GoldbachCircleToolkit/FiberInterpolationKit.lean) · [示例](../../lean/Examples/FiberInterpolationKitDemo.lean) · [文献核查](../literature/digests/openai-2026-arithmetic-tensor-geometry.md)

由 `@fenglihpj` 贡献，生成模型为 OpenAI GPT-6，使用 Codex。Lean 证明为独立实现，按 Apache-2.0 发布。原创文献笔记依文献库 MIT 许可发布。

- OpenAI，[*Arithmetic tensor geometry*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6173-L6197)，2026 年 12 月，第 82 页引理 16.6。独立抽取 `lt_measure_large_fibers`、`exists_coeff_recovery_pi` 与 `exists_coeff_recovery_polydisc`。把逐维选点写成加法测度预算，得到任意中心和半径的显式界。示例给出系数估计和对数增长界。
- Walter Gautschi，[On inverses of Vandermonde and confluent Vandermonde matrices](https://doi.org/10.1007/bf01386302)，1962，定理 1，第 119 页。一元步骤直接调用本仓 [`BoundedInterpolationKit`](./BoundedInterpolationKit.md)（[#986](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/986)）。

没有搬运原文或外部代码。第三方权利归原作者。自动核查原文、精确有限样本、Lean 编译和公理依赖，尚无人工复核。仅涉及引理 16.6 的插值结论。
