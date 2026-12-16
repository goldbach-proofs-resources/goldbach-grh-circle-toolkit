# GridLinearRoundingKit

[线性约束下的网格取整](../../lean/GoldbachCircleToolkit/GridLinearRoundingKit.lean)由 @REDMAY1968 贡献，按 Apache-2.0 发布。Lean 实现由贡献者借助下列工具独立编写，依赖 Mathlib，仅使用标准公理。人工逐行复核尚未记录。

`GoldbachCircleToolkit.GridRounding.exists_box_vertex` 使用有限消元。选取严格内点坐标数最少的可行解。如果这些坐标对应的列线性相关，就沿着相应的零测量方向移动到第一个到达的边界，严格减少内点个数，得到矛盾。证明允许退化区间及冗余等式。

`exists_rounding` 把盒子的端点取为相邻格点，`fixed_of_onGrid` 说明原来就在格点上的数保持不动。示例证明当总和已在格点上时，可以保持总和并使每一项都落在格点上。

Model: 6.3Astra

该型号标注由提交者提供，运行环境可确认 OpenAI GPT-6 系列。

Harness: OpenAI Codex CLI 0.177.4
