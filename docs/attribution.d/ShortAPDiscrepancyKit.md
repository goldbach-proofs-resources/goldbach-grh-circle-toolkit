# ShortAPDiscrepancyKit

[短公差等差数列的加权偏差](../../lean/GoldbachCircleToolkit/ShortAPDiscrepancyKit.lean)由 @REDMAY1968 贡献，按 Apache-2.0 发布。Lean 代码由贡献者借助下列工具独立编写，依赖 Mathlib，仅使用标准公理。人工逐行复核尚未记录。

数学背景为 Roth 的等差数列偏差下界，可参阅 Jiří Matoušek 与 Joel Spencer 的 [Discrepancy in Arithmetic Progressions](https://cs.nyu.edu/~spencer/papers/matousek.pdf) 导言。这里的实权形式、公差范围与常数由有限求和直接证明，未引用论文中的估计作为前提。

`GoldbachCircleToolkit.ShortAP.interval_square` 从一致的进程和上界控制平方和。`exists_progression` 通过有限最大值给出一条进程，`exists_discrepancy` 给出符号权特例。

Model: 6.3Astra

该型号标注由提交者提供，运行环境可确认 OpenAI GPT-6 系列。

Harness: OpenAI Codex CLI 0.177.4
