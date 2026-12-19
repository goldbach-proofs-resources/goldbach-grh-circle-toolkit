# DivisorRampKit

SpCoGov 独立贡献，按 Apache-2.0 发布。由 OpenAI GPT-6 在 Codex 桌面环境中辅助编写。没有改编上游题库或其他第三方证明。模块只导入 Mathlib，证明只使用标准公理。

用实数列表给出有限差分的步长。若列表取无平方因子整数各素因子的对数，迭代后向差分会自然产生带 Möbius 符号的约数和。反射定理保留零步、一步时仍存在的线性余项。消去该项后，可以用步长的个数和最大步长限制中点非零的位置。

- [模块](../../lean/GoldbachCircleToolkit/DivisorRampKit.lean)中的 `diff_character` 给出乘积公式。`kernel_parity` 和 `kernel_dominant` 分别处理反射与长步长。
- [调用示例](../../lean/Examples/DivisorRampKitDemo.lean)用 `midpointObstructionDemo` 将中点非零转换成偶数长度及逐项严格不等式。

该实现证明有限恒等式，不涉及素数分布或渐近下界。
