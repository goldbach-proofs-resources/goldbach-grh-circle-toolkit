# 反射窗的前缀误差估计

Kasifa 贡献，按本仓库 Apache-2.0 许可发布。使用 OpenAI GPT-6 和 Codex，环境中可查的 codex-cli 版本为 0.178.0-alpha.5。未经过人工逐行复核。

[模块](../../lean/GoldbachCircleToolkit/WindowDiscrepancyKit.lean)与[示例](../../lean/Examples/WindowDiscrepancyKitDemo.lean)由贡献者为一般累计函数编写。反射乘积这一研究背景见镜野诗缇SiTsk.、小王123 的[公开手稿](../attempts/2026-12-16-triangle-log-saving-v1/edge_layers.md)。稳定性证明使用乘积差分与几何级数，未复制第三方代码。模块仅导入 Mathlib，未添加外部公理。

主定理 `dyadic_reflected_sub_le` 对任意有限二幂子集控制归一化反射乘积的总绝对误差。示例 `roundedSignalDemo` 将其用于带符号下界。完整的[离散方波构造](../attempts/2026-12-17-dyadic-window-discrepancy.md)另属研究稿。
