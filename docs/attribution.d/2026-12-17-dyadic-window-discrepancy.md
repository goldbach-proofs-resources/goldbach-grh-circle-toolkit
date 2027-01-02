# 离散方波与稀疏抽样

Kasifa 贡献，按本仓库 Apache-2.0 许可发布。使用 OpenAI GPT-6 与 Codex，环境中可查的 codex-cli 版本为 0.178.0-alpha.5。AI 辅助推导及交叉检查，尚无人工同行评审。

[研究稿](../attempts/2026-12-17-dyadic-window-discrepancy.md)的背景来自镜野诗缇SiTsk.、小王123 的[中心化三角和手稿](../attempts/2026-12-16-triangle-log-saving-v1.md)。有限层公式见其中的 [edge_layers](../attempts/2026-12-16-triangle-log-saving-v1/edge_layers.md)。概率部分使用 [McDiarmid 不等式](https://www.cs.columbia.edu/~djhsu/coms4773-s24/lectures/mcdiarmid.pdf#page=1)。离散方波、逐格抽样论证与[有限复核程序](../attempts/2026-12-17-dyadic-window-discrepancy/wave_check.py)为本次撰写，无第三方代码摘录，不主张优先权。

只有[累计函数的稳定性估计与调用示例](WindowDiscrepancyKit.md)经过 Lean 核验。整数程序检查有限参数的恒等式，不验证极限或概率论证。
