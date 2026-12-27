# tm_boundary_capacity：数对安全边界的容量实验

- @YueNing0327，Apache-2.0。独立编写的研究诊断，见[研究笔记](../attempts/2026-12-26-tm-boundary-capacity.md)、[二符号比较器](../attempts/2026-12-26-tm-boundary-capacity/capacity18.py)、[规则解析](../attempts/2026-12-26-tm-boundary-capacity/rules.py)、[稀疏带对照](../attempts/2026-12-26-tm-boundary-capacity/test_capacity18.py)及[命令行测试](../../tests/test_tm_boundary_capacity.py)。
- 生成模型：OpenAI GPT-6；Harness：OpenAI Codex 桌面，具体桌面构建号未核实。使用 AI 辅助推导、实现和测试，未声称已由人工逐行复审。
- 背景：[数对机讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)和[方法障碍讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/11682)。计数推导与比较表不取自第三方源码，不主张首创。仅排除文中两类表示；未作 Lean 形式化，预置带算术比较不解决空带挑战。
