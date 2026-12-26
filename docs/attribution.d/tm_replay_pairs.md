# tm_replay_pairs：二符号数对机的有限重放

- @YueNing0327，Apache-2.0。独立编写的 Python 标准库[重放实验](../attempts/2026-12-26-tm-boundary-capacity/replay_pairs.py)，见[计时和负结果](../attempts/2026-12-26-tm-boundary-capacity.md)及[命令行测试](../../tests/test_tm_boundary_capacity.py)。
- 生成模型：OpenAI GPT-6；Harness：OpenAI Codex 桌面，具体桌面构建号未核实。使用 AI 辅助推导、实现和测试，未声称已由人工逐行复审。
- 19 态机设计及形式化归属 Teruhashisama（Gemini-neon 辅助）；参考 Google DeepMind [Cryptids / Goldbach19](https://github.com/google-deepmind/cryptids/blob/e525a72eafd243c034206e4a1ac2220f63661518/Cryptids/Goldbach19.lean) 及同版本[转移表](https://github.com/google-deepmind/cryptids/blob/e525a72eafd243c034206e4a1ac2220f63661518/artifacts/goldbach_19/machine.txt)（Apache-2.0）。未分发该表或移植其 Lean 源码；运行者自行提供数据。文中时刻由有限重放获得，不代替正确性证明。
