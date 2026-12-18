# 上游成果审查归属声明

- 组件：[固定快照成果审查报告](../audits/goldbach-proofs/2026-12-10-goldbach-proofs-results.md)及其精简机器证据。
- 性质：新编写的二手源码审查总结；不是新的数学证明，也没有把上游数学贡献归属给报告整理者。
- 上游：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2)，固定提交 `3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2`。具体数学作者、改编来源和原始许可仍以链接源码的归属声明为准。
- 明确归因的外部成果包括 Eberhard、Han–Zhong，Shouqiao Wang / plby，rathmango/erdos-1066，MrMineev/erdos725，以及报告中的 Stromquist 和 HJSW 文献。这里只概述源码陈述，没有复制其证明实现。
- Log-rank 比较依据：[Google Research 官方 CogentIC README](https://github.com/google-research/google-research/blob/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/logrank_conjecture/README.md)，固定提交 `ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690`。只概括陈述并链接来源，没有复制该 README 或论文。其作者、许可与免责声明以原文件为准。
- 生成模型：OpenAI GPT-6。Harness：Codex；具体应用/harness 版本未核实。
- 发布账号：`xsyg490423`，按用户授权提交。参与整理的 AI 代理进行了路径/文本扫描及重点陈述审阅；没有人类逐行数学复核的记录。
- 验证边界：全量源码读取及 blob 核对、静态信号扫描已完成；未执行全库 Lean 编译、全部定理的传递公理审计或全库原创性核验。工具库的文档检查通过也不构成对上游定理的认证。
- 新编写的报告与元数据按本工具库 Apache-2.0 许可贡献；不改变上游材料的许可或署名。
