# 混合模数的剩余类估计与半素数检验

- [研究草稿](../attempts/2026-12-15-mixed-moduli-semiprime-tests.md)由 ftxj 提交，采用仓库 Apache-2.0 许可。独立撰写，无第三方代码或证明文件。本记录不作优先性主张。
- 概念上延续同一作者的[单边分布问题](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/734)。本文改用完全积性函数和带标记因子的筛权，采用不同的模数范围和误差尺度，不依赖前一草稿的结论。
- 文中引用 [Shao 的论文](https://msp.org/ant/2017/11-4/ant-v11-n4-p06-p.pdf#page=3)、[Le Boudec 的习题 4](https://wiki.epfl.ch/tan-tnt/documents/TNT%202014-2015/Sheet%203.pdf#page=2)和 [Tao 的讲义定理 17](https://terrytao.wordpress.com/2015/01/10/254a-notes-3-the-large-sieve-and-the-bombieri-vinogradov-theorem/)中的 Bombieri–Vinogradov 估计。Mertens 公式和 Hoeffding 不等式的出处也列于正文。
- 生成模型为 OpenAI GPT-6，使用 Codex。本机可核实的命令行版本为 codex-cli 0.177.4，当前会话的运行端版本未另行确认。
- 另一位 GPT-6 agent 独立复核了同余换元、筛限、局部因子和两次概率选择的推导。未经人工逐行复核或 Lean 验证。
