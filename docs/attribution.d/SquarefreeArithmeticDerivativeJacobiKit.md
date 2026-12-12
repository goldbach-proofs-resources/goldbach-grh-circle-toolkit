# SquarefreeArithmeticDerivativeJacobiKit

本模块为**改编（adapted）**，来源代码作者按上游 README 署名为 **Anon.**，不是独立重写。

- 原仓库：[Visio-Vanitas/goldbach-sieve-parity-toolkit](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit)。
- 固定 commit：45d84ca2e8d1cbf91c205cdf0f42d087002edae4。
- 原文件：[lean/SieveParity/AlgebraicIdentities.lean:350–519](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean#L350-L519)。
- 许可：[Apache License, Version 2.0](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/LICENSE)，本仓同样以 [Apache-2.0](../../LICENSE) 发布改编部分。
- 上游本段没有单独版权通知。LICENSE 附录的占位版权模板不视为真实权利人；其他源文件的 UyNewNas 通知不适用于本提取段。代码历史未完全追溯，不声称 Anon. 是唯一历史创作者。

Licensed under the Apache License, Version 2.0; see the repository LICENSE and the upstream LICENSE linked above. No separate copyright notice is present in the adapted source section.

本次抽取完整局部闭包，改为模块专属命名空间，保留奇素数假设，增加负号、正号与空集边界的公共 API 示例。主题为平方自由积的算术导数与二次互反，不提供素数分布估计。Lagarias 数学主题名沿用上游，不作为代码作者署名。

工具声明：请求的模型标签为 gpt-6.1-sol；本次会话无法独立确认精确底层模型版本，故不把该标签作为已核实的运行时身份。Harness：Codex Desktop。

自动化复核边界：实际命令、退出码与 #print axioms 将记录在 PR 描述；静态排重、源码核对和编译由自动化辅助完成。没有人类逐行证明审阅的记录，不声称已获维护者批准。只有真实编译和公理审计通过后才提交代码 PR。
