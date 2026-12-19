# 归属：2026-12-13 跨猜想阶段审计

- 组件：[阶段报告](../audits/goldbach-proofs/2026-12-13-cross-conjecture-stage.md)、[证据包](../audits/goldbach-proofs/2026-12-13-cross-conjecture-stage-evidence.json)。
- 工作性质：固定公开 Git 提交的证明依赖、命题量词、上游归属和外部形式核验记录审计。此 PR 没有复制或改编 Lean 源代码。
- 来源：`CGandGameEngineLearner/goldbach-proofs` 源文件、合并 PR 元数据和 OpenAI/math 固定 revision `0a7d702ba75db81ba09de7600adeefcd637588c1`；报告提供对应公开来源链接。MIT/Waterloo 页面仅被归属为对其明确指出的上游输入/挑战文件的独立形式检查。
- 授权范围：GRN 已由用户更正为 GRH。GRH、Corrádi–Kátai、ABC 本身均不作新成果重复计数；其派生结论可记录。#212 单列为 ABC/Witt/高度工具谱系中的主张，本轮未建立经典 ABC 单独蕴含它。
- 数学边界：报告区分端点的显式假设与 proof-term 导入依赖。特别是 CK 端点没有 GRH 参数、但调用 `New.grh`；#212 的 `uniformFormsBound` 由三个 Lean theorem 声明组装，未在本轮编译或审计公理闭包；它不是开放参数，也不以经典 ABC 为显式前提。
- 验证边界：独立 MIT 检查属于指定 OpenAI/math 源码，不属于 Goldbach 仓库 Lean 4.36 移植。本 PR 未构建任何外部 Lean 闭包。#212 部分另做了 202 个项目 Lean 文件的静态扫描，未覆盖 Mathlib，也未执行 Lean 编译或公理打印。
- 时间/基线：来源窗口按 Asia/Shanghai 2026-12-12 至 2026-12-13；来源冻结 SHA `5879caf506b1a95698e529f04325f698f4855b5e`。文档分片基于目标仓库 main SHA `6880e157e4319ad43006b284df5e5de5ab3953bc`。
