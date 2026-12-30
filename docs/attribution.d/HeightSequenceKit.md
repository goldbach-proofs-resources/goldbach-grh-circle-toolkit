# HeightSequenceKit

## 许可证与改编来源（Adapted / 改编，非独立重写）

本模块中的两条定理改编（adapted）自社区仓库 `CGandGameEngineLearner/goldbach-proofs`（Apache-2.0）：
- `exists_goodHeight_of_stripCount`：`lean/Conjectures/TwinPrimes/ApShortError.lean:2067`（亦见同仓其他非 Cut 文件多处独立重复，矿工聚类统计约 24 个文件）；
- `exists_height_sequences`：同文件 `:2139`（及 `lean/Conjectures/Goldbach/GrhWindowsWindow.lean:2148` 等，约 24 个文件重复实现）；
- 固定上游 commit：`29ec0e0f4cf7fb84feba2e18552a07590d06499d`，遵循 Apache-2.0 许可。

## 与已有工具库模块的关系（桥接而非重证）

上游源码中 `exists_goodHeight_of_stripCount` 内部调用同文件的有限集鸽巢引理 `exists_goodHeight`。经概念级查重，该鸽巢引理已收录于工具库
`GoldbachCircleToolkit/GoodHeightSlotKit.lean` 中的 `GoldbachCircleToolkit.GoodHeightSlot.exists_goodHeight`
（作者 `@Dr-HeartBeat`，Apache-2.0；α 签名实测分数 1.0，陈述逐字一致）。

因此本包：
- 直接 `import GoldbachCircleToolkit.GoodHeightSlotKit`，在证明中显式调用
  `GoldbachCircleToolkit.GoodHeightSlot.exists_goodHeight`，**不再重复证明该鸽巢引理**；
- 只保留工具库尚未收录的两条上层定理，放在独立子命名空间 `GoldbachCircleToolkit.HeightSequence` 下；
- 实测 `duplicate_check`：两条 `flagged=False`（最近邻分数分别为 0.401 和 0.322，均低于 0.45 阈值）。

## AI / 工具与复核声明

- 本轮由 Codex（GPT-6.2 Sol）辅助迁移素材、检查数学增量和运行本地验证。
- 包内历史验证记录仅用于参考。本轮验证命令和结果见本地交付报告。
