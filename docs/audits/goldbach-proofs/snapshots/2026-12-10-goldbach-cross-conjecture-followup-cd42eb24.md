# Goldbach 仓库跨猜想审查：cd42eb24 阶段报告

日期：2026-12-10（Asia/Shanghai）
上游：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)
固定快照：[cd42eb24a2db76c8e93768dd741a180c4a7c9ded](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cd42eb24a2db76c8e93768dd741a180c4a7c9ded)，提交时间 2026-12-10 08:13:31 UTC。审查增量为 d7aeeb079989f15f4c1c62f3c3bcd0ec3a0a1030 至该快照：15 个提交、75 个变更路径，9 个顶层 Lean 入口。

前序阶段：[a463e952 审查](./2026-12-10-goldbach-cross-conjecture-followup-a463e952.md)，公开记录在工具库 Issue #489。早期阶段另见 [dd8c7caf 报告](./2026-12-10-goldbach-cross-conjecture-followup-dd8c7.md)。

## 判据

本审计检查精确命题及蕴含方向：它是否推出著名猜想或明确弱化，是否只是证明链中的条件组件，以及 Goldbach 主终端是否实际调用。命名空间、文件名和共享 import 不足以证明主线已推进。条件命题保留其前提；经典结果形式化不自动构成新发现。

## 关键交叉关系

### ζ 函数四阶矩

[Ingham1926FourthMomentRiemannZeta.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/Goldbach/Ingham1926FourthMomentRiemannZeta.lean) 将临界线四阶矩积分的下端从 1 移到 0，结论仍为主项 (1/(2π²))T(log T)^4 加 o(T(log T)^4)。终端直接调用 Mathlib 已有的 fourthMoment_riemannZeta_tendsto，因此这是 Ingham 型经典渐近的端点转移，不是新的四阶矩估计，也不证明 RH。它与 RH 零点统计相关，但本次增量未见 Goldbach 终端消费此入口。

### Petrow–Young 与 Burgess 特征和

[PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/Goldbach/PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.lean) 增加六阶相关、质数幂分层、锚点求和和异常模数分解。源码显式保留 PetrowMissingSixthMoment、PetrowRemainingSixthMoment、PetrowResidualSixthMoment 等待证接口；冻结归约将残余矩界作为前提，导向 Weyl 型结论。不能据入口名宣称 Petrow–Young 的完整无条件次凸结果已被证明。该模块处在 Dirichlet 特征和估计路线，可能提供素数分布或 Goldbach 技术输入；本次增量未显示 Goldbach 终端调用它。

### Chen 弱化与素数间隙 184

孪生素数目录新增四项，确实属于 Chen 筛法和有界素数间隙的证明计划，但都是有前提的局部组件：

- [WeakChenBadSmallSupportToRefinedCount.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/TwinPrimes/WeakChenBadSmallSupportToRefinedCount.lean) 假设 Chen 型计数已有 cX/(log X)^2 下界，并假设坏分解的小因子共同整除 M≤X^A；只推出良好分解数保留一半下界。它不建立初始 Chen 下界。
- [WeakChenRepeatedSmallFactorBand.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/TwinPrimes/WeakChenRepeatedSmallFactorBand.lean) 调用既有 CofactorTwoLinearSieve，估计特定中等素因子区间的重复 Chen 型表示总量。这是筛法计数预算，不是新的孪生素数下界。
- [Gaps184SingleEndpointWeightedExtraction.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/TwinPrimes/Gaps184SingleEndpointWeightedExtraction.lean) 证明组合抽取：若任意大尺度上存在合适非负权，且移位集合的加权表示数量严格超过指定端点对计数，则存在无穷远相邻素数间隔至多 184。关键加权素数相关不等式是前提；定理本身不是该输入，更不是从零证明有界间隙。
- [GapsAbcCompositeObstructorRadical.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/TwinPrimes/GapsAbcCompositeObstructorRadical.lean) 显式假设有理数 ABC 型不等式，再推出某些移位集合中两个合成平移的 radical 乘积约束。它不证明 ABC，也不单独推出孪生素数或有界间隙。

这些结果与 Chen 弱化表示及孪生素数/有界间隙的证明链有真实的组成型关系，价值是明确可组合的条件接口；是否合成有效端到端证明，取决于当前未提供的分析下界和前提。它们没有被本次增量中的 Goldbach 主终端调用，因此不能称为已推进 Goldbach 主证明。

### Alpoge–Liu–Chen 表示筛预算

新增 [ModThreeTruncatedJointSieveCertificate](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/Goldbach/AlpogeLiuChenModThreeTruncatedJointSieveCertificate.lean)、[WideWindowUpperBandJointSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/Goldbach/AlpogeLiuChenWideWindowUpperBandJointSieve.lean) 及 [WideWindowBoundedTargetJointSieve](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/cd42eb24a2db76c8e93768dd741a180c4a7c9ded/lean/Conjectures/Goldbach/AlpogeLiuChenWideWindowBoundedTargetJointSieve.lean)。它们控制偶数 N 的特定 p+r q 表示子族，最后一项范围限于 4·10^18≤N<4·10^42；宽窗口估计直接使用 Schoenfeld RH 误差界，因而是 RH 条件版本。此类表示上界是 Goldbach 筛法路线中的实质预算，但上界本身不提供正表示数下界，也不能推出每个偶数有素数表示。本轮没有新增终端把这些预算组合成 Goldbach 表示存在性结论。

## 阶段结论

1. 与著名经典结果最直接相关的是 Ingham ζ 四阶矩，但这里只做已有渐近的积分端点转移。
2. Chen 弱化与间隙 184 模块确属孪生素数研究程序的组件；关键前提仍外置，因此不能称作已证明 Chen 定理或孪生素数猜想。
3. Alpoge–Liu–Chen 模块提供 Goldbach 特定表示子族的筛上界，其中部分条件于 RH；缺少从上界推出表示存在的逻辑链。
4. Petrow–Young 入口保留残余六阶矩接口，现有材料不足以声称完整无条件次凸结论。
5. 截至 cd42eb24，没有本轮证据支持强/弱 Goldbach、孪生素数、RH、ABC 或通常 Chowla 获得新的完整证明。数学新颖性还需对照原始文献，Lean 正确性需真实构建和传递公理闭包审计。

## 覆盖限制

核对固定 compare 的 75 个路径及 9 个顶层入口，抽查终端命题、关键证明调用和条件；未逐行审阅全部依赖文件，也未重建所有历史模块的完整消费者闭包。未执行上游 Lake 全量构建、逐声明 #print axioms 闭包审计或独立优先权评估。既有 CI 状态不替代这些未完成的审查。

## 文档检查

工具库文档检查通过：main_guard 扫描 1594 个文件；tool catalog 一致；链接检查 1964 个链接、0 个失效。全量单测首次运行 867 项、1 项跳过，但在 BehindMainTests.setUpClass 的临时 git init 处出错；继承的进程级 Git 配置导致此初始化异常。设置 GIT_CONFIG_COUNT=0 后重跑，873 项通过、1 项跳过。无 Lean 源文件改动，以上检查不构成上游数学命题的 Lean 认证。
