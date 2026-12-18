# Goldbach 仓库跨猜想增量审计：dd8c7caf

日期：2026-12-10（Asia/Shanghai）
上游仓库：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)
审计增量：08392168f420cf88f9412d7c19bd0c7c828a5151 → dd8c7caf214c13b256043e40380c4c010b63e95d。
此前阶段：[08392168 增量报告](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/480)、[700041 增量报告](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/478)、[全库成果审计](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/468)。

## 审计判据

本报告区分：命题是否属于著名猜想/问题或已知定理；它能否推出另一猜想或其经典弱化；它是否被 Goldbach 主线的终端定理真实调用。处于 Conjectures.Goldbach 命名空间、同名或单纯 import 均不代表已接入 Goldbach 主论证。结论依据固定提交源码和新增入口的直接导入关系；没有把源码形式化等同于独立数学认证。

## 首要候选：Erdős Problem 1100

文件：[lean/Conjectures/Erdos/P1100.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dd8c7caf214c13b256043e40380c4c010b63e95d/lean/Conjectures/Erdos/P1100.lean)。顶层目标定义 tauPerp(n) 为 n 的按大小排列的相邻正约数中互素的相邻对数；g(k) 是平方自由且有 k 个不同素因子的整数上该计数的最大值。文件声称存在固定 r > (1+√5)/2，使对充分大的 k 有 r^k < g(k)。若正确且相对已知结果确属新颖，这会给出严格超过黄金比例底数的最终指数下界，是 Erdős 约数问题的重要进展候选，而非普通 Goldbach 技术引理。

本次未能确认该指数改进已获独立数学界认可，也未在完整上游 Lake 环境构建文件、运行传递 #print axioms 或独立检查全部构造与最终组装。状态应记为：**源码中存在重要的新进展主张；正确性、新颖性及外部确认待核验**。该文件位于 Erdos 路径，本轮未发现它被 Goldbach 主线调用；不能称为哥德巴赫证明的组成部分。

## 新增的跨领域入口

| 新入口 | 源码所表达的结果及边界 | Goldbach 主线关系 |
|---|---|---|
| GuthKatz2015ErdosDistinctDistancesPlane | 平面点集不同距离下界；模块组装 Borsuk–Ulam/拓扑与几何结果，属于 Erdős 不同距离问题经典解决方向的形式化，不是新猜想突破。 | 未发现 Goldbach 终端消费者 |
| FurstenbergKatznelson1978MultidimensionalCorners | 正密度方格点集含非平凡二维 corner；直接由 Mathlib 的 corners_theorem_nat 导出，是经典多维 corners 定理后果。 | 未发现消费者 |
| Levinson1974OneThirdZetaZerosCriticalLine | 明确调用 Conrey 的 2/5 临界线零点计数，导出较弱的 1/3 下界；不是 Levinson 原始证明的独立形式化，也不证明 RH。 | 未发现消费者 |
| Selberg1942PositiveProportionZerosCriticalLine | 同样从 Conrey 的 2/5 结果推出正比例下界；不证明 RH。 | 未发现消费者 |
| KnapowskiTuran1962ChebyshevBiasMod4SignChanges | 从 Oscillation 子模块的 prime-race 符号振荡推出模 4 两种素数计数偏差都无限次反向，属于经典素数竞赛方向。 | 未发现消费者 |
| ErdosHeilbronn1964RestrictedSumsetModP | 由仓库 ErdosP361 加法组合引理推出受限两两和集下界 min(p,2|A|-3)，是 Erdős–Heilbronn 定理的推导。 | 未发现消费者 |
| RudnevStevens2022SumProductFourThirdsPlusDelta | 由内部 incidence、能量和 slope 模块组装实数正集的加法/乘法增长指数下界，关联 sum-product / Erdős–Szemerédi 方向；尚未逐项对照论文条件。 | 未发现消费者 |
| Fouvry1984ShiftedPrimeLargestPrimeFactorTwoThirds | 长证明涉及移位素数的大素因子分布；不推出孪生素数或 Polignac 猜想。 | 未发现消费者 |
| AlpogeLiuChenNearEqualSemiprimeBudget | 仅上界近等半素数乘积数量；证明将其嵌入素数短区间并用 Brun–Titchmarsh。上界不提供存在性，也不是 Chen 定理或 Goldbach 表示定理。 | 可能属于筛法计数支撑；尚未确认被 Goldbach 主终端调用 |
| AlpogeLiuChenPrimeSourceNearEqualSemiprimeBudget | 仅上界 p+rq=N 且 p,r,q 为素数的近等半素数来源数；证明调用 Brun–Titchmarsh 与 Rosser–Schoenfeld 显式素数计数界。不建立解的存在性，名称不构成文献归属证据。 | 尚未确认被 Goldbach 主终端调用 |
| Kneser1953AdditionTheoremAbelianGroups | 有限阿贝尔群加法组合学经典定理；本身不蕴含 Goldbach 或其他著名猜想。 | 未发现消费者 |
| AdlemanHeathBrown1985FltFirstCaseInfinitelyManyPrimes | Fermat 大定理第一情形相关的无穷素数经典结果形式化，不是 Fermat 大定理的新证明；具体量词须以源码为准。 | 未发现消费者 |
| Mahler1933SUnitEquationFiniteness；SkolemMahlerLech1953LinearRecurrenceZeroSet；Stormer1897ConsecutiveSmoothIntegersFiniteness；Tijdeman1976CatalanEquationFinitelyManySolutions | 分别关联 S-unit 方程、线性递推零点集、相邻光滑数及 Catalan 方程的经典定理形式化。 | 未发现消费者 |
| Beck1983TwoExtremesPointLineTheorem；Shapiro1950TauberianChebyshevThetaEquivalence | 分别关联离散几何、Tauberian 与切比雪夫函数的经典结果方向；收录在 Goldbach 库不代表用于 Goldbach。 | 未发现消费者 |

“未发现消费者”表示本轮入口直接导入检查没有找到 Goldbach 终端调用，不是全库 Lean 构建所得的传递调用证明。模块调用其他已知定理，也不自动构成该定理在 Goldbach 论证中的实际作用。

## 阶段结论

新增条目中最值得继续追踪的是 Erdos.P1100 的指数底数改进主张。若源码证明成立且相对已知界确为新结果，它推进的是 Erdős 约数问题，不是 Goldbach。其余较强的跨领域联系主要是经典组合数学、素数分布、ζ 零点比例、sum-product、线性递推及指数丢番图结果的形式化或弱推论。两个 AL–Liu–Chen 命名预算定理都只给上界，不能解读为 Chen 定理。

截至 dd8c7caf，本轮没有确认任何新增命题构成 Goldbach 主证明中对另一未解著名猜想的、已验证的关键组件。之前追踪的 Chen 型孪生素数弱化、素数采样 Liouville/Möbius 统计和反射二点相关保持原有审查等级；KcTargetThm15TwoLiouville/TwoMoebius 仍待完整 Lean 与数学认证。

## 覆盖及限制

- 固定上游提交 dd8c7caf214c13b256043e40380c4c010b63e95d。本轮清点 19 个新增顶层入口：1 个 Erdos/P1100，18 个放在 Conjectures.Goldbach 命名空间下的入口。
- 核对了可取得入口的顶层命题、重要前提和显式导入。AL–Liu–Chen budgets 调用 Brun–Titchmarsh，第二项还调用 Rosser–Schoenfeld；Levinson/Selberg 入口从 Conrey 2/5 结论导出较弱结果；corners 入口调用 corners_theorem_nat。
- 本轮没有运行上游全量 Lake 构建、传递 #print axioms、逐行重构所有证明，或逐项完成原始论文优先权和技术条件校对。报告使用“源码声称”“经典结果形式化/弱推论”“待独立认证候选”，不宣称所有 Lean 文件均已独立编译或经同行评审。
