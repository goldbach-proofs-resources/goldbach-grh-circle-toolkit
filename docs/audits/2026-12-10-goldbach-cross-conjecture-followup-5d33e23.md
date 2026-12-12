# Goldbach 仓库跨猜想审查：5d33e23 阶段补记

日期：2026-12-10（Asia/Shanghai）
上游仓库：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)
固定快照：[5d33e23b6071bf2bf5c713bdaa1192882b5d0481](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5d33e23b6071bf2bf5c713bdaa1192882b5d0481)，提交时间 2026-12-10 08:51:52 UTC。审查 cd42eb24a2db76c8e93768dd741a180c4a7c9ded 至该快照的增量：19 个提交、22 个变更路径。

前序：[cd42eb24 阶段报告](./2026-12-10-goldbach-cross-conjecture-followup-cd42eb24.md)。前序报告发布于工具库 Issue #496；本补记更新后来发现的上游增量，不应把前序快照误读为当前最新状态。

## Goldbach 路线的新增定量模块

### 可变比例联合筛预算

[AlpogeLiuChenVariableRatioSourceJointBudget.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/AlpogeLiuChenVariableRatioSourceJointBudget.lean) 对偶数 N≥10^40、d≥100，定义受限表示 p+r q=N（p,r,q 为素数、r≤q、d q≤(d+1)r）的源数，并给出

    |bad| ≤ 100000 S(N) N / (d (log N)^3) + N^(9/10)

其中 S(N) 是显式奇异因子。配套 [AlpogeLiuChenVariableWindowSharpCoefficient.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/AlpogeLiuChenVariableWindowSharpCoefficient.lean) 在 log N≥10^6 的区域把主项常数压到 1800。它们是 Goldbach 候选表示路线中的实际上界，不是抽象同名引理；但只控制一个表示子族的上界，不提供正下界或任意偶数的素数表示，因此还不能推出 Goldbach。

### 圆弧平方的主模型

[AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/AlpogeRouteRatiosSqrtLaplaceSqrtMajorModel.lean) 及其支撑文件给出偶数 N 区间上的均方误差估计：圆弧模型平方的 Fourier 系数与含奇异因子、Laplace 权的显式主项之间，归一化均方根误差为 O(Q^(-1/4))。这有明确的 Goldbach 圆法结构；源码注释将证明归于既有路线并带有 GRH 假设，因此应视为条件性技术候选。当前增量没有证明该误差界足以推出最终正性，也未显示它被最终 Goldbach 终端消费；尚未完成全部依赖、文献新颖性或端到端公理审计。

变量比例源数界和圆弧平方模型是不同入口；本次差异没有同时改动 Goldbach 最终正性定理或展示它们被最终终端组合消费。准确表述是“存在有实质 Goldbach 目标结构的条件性技术候选”，不是“已合成主猜想证明”。

## 与其他著名结果的关系

本增量还有多项著名定理形式化，价值在于整理/迁移或调用既有数学结果，不能计作新的猜想突破：

- [ErdosGinzburgZiv1961ZeroSumTheorem.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/ErdosGinzburgZiv1961ZeroSumTheorem.lean) 直接调用 Mathlib 的 EGZ 零和定理。
- [ErdosKoRado1961IntersectingFamilies.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/ErdosKoRado1961IntersectingFamilies.lean) 和 [Sperner1928AntichainMaxSize.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/Sperner1928AntichainMaxSize.lean) 分别调用 Mathlib 的 Erdős–Ko–Rado 与 Sperner 结果。
- [Olson1969DavenportConstantPGroups.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/Olson1969DavenportConstantPGroups.lean) 给有限交换 p-群长度 1+Σ(p^{eᵢ}−1) 的零和子列结论；文件注明改编自公开 Davenport_Project 的 Olson/augmentation 证明，并保留 Apache-2.0 署名。它是零和 Davenport 常数方向的经典结果形式化/适配，不是新零和猜想突破。
- [Legendre1785TernaryQuadraticLocalGlobal.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/Legendre1785TernaryQuadraticLocalGlobal.lean) 表述互素平方自由系数的三元二次型有非平凡零点，当且仅当符号条件与三个整除局部条件成立。这属于 Legendre 三元二次型局部—整体经典定理，不是新猜想。
- [Jacobi1834FourSquareRepresentationFormula.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/5d33e23b6071bf2bf5c713bdaa1192882b5d0481/lean/Conjectures/Goldbach/Jacobi1834FourSquareRepresentationFormula.lean) 给四平方表示数公式 r₄(n)=8Σ_{d|n,4∤d}d；源码明确标注复用仓库已有 Jacobi 1829 四平方模块中的级数与变换章节。
- Erdős–Turán 不等分布界、Koksma 数值积分偏差界、Kővári–Sós–Turán Zarankiewicz 二部图边数界也均为经典不等式/定理的形式化或包装；这不是 Goldbach 或其他开放猜想的新证明。

## 阶段结论与限制

1. 此新增中最值得追踪的不是把经典定理搬进 Goldbach 命名空间，而是变量比例的 Alpoge–Liu–Chen 表示上界，以及圆弧平方主模型的均方误差。它们确有 Goldbach 目标结构，是否转化为最终表示下界仍待证明。
2. Olson 零和定理和 Legendre 三元二次型定理确实对应其他著名数学问题，但属于经典结论的形式化/适配，并无此处新解猜想的证据。
3. 本次核对 compare 的 22 条路径、19 个提交，阅读新增顶层命题及若干关键证明调用；没有逐行检查所有支撑依赖，没有跑上游完整 Lake 构建或逐声明传递公理审计，也未进行原始文献新颖性/优先权审查。
4. 该快照没有更改已有 Goldbach 主终端文件；这支持“新增入口尚未接入最终终端”的判断，但不等于对整个历史仓库做了完整依赖图重建。
