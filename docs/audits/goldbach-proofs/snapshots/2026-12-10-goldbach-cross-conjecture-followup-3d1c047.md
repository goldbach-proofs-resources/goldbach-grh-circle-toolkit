# Goldbach 仓库跨猜想审查：3d1c047 阶段补记

日期：2026-12-10（Asia/Shanghai）
上游仓库：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)
固定快照：[3d1c04727ef231d7bb670d75d212236ec6688497](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3d1c04727ef231d7bb670d75d212236ec6688497)。本补记审查 `5d33e23b6071bf2bf5c713bdaa1192882b5d0481..3d1c04727ef231d7bb670d75d212236ec6688497`：6 个提交、8 个新增路径，无既有路径修改。前一阶段已公开于工具库 [Issue #496](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/496)；更早的全库静态普查固定于 `3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2`，其覆盖限制见[固定快照报告](../2026-12-10-goldbach-proofs-results.md)。

## 本阶段结论

这次增量中，出现三项与著名经典数学成果直接对应的完整定理陈述：Mauduit–Rivat 平方数位和模数分布、Reiher 对 Kemnitz 猜想的结果、Roth 平面差异度下界。它们是有意义的 Lean 形式化工作，但数学结果在 2007–2009 年已发表；源码没有表明这些是新猜想突破，也没有证据显示它们构成现有 Goldbach 主证明的组成部分。新增的 Alpoge–Liu–Chen 结果则是 Goldbach 表示筛法的实际定量上界，仍不足以给出任意偶数的素数表示。

此判断针对固定增量的命题、源码证明结构和变更路径，不等于对整个上游仓库全部证明逐行认证。

## 著名经典结果的精确关系

### Mauduit–Rivat：平方数的数位和分布

[终端文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3d1c04727ef231d7bb670d75d212236ec6688497/lean/Conjectures/Goldbach/MauduitRivat2009SumOfDigitsSquaresGelfond.lean)的定理对任意底数 `q≥2`、模数 `m≥1` 且 `gcd(m,q−1)=1`、任意剩余类 `a`，断言 `s_q(n²) mod m` 在 `n=1,…,N` 上渐近均匀分布：每类计数与 `N/m` 的差为 `o(N)`。主文件以四个同组模块展开 Fourier、余类二范数、进位和 Weyl 估计，并在源码中合成最终结论；顶层定理没有显式 GRH 等外置前提。

这正对应 Mauduit–Rivat 对 Gelfond 问题的经典结果（*La somme des chiffres des carrés*, Acta Mathematica 203 (2009), 107–148, DOI 10.1007/s11511-009-0040-0）。它是已解决问题的形式化，不是当前开放猜想的新解；增量未显示它被 Goldbach 终端调用。我们没有在本地运行上游全量 Lean 构建或该主定理的传递公理审计，因此“源码陈述了此定理”不等于本报告独立认证了证明。

### Reiher：Kemnitz 猜想

[终端文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3d1c04727ef231d7bb670d75d212236ec6688497/lean/Conjectures/Goldbach/Reiher2007KemnitzConjectureLatticePoints.lean)证明：对任意 `n≥1` 和 `4n−3` 个平面整数格点（按有限索引计，允许重复），存在恰含 `n` 个点的子族，使两坐标和都被 `n` 整除。这就是 Kemnitz 猜想的标准零和形式；文件内通过 `Kemnitz.K_all` 给出证明，没有把目标结论作为参数前提。Kemnitz 猜想已由 Reiher 解决并发表于 2007 年（*The Ramanujan Journal* 13, 333–337, DOI 10.1007/s11139-006-0256-y）。因此本项是经典已解定理的形式化，不代表仓库新近解决一个仍开放的猜想，也未见 Goldbach 主链消费者。

### Roth：二维分布差异下界

[终端文件](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3d1c04727ef231d7bb670d75d212236ec6688497/lean/Conjectures/Goldbach/Roth1954IrregularitiesOfDistributionPlane.lean)给出常数 `c=1/128`：任意 `N≥2` 个单位正方形中的点，存在原点锚定矩形 `[0,x)×[0,y)`，其计数与面积期望的差至少为 `c√(log N)`。最终声明在文件内由离散化和正交差异论证推出，直接对应 Roth 1954 的平面分布差异经典下界（*Mathematika* 1, 73–79, DOI 10.1112/S0025579300000541）。这是 discrepancy 理论的经典结果，不是尚未解决猜想的一部分新进展；也没有 Goldbach 消费关系证据。

## Goldbach 路线新增量

[AlpogeLiuChenVariableWindowSchoenfeldCoefficient.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3d1c04727ef231d7bb670d75d212236ec6688497/lean/Conjectures/Goldbach/AlpogeLiuChenVariableWindowSchoenfeldCoefficient.lean) 给出受限素数表示源数的上界。对偶数 `N`、`log N≥10^6`、`d≥40`，令 `bad` 为存在素数 `r≤q`、`p+rq=N` 且 `dq≤(d+1)r` 的素数 `p` 集合，则

```text
|bad| ≤ 700 S(N) N / (d (log N)^3) + N^(9/10),
```

其中 `S(N)` 为源码中显式奇异因子。它使用 Rosser–Schoenfeld 素数计数界和筛法支撑结果，顶层陈述没有显式 RH/GRH 前提。该界是对 Goldbach 候选表示子族的定量控制；上界本身不提供正的表示数下界，也没有证明每个充分大偶数存在素数表示。它应列为 Goldbach 路线的条件范围/受限结构技术结果，而非 Goldbach 证明。

从本次 compare 可见，新增文件之间存在模块内支撑调用（Mauduit–Rivat 主文件调用四个新辅助模块；Alpoge–Liu–Chen 入口调用已有筛法和表示计数模块），但这不构成与最终 Goldbach 定理的连接。本次没有改动既有 Goldbach 终端文件。

## 覆盖与验证边界

- 比较了固定 `5d33e23..3d1c047` 的 6 个提交和 8 个新增路径；逐项查看新增终端命题、主要证明入口、import 及显式数学前提。
- 并行源码复核用于查验三项经典结果的命题范围和消费者关系；没有进行独立人类逐行审稿。
- 未运行目标仓库完整 Lake/Lean 构建，未对三个终端及传递 import 闭包导出 `#print axioms`；也未复查所有历史文件的完整消费者图或完成文献优先权评估。
- 工具库文档校验仅验证本报告、目录元数据和链接，不认证上游 Lean 数学证明。

## 参考

- C. Mauduit and J. Rivat, [La somme des chiffres des carrés](https://doi.org/10.1007/s11511-009-0040-0), *Acta Mathematica* 203 (2009), 107–148.
- C. Reiher, [On Kemnitz' conjecture concerning lattice-points in the plane](https://doi.org/10.1007/s11139-006-0256-y), *The Ramanujan Journal* 13 (2007), 333–337.
- K. F. Roth, [On irregularities of distribution](https://doi.org/10.1112/S0025579300000541), *Mathematika* 1 (1954), 73–79.
