# 哥德巴赫仓库跨猜想关系：阶段三审查

日期：2026-12-10（Asia/Shanghai）。审查对象为 CGandGameEngineLearner/goldbach-proofs 的固定增量快照 a4ea9fc646c914d30d843a0a8ace95190bf8cbe9，并结合此前已记录的 54c2525ca22e84912cb029c2290aa0f377c67bc6、6d003e867af9b40493c41a2684201f7b3c2570f2 入口。本文只回答一个问题：这些形式化结果是否在 Goldbach 工作之外，实际构成另一个著名猜想的组成部分。它不是对文件名、定理数量或目录名称的简单汇总。

## 判定标准

我把证据分成四级：

1. **直接蕴含**：终端命题经取特例或简单量词推理，确实得到另一猜想或其标准弱化的一部分。
2. **条件归约**：终端在 GRH、零点自由带、reciprocal-ratios 或质量下界等输入下推出目标；输入没有在同一终端中被消去。
3. **实际工具复用**：导入图或证明正文显示该结果被另一条 Goldbach/筛法路线消费，但消费关系本身不等于目标猜想已证。
4. **经典形式化或主题相关**：只是已知定理、计数恒等式、构造族最优性或相邻主题，不能包装成未解决猜想突破。

只有第 1 级才是“已构成另一猜想部分”的强表述；第 2、3 级必须把前提和缺口写在同一句中。

## 可以确认的跨猜想部分结果

### Chen 型孪生素数弱化：最直接的逻辑蕴含

ChenCoprimeShiftProducts 与 ChenPairAdmissibleShifts 的终端给出大量 Goldbach 型表示，其中两个素数的固定移位只要求至多两个素因子（P2），并带有互素或可容许条件。取移位为 2，异常集为 O(X^(1-delta))，且目标同余类有正密度时，终端至少蕴含无穷多个“p 与 p+2 为素数/P2”的 Chen 型弱化。

这是真实的跨猜想蕴含：它位于孪生素数问题的经典奇偶障碍一侧。但 P2 不能替换成素数，因而不能推出孪生素数猜想；也没有证据表明这两个终端已经被二元 Goldbach 的最终主定理消费。准确标签是：**Goldbach 型表示结果对 Chen 型孪生素数弱化的直接蕴含，未达到孪生素数本身**。

源码锚点：

- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L37617
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5831

### 素数移位 Möbius 与 Liouville：Hardy–Littlewood–Chowla 的素数采样模型

ShiftedPrimeSquareLayers 对固定奇数 d 的平方层给出素数 p 上的 Möbius 消去。令 d=1 后，平方层条件恒真，终端形式化地给出

Σ_{p≤X} μ(p+2) = o(π(X)).

这正是 Hardy–Littlewood–Chowla 方向中固定移位 2、单 Möbius 因子的素数采样模型。LiouvilleShiftedPrimes 再用平方因子恒等式组装出

Σ_{p≤X} λ(p+2) = o(π(X)),

即沿素数取样时 Ω(p+2) 的奇偶平均抵消。这里的 λ=-1 同时包含 Ω=1、3、5 等情况，所以不能筛出 p+2 本身为素数；全局误差 o(π(X)) 也没有达到孪生素数预期规模约 π(X)/log X 所需的相对精度。

这条线是“著名猜想的组成模型”，不是普通整数二点 Chowla。普通 Chowla 的相关量是 Σ_{n≤X} λ(n)λ(n+h)；仓库的 λ(p+2) 是素数子序列上的单因子。GouReciprocalRatiosChowla 才是整数二点 Chowla 的条件归约，但它保留 reciprocal-ratios 与零点自由带假设，不能当作无条件证明。

源码锚点：

- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/ShiftedPrimeSquareLayers.lean#L36570
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/LiouvilleShiftedPrimes.lean#L490
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/6d003e867af9b40493c41a2684201f7b3c2570f2/lean/Conjectures/Goldbach/GouReciprocalRatiosChowla.lean#L4

### Erdős 归一化素数间隔极限点：GRH 条件下的经典部分结果

Merikoski2020NormalizedPrimeGapLimitPoints4tuple 声称任意四个严格递增实数的六个差中至少一个，是任意大相邻素数间隔 (q-p)/log p 的极限值；Merikoski2020BoundedGapsBetweenPrimeGapLimitPoints 进一步给出常数 C，使每个区间 [T,T+C] 都含有一个这样的极限点。这是 Erdős“所有非负实数是否都是归一化素数间隔极限点”问题的明确部分结构结果。

它没有证明给定 t 必为极限点，没有给出 t=0，也没有推出固定间隔 2、孪生素数或 Polignac 猜想。更关键的是，GrhConv 直接调用 Goldbach.GrhProgressionError LFunction_eq_zero_re，FourBlockSieve 在核心存在性估计中消费该误差界。因此应标为 **GRH 条件下对已知 Merikoski 结果的形式化路线**，而不是独立无条件突破；也没有发现其终端被二元 Goldbach 顶层定理消费。

源码锚点：

- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020NormalizedPrimeGapLimitPoints4tuple.lean#L4
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020BoundedGapsBetweenPrimeGapLimitPoints.lean#L71
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020NormalizedPrimeGapLimitPoints4tuple/GrhConv.lean#L17
- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020NormalizedPrimeGapLimitPoints4tuple/FourBlockSieve.lean#L1279

## 真实共享工具，但不是另一猜想已证

MoebiusGoldbachComplement 的反射相关 μ(n)μ(H-n) 与 λ(n)λ(H-n) 估计，确实被 BinaryChowla 和若干 KcOmega 工具路线消费；这是 Goldbach 反射卷积与乘性函数奇偶工具之间的真实依赖关系。但 H-n 是随范围变化的反射变量，不是固定移位 n+h，反射消去也没有自动给出素数卷积的正性。因此应写成“Goldbach 路线共享的 Chowla 型算术工具”，而不是“普通 Chowla 已被 Goldbach 证明”。

TwinPrimes/LiouvilleShiftTwoMoments 实质调用了 ShiftedPrimeSquareLayers 中的 Abel、Mellin 和缺失层辅助工具，但没有直接调用 LiouvilleShiftedPrimes 的最终定理。它的阻尼误差仍按 π(X)/loglog X 归一化，且最终外部权重取 1；这说明方法复用，不构成任意权重或筛后稀疏集合上的奇偶消去。

## 必须降级表述的候选

| 入口 | 实际命题 | 正确标签 |
| --- | --- | --- |
| Erdos1935TotientPreimagePowerMultiplicity | 在 GrhProgressionError LFunction_eq_zero_re 下，无穷多个 m 有至少 m^c 个 φ 原像 | Erdős 欧拉函数多重性方向的条件形式化；与 Carmichael 猜想同主题，但不推出每个非空纤维非平凡 |
| Robin1984DivisorSumUnconditionalUpperBound | σ(n) ≤ e^γ n log log n + 0.6483 n/log log n | Robin 判据附近的带正误差上界；不能推出 RH 所需的严格不等式 |
| Landau1905Schmidt1903PsiOscillationZetaZero | 从给定 ζ 零点得到 ψ(x)-x 的振荡下界 | 由零点到振荡的经典转移；不是 RH 证明 |
| Landau1918SiegelZeroRepulsionTwoCharacters | 从 FrontierNoSiegelZero 推出两个实特征零点排斥 | 条件后果；没有独立消除 Siegel 零点 |
| SmoothGapTwoMassToDyadicTwins | 假设孪生支撑的加权质量 ≥ cX，再推出对数平方除法后的计数下界 | 质量到计数的条件换算；输入质量未证明 |
| Sanders2011Roth3apLogLogOverLog、Zsigmondy、Sylvester–Schur、Davenport G(4) | 已知 Roth 定量界或经典定理的 Lean 形式化 | 经典结果/已知界复现，不是新的未解猜想突破 |

欧拉函数条目尤其不能写成“证明了 Carmichael 猜想”：它只给出无穷多个高重数取值，并且终端依赖 GRH 强度的 AP 误差界。Robin 条目也不能由文件名中的 unconditional 升级成 RH 证明，因为终端保留了正的误差项。

### 其他素数间隔与短区间入口

并行定点审计还核对了几类容易被误读为孪生素数或 Legendre 突破的入口：

- Fgkmt2018ErdosLargePrimeGaps 给出 Erdős–Rankin 型大素数间隔的经典下界；它是已知结果的形式化入口，且没有被二元 Goldbach 顶层定理消费。
- Maynard2015ExponentialClusterGapBound 与 Maynard2015MultidimensionalSieveAdmissibleClusters 在源码中显式调用 GRH/RH 误差输入。取 m=1 可得条件性的固定有界间隔，任意 m 给出条件性素数簇，但没有指定间隔 2，也不能推出 Polignac 或孪生素数。
- BakerHarmanPintz2001ShortIntervalPrimes21over40 与 GuthMaynard2024LargeValuesAndPrimes17over30 是短区间素数或 Λ 估计的 RH/GRH 条件包装；它们不消除假设，也不直接给出 Legendre 猜想的素数存在结论。
- GouRatiosLegendreChebyshev 给出 reciprocal-ratios 加 RH 下的相邻平方区间 Chebyshev/von Mangoldt 渐近。还需处理素数幂污染才能得到 Legendre 的素数存在性，因此应标为条件归约，不是 Legendre 猜想已证。

这些入口说明仓库的 Goldbach 研究确实复用了大筛、短区间和素数簇技术，但“同目录”或“共享 GRH 工具”不能替代对终端量词、假设和消费者的核对。

## 与 Goldbach 主链的关系结论

当前证据支持以下分层结论：

1. **数学上确有跨猜想蕴含**：Chen 型 Goldbach 表示给出 Chen 型孪生素数弱化；素数移位平方层给出 Hardy–Littlewood–Chowla 固定移位 2 模型；Merikoski 条目给出 Erdős 归一化间隔极限点的经典部分结构。
2. **实际依赖上确有共享分析工具**：MoebiusGoldbachComplement 进入 BinaryChowla/KcOmega 路线，TwinPrimes 路线复用平方层分析组件，Merikoski 路线复用 GRH AP 误差和四块筛。
3. **尚没有证据表明二元 Goldbach 主终端因此自动解决孪生素数、普通 Chowla、Robin-RH、Carmichael 或 Legendre 猜想**。多数跨主题端点没有被二元 Goldbach 最终定理消费，或仍保留明确的强假设。
4. **来源边界**：Merikoski、HLC、Chen、Waring、Roth 等条目均有源码归因或对应经典文献线索；本阶段不主张仓库作者的数学优先权，也未完成上游全量 Lean 构建、传递公理审计或逐行同行评审。

## 覆盖与后续

本阶段在此前全量路径普查和增量入口清单的基础上，精读了上述跨猜想终端及其关键依赖；这不是 5 万余文件的逐行数学证明认证。下一步若要把任一候选升级为“经认证结果”，必须锁定同一上游提交，实际编译终端，导出 #print axioms，并逐项核对原始论文的量词、适用域、常数和优先权。

阶段结论：**仓库确实包含若干能严格定位到其他著名猜想或其弱化的数学组成部分，但这些部分主要是条件结果、经典定理形式化或筛法附近统计；当前没有足够证据宣布一个新的重大猜想被无条件解决。**
