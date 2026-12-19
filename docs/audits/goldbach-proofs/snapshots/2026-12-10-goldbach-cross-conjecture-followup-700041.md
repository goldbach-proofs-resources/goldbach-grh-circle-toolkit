# 哥德巴赫仓库跨猜想关联：700041 增量阶段报告

日期：2026-12-10（Asia/Shanghai）。本阶段固定审计快照为上游 CGandGameEngineLearner/goldbach-proofs 提交 [7000415504280c6fe46b4a8e6153e8fc313155f2](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7000415504280c6fe46b4a8e6153e8fc313155f2)。相对前一审计点 6d003e867af9b40493c41a2684201f7b3c2570f2，增量包含 297 个提交、300 个文件。本报告只对增量中影响“Goldbach 是否同时构成另一著名猜想的组成部分”的入口和选定调用链作定点审读。

## 判定标准

本报告只把下列情形认作跨猜想成果：

1. 终端命题可以写出对另一著名猜想或其经典弱化的明确逻辑蕴含；或
2. 证明依赖图显示另一方向的工具确实被 Goldbach 型终端调用，并且该调用对终端数学内容有作用。

同名、同目录、单纯 import、复述已知定理、保留未消去的强假设，分别记为主题关联、形式化移植或条件归约，不升级为“解决猜想”。

## 目前最明确的跨猜想蕴含

### Chen 型孪生素数弱化

ChenCoprimeShiftProducts 和 ChenPairAdmissibleShifts 的终端都给出 Goldbach 型表示，同时要求表示中的平移因子至多含两个素因子（P₂）。对 h=k=2 的特例，成功表示产生素数 p 与 p+2 为 P₂ 的 Chen 型孪生素数对。终端的例外集规模是 O(X^(1-delta))，而允许目标在相应模类中有正密度，因此存在无穷多个成功目标；这是对 Chen 型孪生素数弱化的真实逻辑蕴含。

它仍不证明孪生素数猜想：P₂ 不等于素数，且没有把 p+2 从半素数扩大到素数。该结论应标为“Goldbach 型终端兼有 Chen 型孪生素数弱化”，不能标为孪生素数突破。源码入口分别见 [ChenCoprimeShiftProducts.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean) 和 [ChenPairAdmissibleShifts.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean)。

## 反射 Liouville：Corrádi--Kátai 方向的最高优先级候选

KcTargetThm15TwoLiouville 的终端声称：在存在统一 Dirichlet L 函数零点自由半平面参数的条件下，对任意 delta>0，存在 N0，使所有 N>=N0 都有

    |sum_{0 <= n < N} lambda(n) lambda(N-n)| <= delta * N.

这与全 N 的反射二点 Liouville 相关形式一致，可作为 Corrádi--Kátai 二元 Liouville 方向的重大候选部分结果；KcTargetThm15TwoMoebius 给出对应的 Möbius 线。它不是通常固定移位 Chowla，因为第二个变量是 N-n；也不是孪生素数结论，因为没有把反射相关转成素数或 von Mangoldt 卷积正性。

必须保留条件和审计边界：终端显式保留零点自由假设，且本阶段没有在固定上游提交上完成全量 Lean/Lake 构建、传递 #print axioms 或逐行解析数论复核。工具库的 P04-fixed-N-moebius-and-reflected-chowla 仍记录为 open-route；上游源码声称已经跨过该障碍，但目前只能标为“待独立认证的重大候选”，不能直接把 P04 改写为已解决。相关入口见 [KcTargetThm15TwoLiouville.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/KcTargetThm15TwoLiouville.lean) 和 [KcTargetThm15TwoMoebius.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/KcTargetThm15TwoMoebius.lean)。

## lambda(p+2)、Chowla 与奇偶障碍

ShiftedPrimeSquareLayers 的固定奇数平方层终端在 d=1 时声称

    sum_{p <= X, p prime} mu(p+2) = o(pi(X)).

LiouvilleShiftedPrimes 再用平方因子分解声称

    sum_{p <= X, p prime} lambda(p+2) = o(pi(X)).

这确实是素数平移 p+2 上的奇偶统计，接近 Hardy--Littlewood--Chowla 型模型，也触及孪生素数筛的奇偶障碍。TwinPrimes/LiouvilleShiftTwoMoments 还复用平方层分析助手，并给出区间、同余类和阻尼分层的 pi(X)/log log X 级误差。

逻辑边界必须保留：lambda(p+2)=-1 同时包含 Omega(p+2)=1,3,5,...，所以不能识别为 p+2 为素数；而 o(pi(X)) 或 pi(X)/log log X 级误差也没有达到孪生素数集合预期的 pi(X)/log X 稀疏尺度。这个结果没有推出孪生素数，也没有推出 Chen 型结论。

通常二点 Chowla 是整数全序列上的乘积相关 sum_{n <= X} lambda(n) lambda(n+h)，与此处素数子序列上的单因子 lambda(p+2) 不同。GouReciprocalRatiosChowla 保留 reciprocal-ratios 和零点自由带等前提，因此只是条件归约；本轮没有发现该终端被 Goldbach 主链消费。相关入口见 [ShiftedPrimeSquareLayers.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/ShiftedPrimeSquareLayers.lean)、[LiouvilleShiftedPrimes.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/LiouvilleShiftedPrimes.lean) 和 [GouReciprocalRatiosChowla.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/7000415504280c6fe46b4a8e6153e8fc313155f2/lean/Conjectures/Goldbach/GouReciprocalRatiosChowla.lean)。

## 真实共享工具，但不是新的猜想突破

- AlpogeLiuChenDirectPrimitiveCharacterExplicitBound 在 primitive Dirichlet zero-line 条件下给出字符和的显式上界，是 Chen/Goldbach 筛法的技术输入，不是完整 Chen 定理，也不直接给出孪生素数。
- AlpogeLiuChenPositiveSwitching 给出源项、P₂ 计数和误差项之间的正切换不等式，是 Chen 筛的中间引理。
- AlpogeLiuChenSieveDensityPrimeProductFloor 给出筛密度乘积的显式下界，是筛常数输入。
- AlpogeWangShortSideTwoPrimeTwist 在 Dirichlet GRH 下控制带字符扭曲的双素数短边和，支持 Goldbach 解析路线，但没有孪生素数或 Polignac 结论。
- AlpogeWangSingletonReflectionPseudorandomObstruction 的反射支撑互斥和 Fourier 误差是奇偶障碍的组合工具，不是 Chowla 证明。
- MoebiusGoldbachComplement 的反射相关 mu(n)mu(H-n) 与 lambda(n)lambda(H-n) 确实被 BinaryChowla 和若干 KcOmega 工具路线消费；这是 Goldbach 反射卷积与乘性函数奇偶工具之间的真实依赖关系，但 H-n 是反射变量，不是固定移位 n+h，也没有自动给出素数卷积正性。

这些条目与 Goldbach 主线的关系是技术复用或条件输入；不能仅因命名和目录位置把它们升级为跨猜想成果。

## 其他著名猜想的部分结果或条件归约

### Erdős--Rankin 与归一化素数间隔

Fgkmt2018ErdosLargePrimeGaps 给出归一化大素数间隔的经典 Erdős--Rankin 型下界；这是已知结果的形式化入口，没有证据显示它由二元 Goldbach 顶层终端推出或被其消费。

同一增量中 Maynard 素数簇入口给出 RH/GRH 条件下的有界间隔或 m+1 个素数结论，但没有固定间隔为 2，不能写成孪生素数或 Polignac 猜想。

前一增量已核对的 Merikoski 入口给出归一化相邻素数间隔极限点集合的四点结构和有界空档；它是 Erdős 素数间隔极限点猜想的经典部分结果形式化，并实际调用仓库的 GRH 误差工具，但没有显示被二元 Goldbach 顶层消费。

### Legendre、n²+1 与 Chowla 的条件路线

GouRatiosLegendreChebyshev 在 RH 和定量 reciprocal-ratios 假设下给出连续平方区间的 Chebyshev 渐近。若另行处理素数幂污染，可转成 Legendre 猜想的条件结论；假设没有在该终端内消去，所以不是无条件解决。

GouRatiosQuadraticPrimes 在比值平均、解析函数族和零点条件下给出 Lambda(n²+1) 的渐近；它仍不是无条件证明 n²+1 有无穷多个素数值，也没有 Goldbach 主链消费者。

### Erdős--Szemerédi

ErdosSzemeredi1983SumProductPowerGain 给出 max(|A+A|,|AA|) >= c |A|^(1+1/4) 的经典 5/4 级别下界。它是 Erdős--Szemerédi 猜想的已知部分结果形式化，但当前依赖指向 Elekes 的经典结果，未发现被 Goldbach 终端实际调用，也不应称为本仓库对该猜想的新突破。

## 经典结果、独立主题和应排除的误读

- BakerHarman1998ShiftedPrimeLargestFactor0Part677 是 shifted-prime 最大素因子经典结果的形式化。
- Halasz1968MultiplicativeMeanValueZero 是带素数发散条件的 Halasz 型均值趋零结果；它没有消除 Chowla 所需假设。
- SatheSelberg1954KAlmostPrimesAsymptotic 是 k-almost-prime 渐近的经典形式化。
- Apery1978Zeta3Irrational 和 Hermite1873TranscendenceOfE 是已知定理形式化，与 Goldbach 没有实际依赖关系。
- Robin1984DivisorSumUnconditionalUpperBound 保留正误差项，不能推出 Robin 判据或 RH。
- R32ErdosFuchs 的点态不可能性陈述不是经典 Erdős--Fuchs 猜想本身。
- Erdos1935TotientPreimagePowerMultiplicity 只给出无穷多个高重数的 phi 值，不能推出 Carmichael 猜想所要求的每个非空纤维都有非平凡重复；其入口还保留 GRH 强度的 AP 误差输入。
- SmoothGapTwoMassToDyadicTwins 把已经假设的孪生素数支撑质量换成计数下界，输入质量没有被证明。

## 依赖与审计边界

本阶段做了最新增量的文件范围、终端陈述、选定调用关系和定义量词审读；没有运行上游全量 Lean/Lake 构建、传递 #print axioms、完整数学证明重构或全面文献优先权审查。因此“声称”与“已认证”必须区分。报告结论可以支持：至少有两类真实跨猜想部分结果（Chen 型孪生素数弱化、Erdős 素数间隔极限点经典部分），以及若干条件归约和共享工具；不能支持“仓库已证明孪生素数、通常 Chowla、Legendre 或 n²+1 素数猜想”。

本报告是阶段性增量，不宣称覆盖抓取后上游 main 的新提交；后续若快照继续变化，应以新的提交号重做增量审计。
