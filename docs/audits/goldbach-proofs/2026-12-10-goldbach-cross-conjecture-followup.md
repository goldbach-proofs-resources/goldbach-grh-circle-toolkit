# 哥德巴赫仓库的跨猜想关联：阶段补审

日期：2026-12-10。主审快照：[54c2525ca22e84912cb029c2290aa0f377c67bc6](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/54c2525ca22e84912cb029c2290aa0f377c67bc6)。Toolkit 先前的全量静态审查固定在较早的 3e5fd9e；本文是独立补审，不改写旧报告的快照范围。

## 判定口径

把“在推进 Goldbach 的同时构成另一著名猜想的一部分”限定为有明确数学蕴含，或证明依赖图显示跨主题工具确实被 Goldbach 型路线调用。相同关键词、同一目录、单纯 import，以及仍保留强假设的独立结果，分别标为主题关联、导入关系或条件归约，不混称为实际推进。

## 最强的双重结果：Goldbach 型表示蕴含 Chen 型孪生素数弱化

### ChenCoprimeShiftProducts

[固定快照源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/ChenCoprimeShiftProducts.lean#L37617)。终端声称：充分大的每个 dyadic 区间 [X,2X] 中，对满足 `n mod 6 = 4` 的目标，除至多 C X^(1−δ) 个例外外，都可写成 n=p+q，p、q 为素数，且 p+2、q+2 各至多有两个素因子，并满足互素条件。

因为 X^(1−δ)=o(X)，区间中存在成功目标。表示中至少一个 r∈{p,q} 随 X 无界增长，而 r+2 至多有两个素因子。故终端蕴含无穷多个 Chen 型孪生素数对：将 p 与 p+2 同为素数放宽为 p+2 至多有两个素因子。这是真实的逻辑蕴含；它没有证明 p+2 必为素数，因而不等于孪生素数猜想。源码还调用 TwinPrimes 的 PowerCount 辅助工具，但没有证据表明该终端已被二元 Goldbach 主定理调用。

### ChenPairAdmissibleShifts

[固定快照源码](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/ChenPairAdmissibleShifts.lean#L5831) 对固定可容许偶移位给出几乎处处的双素数表示，且两侧移位各至多有两个素因子。取 h=k=2 后，可容许目标仍有正密度；O(X^(1−δ)) 例外界给出无穷多个成功目标，因而也蕴含 Chen 型孪生素数弱化。该终端没有证明孪生素数本身，也未发现它被其他 Goldbach 顶层终端消费。

## 素数移位奇偶统计：相关，但没有筛后素性结论

[ShiftedPrimeSquareLayers](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/ShiftedPrimeSquareLayers.lean#L36570) 对固定奇数 d 声称 Möbius 平方层消去；取 d=1 得到 Σ_{p≤X} μ(p+2)=o(π(X))。这是 Hardy–Littlewood–Chowla 素数移位 2 的单因子特例。源码将路线归于 Lü、Wang、Wu 的 [arXiv:2610.20242v2](https://arxiv.org/abs/2610.20242v2)，不应称为本仓原创发现。

[LiouvilleShiftedPrimes](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/LiouvilleShiftedPrimes.lean#L490) 用 λ(m)=Σ_{d²∣m} μ(m/d²) 组合平方层，声称 Σ_{p≤X} λ(p+2)=o(π(X))，即沿素数取样时 Ω(p+2) 奇偶渐近平衡。TwinPrimes/LiouvilleShiftTwoMoments 另声称区间、同余类、平方层与 t^Ω 阻尼下的统一估计，误差至多 ε·π(X)/loglog(X+16)，模数和层参数受对数级限制。该版本有阻尼和分层，但终端外部权重取 1，不是任意外部权函数估计；它复用平方层分析助手，但未发现直接调用 LiouvilleShiftedPrimes 的最终定理。

这些统计触及孪生素数筛法的奇偶障碍，但 λ(p+2)=−1 包含 Ω(p+2)=1,3,5,…。结果没有分离 p+2 为素数，也没有在孪生素数稀疏筛选集上建立所需相对消去，故不能据此宣称已证明孪生素数或推出 Chen 结果。

## 通常 Chowla 的区别与外部状态

通常二点 Chowla 研究整数全序列的乘积相关 Σ_{n≤X} λ(n)λ(n+h)；本仓上述结果研究素数子序列上的单因子 λ(p+2)，二者不是同一命题。[GouReciprocalRatiosChowla](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/54c2525ca22e84912cb029c2290aa0f377c67bc6/lean/Conjectures/Goldbach/GouReciprocalRatiosChowla.lean#L17) 给出整数二点 Chowla 的条件归约，但保留定量 reciprocal-ratios 与零点自由带假设；未发现该终端被 Goldbach 主链调用。

截至 2026-12-10，普通二点情形另有外部预印本进展：OpenAI 于 2026-09-24 发布的[预印本](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026)声称证明并提供 Lean 形式化；Lichtman 的 [arXiv:2611.28392v1](https://arxiv.org/abs/2611.28392) 给出固定非零移位的定量对数节省界，称二点情形已解决，并报告 μ(p+2) 的更强定量界。这些是外部预印本主张，本审查没有独立复核论文证明或内核证书。它们不把仓库的 λ(p+2) 变成整数二点 Chowla，也不补出筛后孪生素数结论。Lichtman 文中称 k≥3 的更高点数问题仍开放。

## 条件归约与实际共享工具

- GouRatiosLegendreChebyshev 在 RH 与定量 Ratios 假设下推出 Legendre 猜想的素数区间结论；假设未由该终端消去，也未见 Goldbach 消费者。
- GouRatiosQuadraticPrimes 在强比值平均、解析族和零点条件下给出 n²+1 的素数加权渐近；它不单独推出无穷多 n²+1 为素数，也未见 Goldbach 消费者。
- MoebiusGoldbachComplement 的反射相关 μ(n)μ(H−n) / λ(n)λ(H−n) 与固定移位 Chowla 不同。导入图显示它实际进入 BinaryChowla 和若干 KcOmega 工具路线，是共享的算术奇偶工具；但它本身不推出二元 Goldbach，仍缺把反射相关转成素数卷积正性的桥梁。
- 三元 Goldbach、Vinogradov 均值、Green–Tao、Lehmer、Frankl、ζ 奇值与 Wilf 等入口主要是经典结果形式化或独立主题。同处 Goldbach 命名空间不代表它们构成二元 Goldbach 的新证明。

## 审计范围与限制

54c2525 快照共 53,396 个路径、48,848 个 Lean 文件；覆盖矩阵记录 1,219 个终端陈述源码审读、22 个选定证明组合追读，另对 461 个新增 Lean 文件核验路径和 blob。这些数字表示审查范围可追踪，不表示逐条证明已通过 Lean 内核验证。本阶段未完成全库 Lean/Lake 构建、传递公理审计、完整数学证明审稿或全面优先权检索。


## 最新增量补审：Erdős 素数间隔极限点部分结果及其他显眼候选

上游 `main` 的固定增量为 [`a4ea9fc646c914d30d843a0a8ace95190bf8cbe9`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9)，相对 `54c2525ca22e84912cb029c2290aa0f377c67bc6` 增加 43 个提交、227 个文件，其中 31 个是 `lean/Conjectures/*/*.lean` 直接入口。以下只针对新增入口及支持链作定点审读，不能代表 227 个文件逐一数学审查。

### 一项确切的其他猜想部分结果：Erdős 归一化素数间隔极限点

新增的 [`Merikoski2020NormalizedPrimeGapLimitPoints4tuple`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020NormalizedPrimeGapLimitPoints4tuple.lean#L4) 声称：任取四个严格递增实数，六个两两正差中至少一个可由任意大的相邻素数间隔 `(q-p)/log p` 任意逼近。因此，对任意 `t>0`，取四点 `0,t,2t,3t` 可推出 `{t,2t,3t}` 至少一个属于归一化相邻素数间隔的有限极限点集合 `L`。新增的 [`Merikoski2020BoundedGapsBetweenPrimeGapLimitPoints`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020BoundedGapsBetweenPrimeGapLimitPoints.lean#L69) 进一步给出常数 `C>0`，使每个 `[T,T+C]`（`T≥0`）都含有 `L` 的元素。这是“`L=[0,∞)`”这一 Erdős 素数间隔极限点猜想的明确部分结构结果；但不证明每个给定 `t` 都在 `L`，不证明素数间隔本身有界，也不推出孪生素数或 Polignac 猜想。对应数学结果见 Merikoski 的[论文预印本](https://arxiv.org/abs/1811.03008)与[期刊记录](https://doi.org/10.1112/jlms.12314)，属于经典结果的形式化路线，不是本轮审查发现的新定理。

这项结果与本仓库数论工具的关系有实际调用证据：[`GrhConv.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020NormalizedPrimeGapLimitPoints4tuple/GrhConv.lean#L17) 定义 `grh_prog_error` 时显式调用 `Goldbach.GrhProgressionError LFunction_eq_zero_re`；[`FourBlockSieve.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Merikoski2020NormalizedPrimeGapLimitPoints4tuple/FourBlockSieve.lean#L1279) 在核心存在性证明中取得该 GRH 误差界，并在筛法上下界中使用。因此这里确认的是“仓库 GRH 工具 → 四块筛 → Erdős 猜想的经典部分结果”这条复用链；并没有证据显示 Merikoski 终端被二元 Goldbach 顶层定理消费，也没有独立复核 GRH 全部传递依赖或公理闭合。

### 其他醒目新增项的边界

- [`SmoothGapTwoMassToDyadicTwins`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/TwinPrimes/SmoothGapTwoMassToDyadicTwins.lean#L5) 假设孪生素数支撑上的加权质量至少 `cX`，再推出 `(X,2X)` 中孪生素数对数至少 `cX/log²(2X+2)`。它将已有质量假设换成计数下界，没有证明输入质量；当前陈述也未要求权函数可微或光滑。
- `KcTwoFixedShiftsSamePrimeCofactor` 只将单一偶移位结论用于两个不同移位，并以异常集并集得到联合结论；这不推出孪生素数或二元 Goldbach。
- [`Robin1984DivisorSumUnconditionalUpperBound`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a4ea9fc646c914d30d843a0a8ace95190bf8cbe9/lean/Conjectures/Goldbach/Robin1984DivisorSumUnconditionalUpperBound.lean#L158) 的上界仍带正的 `(6483/10000)n/log log n` 误差，不能推出 Robin 判据要求的严格不等式，因而不能据此宣称 RH。新增 Sanders–Kelley–Meka 终端是已知 Roth 三项等差数界的定量推论；Zsigmondy、Sylvester–Schur 是经典定理形式化；`SquareSumAxesPrimeRepresentation` 是计数恒等式，均未找到 Goldbach 主证明消费者。

本次新增端点的另一份详细抽查矩阵见本地并行审查记录；这里只保留影响跨猜想结论的定点结果与源码锚点。

所有结果均是对源码终端和选定依赖的审读；本报告不认证上游 Lean 证明内核、完整依赖链或数学优先权。
