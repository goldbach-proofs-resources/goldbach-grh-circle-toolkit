# Goldbach 仓库跨猜想审计阶段报告：d7aeeb07

日期：2026-12-10（Asia/Shanghai）
审计对象：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)，固定上游提交 [d7aeeb079989f15f4c1c62f3c3bcd0ec3a0a1030](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d7aeeb079989f15f4c1c62f3c3bcd0ec3a0a1030)，提交时间 2026-12-10 07:47:11 UTC。
本阶段新增审计范围：dd8c7caf214c13b256043e40380c4c010b63e95d 至该快照；GitHub 比较接口报告 32 个提交、88 个新增/变更路径。前一增量报告固定在 [dd8c7caf 阶段](./2026-12-10-goldbach-cross-conjecture-followup-dd8c7.md)。

## 判定标准

本审计问的是数学命题之间的实际关系，而不是文件名是否“像 Goldbach”。只有在终端结论能推出另一猜想或其明确弱化，或者依赖图能证实该定理被 Goldbach 主线实质调用时，才称其为另一著名猜想的组成部分。经典结果形式化、条件工具、共享 import、同目录归档及仅有技术相似性，分别标注，不升级为新猜想突破。

## 本阶段重点核对

### Tao 的对数平均二点 Chowla 定理

入口：[Tao2016LogAveragedTwoPointChowla.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d7aeeb079989f15f4c1c62f3c3bcd0ec3a0a1030/lean/Conjectures/Goldbach/Tao2016LogAveragedTwoPointChowla.lean)。终端量化互不成比例的两个线性形式 a₁n+b₁、a₂n+b₂，结论是 Liouville 二点乘积按 1/n 加权的和为 o(log x)。文件说明将其归约到等差数列上的位移相关，并调用 tao2016_chowla_ap。

这是通常 Chowla 二点相关的对数平均版本，数学内容明确属于 Chowla 方向；但它不推出每个固定非零位移的无权相关趋零，也不等同于完整 Chowla 猜想。此前的固定移位/GRH 平均版本和反射相关仍须分开：这里是对数权平均线性形式，不能直接解释成 λ(n)λ(N−n) 素数卷积正性。新入口未见由本轮文件证明其进入 Goldbach 顶层结论。它应被记录为重要已知定理的形式化主张；外部文献优先权与本地 Lean 传递公理状态未在本审计中独立认证。

### Green 的移位素数差集稀疏界

入口：[Green2024SarkozyShiftedPrimesPowerSaving.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/d7aeeb079989f15f4c1c62f3c3bcd0ec3a0a1030/lean/Conjectures/Goldbach/Green2024SarkozyShiftedPrimesPowerSaving.lean)。终端断言若 A ⊆ [1,N] 且对任意素数 p 不含差为 p−1 的两元素，则 |A| ≤ C N^(1−c)。这是素数平移差集的幂节省稀疏性结论，和 Sárközy 型差集问题有结构联系；不等于 Goldbach 或孪生素数结论。主文件从内部 GreenPrimeAssembly.shifted_prime 提取该估计。本轮没有完成对 2024 原论文的量词、常数及证明同一性核验，也未确认其被 Goldbach 顶层主定理消费，故保留“源码定理主张/待独立核验”。

### Linnik ABC 移位条目

LinnikAbcManyQuadraticShifts 与 LinnikAbcSingleShiftOddSupport 显式以 ABC 型 radical 上界作为前提，推出模 4 为 2 的目标范围内的素因子/平方自由支持结论；配套 LinnikSingleShiftPairwiseOddRamification 给出关于 u−2^i 的 gcd 整除和 radical 乘积分解。它们是条件推论和算术结构引理，不能写作 ABC 的证明，也不能仅凭名称声称已解决二次多项式素数值猜想。其是否导入 Goldbach 主要证明链，尚无本阶段确认的消费者证据。

### 其余有代表性的新增模块

| 模块 | 与著名问题的精确关系 | 本阶段结论 |
|---|---|---|
| PrimeProductRectangleEnergy | 特定两段素数集乘积集合上的加法能量上界；可作筛法/加法组合工具 | 技术性候选；尚未证明是某开放猜想的组成部分或 Goldbach 终端消费者 |
| AlpogeLiuChenTwinLocalSelbergDenominatorFloor | Selberg 筛局部模型中的平方自由权重和下界 | 筛法支撑估计；不蕴含孪生素数，消费者关系未确认 |
| WeakChenSmallFactorSupportFibres | Chen 型分解中带小因子限制的纤维计数上界 | 计数支撑引理；不提供表示存在性，单独不构成 Chen 定理 |
| Dvir2009FiniteFieldKakeyaLowerBound | 有限域 Kakeya 集大小下界的经典结果 | 已知定理形式化主张，不是新猜想突破 |
| HalesJewett1963CombinatorialLines、Alon1999CombinatorialNullstellensatz、ChevalleyWarning1935PolynomialZerosModP | Ramsey/加法组合与有限域多项式方法经典结果 | 形式化经典结果；没有发现 Goldbach 顶层调用证据 |
| Khinchin1924MetricDiophantineApproximation、Gallagher1961MetricApproximationZeroOneLaw | 度量丢番图逼近/零一律经典方向 | 形式化或推导关系；不是 Goldbach 推进证据 |
| Lindemann1882TranscendenceOfPi | π 的超越性经典定理 | 经典结果形式化；与 Goldbach 主证明无已证联系 |
| Minkowski1896LinearFormsTheorem、NagellLutz1935EllipticCurve3TorsionIntegrality | 几何数论及椭圆曲线扭点经典结果 | 经典结果形式化；无已证 Goldbach 消费者 |
| TuranKubilius1956AdditiveFunctionVariance | 加性函数方差定理 | 经典概率数论工具；无已证主线消费者 |

上述表格是本阶段从新增路径中挑选的数学上有辨识度入口，不是 88 个文件逐个证明重构。报告未把其文件路径归属、标题或自述代替精确数学/来源核验。

## P1100 候选的跟踪状态

上一阶段的 [Erdős P1100 入口](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dd8c7caf214c13b256043e40380c4c010b63e95d/lean/Conjectures/Erdos/P1100.lean) 声称：对有 k 个不同素因子的平方自由数，按序相邻且互素的约数对数最大值 g(k) 满足最终指数下界 r^k < g(k)，其中 r > (1+√5)/2。源码可读到从权重子集族、素数乘积排序到 g(k) 的组装链；因此它是另一个值得严肃核验的 Erdős 约数问题候选。它位于 Conjectures.Erdos，不是已证的 Goldbach 组件。本阶段没有独立证明其优先权、数学正确性或完整 Lean 闭包有效性，不能发布为已确认新成果。

## 阶段裁决

截至固定快照 d7aeeb0，本阶段辨认出一项数学关系明确的 Chowla 平均型结果，以及若干经典定理形式化和条件/筛法工具；没有取得证据证明新增结果已经构成 Goldbach 主证明中对另一未解著名猜想的关键、经独立验证的组成部分。Green 移位差集和 P1100 是应优先做文献与独立证明审查的候选；Linnik 条目必须保留 ABC 前提；Tao 条目必须保留“对数平均”量词。

本报告不宣称“全仓库每个证明均已逐条审定”。可确认的全库工作层级仍是固定树/路径与源码扫描、声明入口筛查、重点候选阅读；全部证明逐行重构、全量 Lean 构建、传递公理审计和逐项外部新颖性核对没有完成。跨领域入口被放在 Goldbach 命名空间也不证明它们被 Goldbach 端点使用。此前关于 Chen 型孪生素数弱化、λ(p+2) 素数采样与普通 Chowla 的差异、反射二点相关的结论维持原审计等级。

## 方法与复核边界

- 比较范围：dd8c7caf...d7aeeb0，GitHub compare 返回 32 commits / 88 changed paths；通过 GitHub API 读取了代表性新增入口的完整顶层声明和源码片段。
- 重点核对了 Tao 对数平均 Chowla、Green 移位素数差集、ABC 条件移位结果、PrimeProductRectangleEnergy、Selberg 分母界和 Weak Chen 纤维界。
- 本地缺少该上游快照的完整工作树；本轮没有运行上游 Lean/Lake 构建或 #print axioms。未声称完成 88 个新增文件的语义审计，也未声称完成全库全部定理的新颖性审查。
- 依赖图结论只在可查明的入口直接依赖范围内成立；“未确认消费者”不等于数学上永远无用。
