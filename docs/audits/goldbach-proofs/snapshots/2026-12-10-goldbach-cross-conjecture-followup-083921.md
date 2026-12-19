# Goldbach 仓库跨猜想增量审查：08392168 阶段报告

日期：2026-12-10（Asia/Shanghai）

本报告审查 CGandGameEngineLearner/goldbach-proofs 在前一审计点
095aa9b7b33305c1604e822dc3010da2e23e7f36 之后新增到
08392168f420cf88f9412d7c19bd0c7c828a5151 的内容。该增量包含三组顶层
模块和其支持文件；此前快照的结论见
[阶段三报告](../2026-12-10-goldbach-cross-conjecture-stage3.md)、
[700041 增量报告](./2026-12-10-goldbach-cross-conjecture-followup-700041.md)
及 [反射 Chowla 阶段报告](../2026-12-10-reflected-chowla-stage.md)。

## 审查标准

只有在以下两种情形之一成立时，才把条目列为“另一个著名猜想的组成部分”：

1. 顶层命题可以明确推出该猜想或其经典弱化；
2. 导入图显示该结果被 Goldbach 主终端实际调用，并且调用对最终数学结论有实质作用。

同名、同目录、单纯 import、已知定理的形式化、保留 GRH/零点在线假设的条件工具，分别记录为关联、形式化移植或条件归约，不升级为新的猜想突破。

## 本轮新增的三个终端

### 1. Matomäki–Radziwiłł–Tao：平均 Chowla 方向的 GRH 条件形式化

入口文件 [MatomakiRadziwill2016ShortIntervalsAndMrtChowla.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08392168f420cf88f9412d7c19bd0c7c828a5151/lean/Conjectures/Goldbach/MatomakiRadziwill2016ShortIntervalsAndMrtChowla.lean) 的顶层命题包含两部分：

- 对 Möbius 函数的短区间平方均值，在区间起点 x 上取平均后趋于任意给定的 ε；
- 对任意固定阶数 k，对移位元组 h : Fin k → Fin ⌊H⌋ 求和的 Liouville 乘积相关，给出 C·(log log H / log H)·H^k·X 的界。

第二部分在 H 趋于无穷时是平均 k 点 Chowla 型消去；它不是固定位移的无权 Chowla，也不是反射相关 λ(n)λ(N−n)，因此不能直接变成强哥德巴赫或孪生素数结论。更关键的是，入口证明直接调用 Mr2016.main_of_grh LFunction_eq_zero_re；MainProof.lean 将输入标成 GRH := DirichletLZerosOnLine。所以本轮应归类为“已知平均 Chowla 方向的 GRH 条件形式化”，不是无条件新突破。

本轮导入图没有发现该终端被其他 Goldbach 顶层定理消费。

### 2. Gallagher：素数加有限个二幂的密度一表示

入口文件 [Gallagher1975PrimesPlusPowersOfTwoDensityOne.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08392168f420cf88f9412d7c19bd0c7c828a5151/lean/Conjectures/Goldbach/Gallagher1975PrimesPlusPowersOfTwoDensityOne.lean) 声称：对每个 ε>0，存在固定的 K，使充分大的 N 中至少 (1−ε)N 个整数可以写成一个素数加上至多 K 个二的幂。

这是 Gallagher 经典密度一结果的形式化，支持部分复用 GRH Linnik-5 估计和 LFunction_eq_zero_re。它是 Goldbach 邻近的加性表示定理，但没有给出两个素数的表示，不能推出弱/强哥德巴赫、孪生素数、Chowla 或 Legendre 猜想。该终端同样没有被其他新增 Goldbach 终端消费。

### 3. Alpoge–Liu–Chen：平滑素数特征级数的 GRH 工具

入口文件 [AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08392168f420cf88f9412d7c19bd0c7c828a5151/lean/Conjectures/Goldbach/AlpogeLiuChenGrhSmoothedPrimitivePrimeSeries.lean) 的顶层假设 ZeroLine：所有非主原始 Dirichlet 特征的 L 函数零点位于临界线，并据此构造平滑素数特征级数的解析延拓和显式范数上界。

这是一个带 GRH 型前提的显式公式/解析工具，不是 GRH 的证明，也不是完整 Chen 定理或 Goldbach 终端。新增导入图没有发现外部消费者，因此只能记为条件支持工具。

## 与此前高价值候选的关系

### KcShiftProp95ShortIntervalPerMultiplier

此前增量中的 [KcShiftProp95ShortIntervalPerMultiplier.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/08392168f420cf88f9412d7c19bd0c7c828a5151/lean/Conjectures/Goldbach/KcShiftProp95ShortIntervalPerMultiplier.lean) 给出对偶数 N、许多由小素数乘积形成的 multiplier a，对 p−N=a q 的加权素数对计数作奇异级数近似。它确实位于 Hardy–Littlewood/Dickson 型素数对估计的结构附近，并与 Goldbach 的双线性/筛法路线共享技术语言；但量词是对一族 a 的总和，不能抽出固定 a=1 的孪生素数或 Polignac 结论。其证明通过 FrozenBridge 收口，仍应保留“源码主张，待独立内核和数学复核”的标签。

### 反射 Liouville 与 Corrádi–Kátai 方向

KcTargetThm15TwoLiouville/KcTargetThm15TwoMoebius 仍是当前最值得独立认证的跨猜想候选：其终端声称在零点自由/GRH 型输入下控制 Σ_{n<N} λ(n)λ(N−n) 及 Möbius 对应量。它属于 Corrádi–Kátai 反射二点方向，不是通常固定移位 Chowla，也没有把相关估计转换成素数卷积的正性。工具库的 P04 仍应保持 open-route。

### 已确认的真实跨猜想部分结果

- Chen 型 Goldbach 终端给出“无穷多个素数 p 使 p+2 至多有两个素因子”的 Chen 型孪生素数弱化；不能升级为孪生素数猜想。
- Merikoski/Maynard/Fgkmt 等入口提供 Erdős–Rankin 素数间隔极限点、RH/GRH 条件下的有界间隔或经典大间隔结构；不能写成孪生素数、Polignac 或 Legendre 的解决。
- λ(p+2)、μ(p+2) 的素数采样奇偶统计是 Hardy–Littlewood–Chowla 模型的一部分，触及筛法奇偶障碍，但不等于普通整数二点 Chowla，也不识别 p+2 为素数。

## 阶段裁决

截至 08392168：

1. 本轮新增内容没有发现新的无条件著名猜想突破；
2. 新增 MR/MRT 终端确实是 Chowla 方向的组成型结果，但源码只在 GRH 输入下形式化，且是移位平均版本；
3. Gallagher 和 Alpoge–Liu–Chen 分别是经典加性表示结果与条件解析工具，不应升级为开放猜想的解决；
4. KcShiftProp95 与反射 Liouville 仍是需要优先独立认证的候选，但当前证据不足以修改工具库的开放路线或宣布孪生素数、通常 Chowla、强哥德巴赫、Legendre、n²+1 素数猜想已被证明。

## 复核边界

本报告核对了最新提交的文件范围、顶层量词、显式假设和增量导入图；没有把上游全量 Lean/Lake 构建、传递 #print axioms、逐行数学重构或文献优先权审查冒充为已完成。报告中的“形式化/声称”与“独立认证”严格分开。
