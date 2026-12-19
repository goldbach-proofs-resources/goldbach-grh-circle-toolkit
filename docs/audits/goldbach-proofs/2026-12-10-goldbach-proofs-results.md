# goldbach-proofs 成果审查：固定快照总结

日期：2026-12-10（Asia/Shanghai）。审查对象：[CGandGameEngineLearner/goldbach-proofs 固定快照](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2)，提交 `3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2`。本报告不随上游 main 自动更新。

## 结论与使用方式

除用户此前已知的 RH/GRH 和 Corrádi–Kátai 相关结果外，本轮最值得安排独立验证的是一般 Boolean 矩阵的 **Log-rank 单色矩形界（指数 0.49999）**，以及 **n²+1 的素因子指数 1.324**。前者有具体的公开比较对象；后者具有清晰的数论意义，但尚未完成文献新颖性对照。二者均应称为“源码中陈述的高价值复核候选”。

本轮证据不足以宣布另一个重大开放猜想已经解决，也不足以宣布最佳纪录或优先权。已有成果的形式化、构造族内部最优性、条件归约和证明方法障碍都具有独立用途，下文分别说明。此前已知两项仅作为审查范围的背景，本报告不重新认证它们。

## 是否检查了全部内容

**全量文件路径普查和静态源码扫描已经完成；全部数学内容的逐条审定尚未完成。** 全库扫描覆盖率、固定树文件分布和信号计数由机器生成证据保存，不把文本声明条目当作独立原创定理数量：

- [覆盖与方法说明](2026-12-10-goldbach-proofs-results/coverage.json)：固定树清单、逐路径读取及 Git blob SHA-1 核对、未完成的验证层级，以及大表的本地证据摘要哈希。
- [静态扫描汇总](2026-12-10-goldbach-proofs-results/source-scan.json)：全库及各目录的自动计数。
- [候选入口及依赖清单](2026-12-10-goldbach-proofs-results/candidate-sources.json)：重点入口 blob、Log-rank 和 LpfNext 的仓库内部 import 闭包、外部比较来源。

| 审查层级 | 本轮状态 | 能够支持的结论 |
| --- | --- | --- |
| 固定 Git 树枚举 | 完成 | 文件和目录没有因抽样而遗漏 |
| 全量 blob 读取与哈希核对 | 完成 | 扫描输入对应指定提交 |
| Lean 文本、import、占位等信号扫描 | 完成 | 提供筛查线索；不是 Lean 语法分析或内核检查 |
| 主定理及关键连接的数学阅读 | 重点候选完成 AI 审读 | 判断陈述强弱、显式前提和可能意义 |
| 全部证明逐行重构及全库新颖性比较 | 未完成 | 不能声称已审定所有数学成果 |
| 固定项目全量 Lean 构建及传递公理审计 | 未执行 | 不能据本报告认证所有定理有效 |

静态扫描先启发式去除注释和字符串，再提取声明头、import 与选定词法信号；它不是 Lean parser。`lean/Conjectures` 中未命中该扫描器追踪的显式 `sorry`、`admit`、`axiom`、`unsafe`、`implemented_by`、`native_decide`、`run_tac` 信号。仓库其他区域存在信号，尤其迁移依赖和测试；应逐个判断其角色，不能由此判定整个仓库不可信。同样，局部未命中也不能证明传递导入闭包不含额外公理。`set_option` 本身不是不可靠证明的证据；本轮未穷尽检查其值或所有可能的元编程行为。

## 优先候选一：Log-rank 单色矩形界

入口：[ImprovedGeneralRectangleExponent.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/LogRank/ImprovedGeneralRectangleExponent.lean#L29767)，定理 `Conjectures.LogRank.ImprovedGeneralRectangleExponent`。

源码最终陈述：存在统一 C>0，使任意非空有限 0–1 实矩阵 M，实秩 r≥1，都有单色矩形 A×B，满足

$$\frac{|A||B|}{mn} \ge 2^{-C r^{0.49999}}.$$

最终主定理没有外部 `stable` 假设。中间 `claimedRootFromThirdPremise` 有该参数，但末尾明确用同文件的 `stable_sign_factorization_impossible` 消去；不能只读中间定理便判为条件结论。仓库内部闭包为主文件及其直接 Cuts 依赖，清单见证据 JSON；外部 Mathlib/Lean 环境未另行公理审计。

[Google Research 的 CogentIC 官方说明（固定版本）](https://github.com/google-research/google-research/blob/ff7ba34ff3028a22bd7ff3b7a89b6fdcc306b690/cogentic_research_papers/logrank_conjecture/README.md)公布的矩形界指数是 1/2−5×10⁻⁶，即 0.499995。因此，**若本仓库陈述通过独立内核复核且数学解释一致，0.49999 在渐近指数上强于该说明公布的 0.499995**。这里只比较矩形面积界；Google 说明还陈述了通信复杂度界。

这不是完整 Log-rank 猜想所需的 polylog(rank) 通信复杂度结论。我们没有独立验证两边的完整证明、全部文献、成果来源关系或优先权；共同涉及 Gaussian rounding、KL 稳定性的架构线索也不能单凭指数差异解释为全新方法。此项优先级最高，但尚未获本轮 Lean 内核认证。

## 优先候选二：n²+1 的大素因子

入口：[LpfNext.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/QuadraticPrimes/LpfNext.lean#L3)。最终陈述为：对任意自然数 B，存在 n>B 和素数 p，使 p∣n²+1 且 n³³¹<p²⁵⁰。它意味着无穷多个 n 满足 n²+1 有素因子

$$p>n^{331/250}=n^{1.324}.$$

终点没有显式 GRH 参数。[MassReduction.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/QuadraticPrimes/LpfNext/MassReduction.lean#L287) 先取得 dyadic 指数 1324001/1000000，再吸收尺度差。证据 JSON 的仓库内部闭包**包含入口本身**，不包含 Mathlib。闭包源码取齐、文本扫描未见上述占位/新增公理信号；未独立编译，也未检查传递公理。

这是二次多项式素数问题的重要量化近似方向，却不能推出 n²+1 无穷多次取素数。当前公开文献及相关作者预印本的新颖性比较未完成，不能称为新纪录或 Landau 第四问题的解决。下一步应同时做 Lean 复核和精确的指数/量词文献比较。

## 其他有价值的结果

下表描述源码的终端陈述；“形式化”表示仓库提供了 Lean 源码，不表示本轮已重新通过内核验证。

| 结果与固定入口 | 实际内容 | 意义及限制 |
| --- | --- | --- |
| [SeventeenWeightedSites4661Refute.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/SquarePacking/SeventeenWeightedSites4661Refute.lean#L1181) | 在边长 4.661 的容器中，排除满足指定深度和总权重条件的有限有理加权点证书 | 证明方法障碍：限制一类权点证书；没有决定 17 个单位正方形能否装入 |
| [ElevenLowerBound.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/SquarePacking/ElevenLowerBound.lean#L1670) | 11 个单位正方形所需容器边长至少 2+2√(4/5) | 已有几何下界的形式化；可对照 Stromquist 2003，不能当作新装填纪录 |
| [HjswFoldUpperBound.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/NoThreeInLine/HjswFoldUpperBound.lean#L230) 与 [FoldOptimalityAttained.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/NoThreeInLine/FoldOptimalityAttained.lean#L716) | 奇素数 p 的特定移位双曲线提升/折叠构造族上界与达到上界，精确值 3(p−1) | 构造族内部最优性；不能推广成一般 n×n 网格 2n 点构造或完整无三点共线猜想 |
| [P792.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Erdos/P792.lean#L16336) | 一般 n 元整数集中最大无和子集的最坏规模 f(n)，最终 ≥n/3+c log log n，且 f(n)/n→1/3 | 文件头已有 Eberhard、Han–Zhong 等文献归因；未证实原创突破，正整数版本与一般整数版本还需分别比较 |
| [P1002.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Erdos/P1002.lean#L20622) | 归一化分数部分和的极限分布，证明选取明确的 Cauchy 分布函数 | 实质分布定理；未完成历史新颖性核验，长证明未逐行重构 |
| [P1016.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Erdos/P1016.lean#L3) | 最稀泛圈图额外边数 h≥log₂n+log* n−C | 有用的极值图论下界；关键 DegreeReduction 子模块未做完整数学复核 |
| [P1038.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Erdos/P1038.lean#L36) | 首一、根全在 [−1,1] 的相关实多项式子水平集长度下确界 ≥1.834 | 源码明确引入 Shouqiao Wang / plby 的外部证明，不能记作本仓库首次发现 |
| [P1066.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Erdos/P1066.lean#L134) | 距离至少 1 的平面点集，选出距离严格大于 1 的子集，最终比例 ≥6/23+1/1000；由更强的 5/19 导出 | 改编 rathmango/erdos-1066；不是完整的平面单位距离着色问题 |
| [P725.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Erdos/P725.lean#L280) | 拉丁方计数上界 (n/e²)^(n²) exp(C n log n)，取 C=346，并有对数双边量级 | 移植 MrMineev/erdos725；源码明确没有形式化论文中的更强常数 4.86 |

几何文献线索：[Stromquist 的 2003 年下界论文](https://doi.org/10.37236/1701)；HJSW 的正确出处为 Hall、Jackson、Sudbery、Wild，*Some advances in the no-three-in-line problem*，Journal of Combinatorial Theory, Series A 18 (1975), 336–341，[DOI](https://doi.org/10.1016/0097-3165(75)90043-6)。仓库研究笔记中的 HJSW 刊名、年份与页码存在出入，应修正引文；本报告不据此替代构造族最优性的新颖性核验。

HashCollisionLab 的计数、凸性、均衡分配、范数层候选和容量证书，以及其他 LogRank 的特殊检测协议，可能作为研究工具复用，但没有足够依据把它们解释成一般经典猜想的解决。四个非数论主题目录均已完成 blob 核对和结构扫描；Cert 系列主要是有限计数、凸性或几何规则实例，不能按文件数累加成独立重大成果。

## 尚不能宣布解决的猜想

| 方向与入口 | 已有作用 | 尚缺的关键区别 |
| --- | --- | --- |
| 孪生素数：[UnconditionalShort.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/TwinPrimes/UnconditionalShort.lean#L10957)；[WindowBridge.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/TwinPrimes/WindowBridge.lean#L2) | 短区间内截断 Möbius–Mangoldt 权渐近；由污染上界和正质量条件推出孪生素数无穷的桥 | 截断渐近不是实际素数对的无条件正质量；桥的输入不能默认为已证 |
| 勒让德：[SquareWindowPrimePowerPollution.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Legendre/SquareWindowPrimePowerPollution.lean#L91)；[SquareWindowMangoldtToPrimeCount.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/Legendre/SquareWindowMangoldtToPrimeCount.lean#L4) | 非素数素数幂污染控制；在 Λ 质量下界前提下转为素数计数 | 不能从污染控制单独得到每对相邻平方之间的素数 |
| 奇完全数：[SingleDeficitSeeds.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/OddPerfect/SingleDeficitSeeds.lean#L1319)；[OddPerfectFiniteness.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/research/checkpoint/OddPerfectFiniteness.lean#L25) | Euler 形奇亏数种子、部分修复和条件检查点 | checkpoint 仍接收 bounded-support、coverage 或完整修复等输入，不能宣称存在、不存在或有限性已定 |
| abc / 有效 Mordell：[WeakFromFrey.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/JoshiAbc/WeakFromFrey.lean)；[HeightBridge.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/JoshiAbc/HeightBridge.lean)；[AlpogeSharpMordellPsiFibre.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/JoshiAbc/AlpogeSharpMordellPsiFibre.lean#L8) | Frey 高度的条件桥；genus 0、三个标记点的模型及高度实现 | 关键统一高度界仍有实质前提；不是 abc 或有效 Mordell 的完整结论 |
| 有效 Faltings：[AlpogeEffectiveFaltingsAckermannIterates.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/JoshiAbc/AlpogeEffectiveFaltingsAckermannIterates.lean#L344)；[AlpogeEffectiveFaltingsComputableIterates.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/JoshiAbc/AlpogeEffectiveFaltingsComputableIterates.lean#L65)；[AlpogeEffectiveFaltingsAdditionLaws.lean](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3e5fd9e5f78f72ef63eafddd2625e2f649ea09a2/lean/Conjectures/JoshiAbc/AlpogeEffectiveFaltingsAdditionLaws.lean#L935) | 迭代增长上界、可计算性、在坐标图等假设下的多项式及几何加法公式 | 没有因此得到一般曲线有理点的有效高度界 |

Goldbach、SieveParity、NegMoments、Cuts 等目录纳入了全量静态扫描，但未逐个重构其数学证明。以名称、无局部占位信号、入口数量或 CI 标签推断重大猜想已解，都会越过本轮证据边界。

## 独立复核的下一步

1. 固定上游提交及 `lean-toolchain`、`lake-manifest.json`，先核实两个优先候选的实际 elaborated 定理类型、名字解析及 import 闭包。
2. 在真实锁定依赖上编译，分别导出终点及关键声明的 `#print axioms`；检查额外公理、替代实现及非标准核验设置，必要时执行独立内核重放。
3. 用量词、定义、适用域、常数与指数核对原始数学问题和外部论文；把已有形式化移植与新数学贡献分开归属。
4. 内核有效性、目标匹配和文献新颖性均有证据后，再升级为经认证成果或讨论是否属于突破。

本轮只发布审查说明和精简机器证据，不复制上游证明整文件。大规模本地清单与源码缓存没有包含在此 PR 中；摘要哈希用于标识原审查材料，不能单独充当可重复运行的扫描程序。

## 生成与复核声明

由用户授权，使用 OpenAI GPT-6 与 Codex harness 整理，含多个 AI 代理分工的源码审阅；具体应用/harness 版本未核实。没有可据以声称“人类逐行数学复核”的记录。未执行本快照的全量 Lean 构建或传递公理审计。审查归属和公开比较来源见[归属声明](../../attribution.d/GOLDBACH_PROOFS_RESULTS_AUDIT_20261210.md)。
