# 2026-12-14–15 跨猜想阶段审计：记录全部有帮助的证明

## 范围与口径

审计对象是 CGandGameEngineLearner/goldbach-proofs 在冻结提交 [3811147c6d50e44d92fbf8422d6ad543b7f66461](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3811147c6d50e44d92fbf8422d6ad543b7f66461) 上的祖先提交链。冻结时刻为 **2026-12-15 13:33:54（Asia/Shanghai）**；统计窗口是上海时间 **2026-12-14 00:00:00 至 2026-12-15 13:33:54，首尾均计**。完整链上有 1,785 条提交，其中 1,294 条唯一提交以 Verify L- 开头；机器可读索引列出每条提交、定理命名空间、模块族、时间和源链接，见[证据 JSON](./2026-12-15-cross-conjecture-stage-evidence.json)。此前工作目录里的 TSV 索引不是这个冻结祖先链的全集，本报告不以它计数。

按用户补充的口径，凡能帮助任何猜想或著名问题的内容都纳入：开放问题候选、条件结论、归约、有限情形、构造、反例约束、经典结果形式化，以及作为证明路线输入的技术引理。截图所列 ABC、GRH/ERH、Schanuel、向日葵、π 与奇数 ζ 值独立性、Erdős #212、四指数等结论本身不重复计为新成果；它们推出的结果仍按实际依赖记录。截图只是用户提供的背景，不是正确性或新颖性的证据。

这是一份阶段报告：逐提交索引覆盖冻结链全集，正文按数学问题合并有共同目标的引理，代表端点经过声明和调用关系审读；没有逐行独立重证 1,294 个证明。提交计数不等于独立数学成果数。与已合并的 [12 月 13–14 日报告](./2026-12-14-cross-conjecture-stage.md) 有重叠的部分在此记为继承组件，不把早期结果重新声称为本窗口新解。

## 重点关联的开放问题与外部候选

| 问题 | 实际数学内容与帮助 | 来源、判断与边界 |
| :--- | :--- | :--- |
| Caccetta–Häggkvist，固定最小出度 7 | TargetOutdegreeSevenWindow/Layers.lean 的 Shen.sevenHigh 声称：对 n≥15 的有限无自环有向图，若最小出度至少 7，则存在长度至多 ⌈n/7⌉ 的有向圈。证明按 L=3、4、5、6、7 与 L≥8 分支排除无短圈情形。小阶链处理 n≤14；Shen 通用界另处理 n≥78。因此冻结源码包含可组装为固定 k=7 全情形的候选路线。 | 这是一般猜想的固定参数切片。OutdegreeSevenConditionalEliminator 自身仍以窗口命题为前提，不能把该包装定理直接叫无条件证明。应核查无条件窗口及每个分支。可对照 [OpenMath](https://openmath.dev/problems/caccetta-haggkvist) 与仍将一般猜想列为开放的 [2026 年论文](https://arxiv.org/abs/2611.22909)。新颖性和正确性均待独立数学审查。 |
| Erdős #595 | P595.lean 声称存在无限 K₄-free 图，不能写成可数个 triangle-free 子图的并；直接命中问题目标。 | 顶部注明改编自 [OMA PR #295710](https://github.com/lefttosolve2/open-math-agents/pull/295710) 及 Toktatop review draft。外部 PR 尚未合并，其说明称 candidate proof for checking and independent review；[问题页仍为 open](https://lefttosolve.com/p/Erdos595.erdos_595)。分类：外部候选证明的形式化适配，不能称为已确认解决或本仓库独立原创。 |
| Erdős #1156 | P1156.lean 对随机图染色数的反集中目标，先识别概率模型，再直接调用 OMA.S_erdos_1156.sampleProb1156 与 both。 | 来源是尚未合并的 [OMA PR #282481](https://github.com/lefttosolve2/open-math-agents/pull/282481)；[问题讨论页仍为 open](https://www.erdosproblems.com/forum/thread/1156?order=newest)。网上另一份 AI 稿件的书目和理解声明存在限制，不用它确认解决状态。分类：直接命中开放问题的移植候选，正确性、statement matching 与优先权均未独立确认。 |
| 一般 Skolem 判定 / 有效 Skolem–Mahler–Lech | SkolemEffectivePeriod 声称存在可计算 C：任意阶 k、系数及前 k 项绝对值≤M 的整数递推，超过 (M+1)^(Ck) 后满足 u(j)=0 当且仅当 u(j+L)=0，其中 L=lcm(1,…,2(k!)²)。SkolemCommonIndex、SkolemMergedTail、活动指标和 radical 系列供应输入；相关 Anon13Decide/Anon13Zeros 端点给判定及有效零集结构。 | 直接涉及重大开放算法问题；不能把深层输入当作已经由本审计验证。同期 Dave Goel 稿件 [The Skolem Problem Is Decidable in Every Finitely Generated Commutative Ring](https://hexagonmath.org/2612.01979v1) 声称更广结论，首版 12 月 13 日、此版 14 日；作者说明主要由 AI 完成并计划后续加入 Lean 形式化。作为相关未审定预印本背景，不作为仓库证明的认证，也未确认两者的精确来源关系。 |
| Erdős #970（Jacobsthal 函数） | OaiJacobsthalMain 转接 h(k)≤Ck² 及更强的 Ck²/(log log(3k))² 界，直接对应 #970；此快照是上游 OpenAI/math 结果的适配与重导出。 | OpenAI 数学语料 2026-10-17 claim page 将二次界标为经过 Lean 声明/公理审阅，将迭代对数加强项标为未接受，并说明函数精确阶仍未知；另一问题跟踪页仍显示 open。分别记录两个界，不把更强项写成已确认。见 [claim page](https://erdosproblems.ai/wiki/problems/integer_sequences/E0970/claims/2026_10_06_openai) 与 [问题页](https://www.erdosproblems.com/970)。 |
| Erdős #304（短埃及分数） | OaiEgyptianFractionDoubleLogUpper 声称 N(b)≤c log log b；同窗口 OaiEgyptianFractionDoubleLogLower 形式化已知下界。两者对应 N(b)=Θ(log log b)，若上界正确即补上 #304 的关键缺口。 | 源码命名空间 OAI.Problem337 是内部标签，不是 Erdős #337。上界适配自 OpenAI/math 稿件；本报告列为候选声明，下界列为已知结果形式化，不称本仓库原创或已独立确认。见 [Erdős #304](https://www.erdosproblems.com/304) 与 [上游稿件](https://github.com/openai/math/tree/main/preprints/Short-Egyptian-fractions-September-25-2026)。 |
| Erdős #291（倒数素数对数线性无关） | OeisErdos291InversePrimeLogs 声称全体素数 p 的 1/log p 在 Q 上线性无关。若成立，它会移除 Wu–Yan 针对 #291 第二部分密度结论的一个条件。 | 这是高影响、开放的超越数论型声明；本文件只是转接另一仓库定理，不能据此将 #291 记为已解决；它也不解决第一部分。见 [问题说明](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0291/) 与 [E0291 页面](https://erdosproblems.ai/wiki/problems/unit_fractions/E0291)。 |
| Erdős #556（Bondy–Erdős 三色循环 Ramsey 界） | 冻结源码中的 `Conjectures.Erdos.P556` 声明 R₃(Cₙ)≤4n−3 对所有 n≥4 成立，正是该猜想的全量词。assemble_with_five 将一般情形归约到 n=5 的 17 阶 Ramsey 界；StitchFull.lean 覆盖偶数和奇数分支，包括 C₉；Nine.ramsey_nine_of_catalogue 的类型量化任意对称三色染色，并通过一般图上的有限 catalogue/certificate 链。已取得的相关源码中未见显式 sorry 或 axiom 占位，但 setup、Core、Blocks.residual 等关键导入未完整取得或审读；这不是完整依赖闭包审计。 | **仓库声明候选完整证明，尚不能确认为成果。** 这与 2026-07-27 的 [Erdős Problem a Day #556 报告](https://www.erdosproblemaday.com/report/556) 冲突；该报告称一般 C₉ 情形仍开放、其已处理结果只覆盖 Toeplitz 子类。可见类型没有 Toeplitz 限制，但本轮未编译、内核重放或独立复核数学分支，不能裁定冲突原因。多数循环界改编自 vinnor proof-ledger（MIT），五边形和二色引理改编自 OMA（Apache-2.0）。列作高优先级且存在外部状态冲突的候选，不称已解决。 |
| Vizing 支配数猜想的固定阶切片 | 已有 ThirteenVertexFourAllPartners 声称对任意 13 阶且 γ(G)=4 的图 G 以及任意有限 H，有 γ(G□H)≥4γ(H)。本窗口 ThirteenCriticalDisjointCentresRemainder 处理剩余分支并调用这个已有结论。 | 只将剩余分支包装归入本窗口新增内容；核心依赖是继承结果。不是一般 Vizing 猜想，也不是边着色的 Vizing 定理。与公开有限阶文献比较后才可判断是否新增范围，候选结果仍需独立审查。 |

Erdős #52 的端点陈述 Erdős–Szemerédi sum-product 型 2−ε 指数界，但实际调用已有 IndependentResults.erdos_szemeredi。其帮助包括有限集接口/形式化桥接；不能据此记为本窗口独立发现。#142 的端点依赖 OAI 的 manuscriptQuantitativeDensityTheorem，属于算术级数自由集的定量密度推论；尤其要独立核对一般 k 声明与深层输入，不能因末段有证明体便视为已经解决。以上冻结文件的路径、交付 SHA 和链接见证据 JSON 的 findings 与 proof_commits。

## Erdős、动力系统与丢番图问题的其他相关结果

| 主题 | 可记录的帮助 | 边界 |
| :--- | :--- | :--- |
| Erdős #132，稀有距离 | P132 及其依赖给 rare-distance 存在性、计数增长和反例/小配置结构，直接服务于该问题的子问。 | 与 [12 月 11 日的幂次下界声明](https://itsdavis.com/solved-conjectures/results/erdos-132-rare-distances/rate/) 和 [aiXiv 稿件](https://aixiv.online/abs/2612.02370) 对照；这些页面自身也保留未形式化或无独立核验边界。不能声称仓库首次发现或完整解决全部子问。 |
| Erdős #556，三色循环 Ramsey 界 | 本窗口 `P556` 是上文记录的全量词候选证明；其组件 `R₃(C₅)=17`、`R₃(C₉)≤33` 和中间有限/一般分支都可单独作为 Ramsey 理论的候选输入，沿用未独立认证的边界。 | 按贡献类型区分全量词候选、有限图证书和继承的外部证明；不要将单独某个参数特例等同整个 Ramsey 理论。 |
| Erdős #187 | P187 声称存在二染色及 δ∈(0,1)，使充分大公差 d 下，长度超过 (1−δ)log₂d 的任意起点等差数列不再同色；经 MultiScale187 的 budget 路线调用。 | 这是构造性上界方向，不能误写成“对任意染色保证同色数列”。完整依赖与最佳已知常数未独立审查，列为候选构造/部分界。 |
| Erdős #811 | P811V2 涉及平衡六边染色中的虹色 C₆ 配置，作为命名问题的组合输入记录。 | 本轮仅核代表声明与调用，未确认它等价于原问题全量词或新颖性，不称解决。 |
| Morton–Silverman / 动力系统 Lang | Ms19 小点计数、规范高度、长轨道列表和 VojtaProductCount 等，为统一预周期点界及指定高度下的 wandering point 下界供应输入；两个端点共用小点计数，不应重复算作独立核心。 | 多个核心在先前报告已有；本窗口记录后续引理和派生结果。深层有效 Vojta/模型搜索需独立审查，特定射影直线/高度定义不能扩成任意维一般猜想。 |
| Merel / 更高维统一扭点 | MerelTwoReductions、几何扭点、分点域、乘法阶与计数模块提供统一扭点路线的几何、表示论及有限性输入。 | 未定位到本窗口新交付的全部高维统一扭点总端点；已知 Merel 定理及约化不能当成更高维猜想的解决。 |
| Beal / 广义 Fermat / ABC 派生问题 | 特定指数族、Frey/radical 高度估计、局部排除和显式条件装配；把由 ABC 等基础产生的实际推论记录下来。 | 特定指数与显式剩余前提保留；不重新计 ABC 本体，也不宣称一般 Beal 猜想解决。 |
| Artin 原根、薄素数族及椭圆原始点 | 基数 5 的同余/数字筛选密度、特定薄素数族无穷性、多个独立椭圆点共同生成约化群等继承端点与后续技术输入。 | 分别保留 ERH 等导入依赖、特殊底数/薄族及可能为零的密度常数；不能升级为任意底数的无条件 Artin 渐近式或单点正密度结论。 |

## Duffin–Schaeffer、Flint Hills 与相关数论引理

| 主题 | 源码声明及帮助 | 范围和判断 |
| :--- | :--- | :--- |
| 非齐次 Duffin–Schaeffer 问题 | OaiDuffinSchaefferDyadicBlocks 在加权和发散但逼近集合非满测度的假设下，构造辅助近似函数、互不相交的有限模数块和正测度避开集合，为反证/构造路线提供结构归约。 | 这是弱非齐次问题的辅助归约，不是完整定理或自身给出的反例。2026-09 的 [arXiv:2609.30921](https://arxiv.org/abs/2609.30921) 处理特定有理与 Liouville 位移；两者有关联但不是同一结果。改编自 OpenAI/math，未在此独立复核。 |
| π 的逼近指数与 Flint Hills 级数 | OaiPiApproximationFlintHills 假设对每个 ν>2，充分大的分母 q 均满足 \|π−p/q\|≥q^(−ν)，再推出 π 的无理逼近指数为 2 和移位 Flint Hills 级数收敛。 | 这是条件蕴含；该定理没有证明它的逼近下界前提，不能记成无条件解决 Flint Hills 猜想或 π 逼近指数问题。 |
| Lagarias/RH 邻接恒等式 | VisioLagariasDerivativeJacobi 对有限个奇素数集合给出平方自由整数算术导数与 Jacobi 符号的显式奇偶公式，可供二次剩余或筛法论证复用。 | 文件没有推出 Lagarias 判据或 RH；不能仅凭文件名把它写成 RH 证据。来源为 Visio-Vanitas/goldbach-sieve-parity-toolkit。 |

## Goldbach、素数对与解析输入

RatiosUnrestrictedGoldbach 在 L 函数比值猜想和 GRH 的明确前提下，给出充分大偶数的加权卷积 ΣΛ(m)Λ(N−m)>0。RatiosPrescribedClassesSingleOrbit 是该框架下某些模数与剩余类轨道的辅助推论。它们帮助整数强 Goldbach 的条件路线，不能报告成无条件 Goldbach 定理。

函数域结果必须单独标出对象：F2tChar2StrongGoldbach 对特征 2、高次数且满足 X(X+1)\|F 的多项式给两不可约多项式表示，其核心 Series69 早于本窗口；TgfqtGoldbach 在奇特征 p 且 q>(600ep)^2 的次数范围内给出两首一不可约多项式之和表示。孪生不可约的 TgfqtTwins/C2portTwins 另有固定差渐近。特征、域大小、位移与阈值都是数学范围的一部分；它们不推出整数 Goldbach 或整数孪生素数。相关稿件的 Hexagon 编号不能冒写为 arXiv 编号。

TwinPrimes 中 Chen GRH 计数有明确 GRH 条件；RefinedChenCount1715218 是量化筛法组件，WeakChen fixed-three、SmoothGapTwoMass 等是条件结果或归约。CRT finite-sieve-escape 只逃出有限局部筛，不能保证两项同时为素数。Ember–Edison 中 LandauCertCell、递归 weighted/triple/tail 与 dyadic prime-factor transfer 是 Landau 第四问题的大素因子路线辅助；LandauCertCell 仅核对有限递归证书，解析筛法前提仍在外部。Maynard/Chen/Buchstab 等结果为素数对路线供给分析输入；这些都不构成 Landau 或整数孪生素数猜想的整体解决。带 RH/GRH 的 Lindelöf 推论也按条件结果记录。

GoldbachOther 处理 n=p+2a² 的 Hodges 型问题，a 是正整数而非要求素数。InitialClassification 给 n≤5993 的有限分类，异常值为 5777 与 5993。ForceWindow、UniqueWindow、ShortInterval、ExactSieve 给 CRT 模类、唯一/有限窗口和周期计数结构。LateRich 对任意固定 K 给很多奇合数，其前 K 个 n−2a² 均合数、但后续仍有大量表示；证明依赖 CRT 窗口、双重计数和已知的算术级数素数渐近式。这是表示位置分布的帮助，不推出每个更大奇合数都有表示，也不新增素数定理。

Shimura 1975 分析链的 Fourier–Hecke 递推、theta 积分反射、Rankin–Selberg 展开、对称平方 Euler 恒等式、解析延拓、垂直衰减、零点/极点与正对数导数引理属于经典理论形式化或基础设施；它们可供更大的 L 函数和数论估计使用，本轮没有发现它们单独推出新 Goldbach 结论。11 条对应交付记录在完整索引内，计数不依赖旧 TSV。

## 图论、极值组合、通信复杂度与有限构造

| 问题 | 具体帮助 | 没有推出的结论 |
| :--- | :--- | :--- |
| Tutte 五流猜想 | oddness/girth 归约、snark/bridgeless cubic 图分支、Farkas 证书、有限参数 frontier 排除及 Jaeger 型已知结果形式化。 | 一般五流猜想；条件端点的前提仍需供给。 |
| List edge coloring | Galvin 二部多重图、König 指标、Brooks/次三正则等已知特例形式化；UpgradedCoreConditionalEliminator 把目标归约为最小非二部障碍的两类结构选择。 | 一般列表边着色猜想；核心结构归约不是前提已证。 |
| 三张 MOLS(10) | S4MyrvoldProfileScreen 在共享 4×4 子块条件下筛选 profile，与 Myrvold 的既有结构约化对应；S3TwentyoneRegimeClassification 等增加特定块/更多方阵假设下的条件分类与分支排除。 | 三张阶 10 正交拉丁方存在或不存在。[Bright–Keita–Stevens 的 2026 年研究](https://arxiv.org/abs/2503.10504) 仍将总体存在性列为开放。 |
| Turán 四面体 / 更高团 | TetrahedronFrontierEndpoint 给已知 3n 阶 K₄⁽³⁾-free 构造 2e=n²(5n−3)，七阶 23 边界、其他小阶精确值及反例约束；五团和 de Caen 型界提供有限/密度工具。 | 普通 K₄⁽³⁾ Turán 密度猜想。它与 uniform density 的已解版本不同；可对照 [普通密度上界预印本](https://arxiv.org/abs/2609.27495)。 |
| Log-rank 猜想 | McgRank 精确给出 M(X,Y)=Σ_{S⊆X∩Y}a(S) 这类交集矩阵的 Möbius 系数支撑大小与秩的关系；SzProduct 给任意乘积概率测度下的单色矩形质量下界 exp(−[C r^(1/3) log(2r)]^7)，并有协议模拟、packing、pullback、rank/depth 接口。 | 全部前提已证或一般 log-rank 猜想。 |
| Lonely Runner | Grid443 给指定模 443 配置至少 3 个幸存剩余类，并给 20 个速度、阈值 1/21 的严格好时间测度至少 15/9303；另一个端点对 19 个不同正速度、恰 8 个被 p 整除且 p≥2390413893210433，给阈值 1/20 的好时间测度至少 1/(100p). | 任意人数/任意速度的一般猜想。 |
| OEIS 与有限因子化 | OEIS 序列递推/矩阵/CRT/卷积恒等式和反例，包括 A167604 最小素因子递推达到所有素数、A087455 的 Benford 上游输入及 A195441 Bernoulli 分母方程；另有 PerfectFactorsSixtyFour.PrimeCutRigidity 的有限参数刚性，其标准问题映射尚未确定。Cuts 两项是下面单列的具体反例约束，分别限制素数行列式分解及截断显式公式路线。 | 数值吻合、单个证书或有限刚性不自动解决相关一般问题。具体声明和模块见索引；未确认命名问题的项保留为“技术输入/待定位”，不凭模块名创造猜想关系。 |

## 补充的数论、函数域和序列结果

| 问题或路线 | 窗口内结果及帮助 | 边界与来源 |
| :--- | :--- | :--- |
| Erdős #1084 接触数问题 | Cn1084Increments 对任意 d≥2、N≥0、m≥1 给出 \|f_d(N+m)−f_d(N)−β_d m\| ≤ [4d√d/(d−1)]β_d m^(1−1/d)；其定义与标准 #1084 一样使用两两距离至少 1 的点集并计数单位距离对。令 N=0 可得 f_d(m)=β_d m+O_d(β_d m^(1−1/d)) 的候选定量渐近。 | 这是对开放的接触数估计问题的直接候选进展。声明匹配与推论来自静态阅读，未编译、重放内核或独立核验；暂不称已确认解决。见[冻结声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3811147c6d50e44d92fbf8422d6ad543b7f66461/lean/Conjectures/Erdos/Cn1084Increments.lean)及[Erdős #1084 问题页](https://www.erdosproblems.com/1084)。 |
| Landau 第四问题 | Landau dyadic prime-factor transfer、recursive tail/weighted/triple 与有限证书分片，服务于 P⁺(n²+1)>n^1.323 这一量化大素因子路线。 | 上游项目明确把它描述为迈向“n²+1 有无穷多个素数”的定量步骤；Type I/II、线性筛、Buchstab 下界和解析整合仍是外部输入。有限 Lean 证书不证明这些解析前提，也不解决 Landau IV。见[上游项目及其边界说明](https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323)。 |
| 高阶 ABC / Vojta | OaiVojtaRelativeJacobianAndSharpHigherAbc 将相对 Jacobian 界与带高度、根式、ramification-charge/cost 等假设的高阶 ABC 声明合并。 | 这是从 [OpenAI/math 指定提交](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1) 改编的候选形式化；不算本仓库独立成果。MIT 比较页将 theorem comparator 标为 verified，但 challenge/trusted-checker 尚有 sorry；本审计不据此认证一般 ABC/Vojta 已解决。 |
| Chowla / Liouville 相关 | ChowlaLiouvilleUniformShifts 声称：对每个 ε>0，存在 N₀，使所有 N≥N₀ 和 1≤h≤N 均有 \|Σ_{n=1}^N λ(n)λ(n+h)\|≤εN。固定 h 推出普通平均两点 Chowla；整个 h≤N 范围的一致性是更强的 moving-shift 候选，可为奇偶筛路线供给输入。 | CuOuter 注释说明，它由仓库内部 KcRadicalChowlaLiouville 的 divisor split 改造为移动移位；不能归作 OpenAI 上游定理。此强声明未在本审计中独立证明或核验，与对数平均结论也须区分。见[本窗口端点提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/de916b56f3f918f45982ef25b9b99208d664fdeb)。 |
| Artin 原根猜想，底数 5 | Beal55PrescreenDensity 声称：对每个 ε>0，足够大的 X 中，至少 (1/12−ε)π(X) 个素数满足 ord_p(5)=p−1，并额外通过模 24 与二进制数字和筛选；若声明成立，这直接推出底数 5 的 Artin 猜想具有正下密度。 | 派生候选；端点没有显式 ERH 参数，但依赖仓库声明的 ERH 及深层解析输入，本轮未核验。Hooley 已在相应数域 Q(ζ_k,g^(1/k)) 的 RH 条件下证明合适底数的一般正密度渐近式，因此不能仅凭底数 5 的正密度认定新突破；须核对额外同余与数字和筛选及形式化依赖。见 [Hooley 1967](https://doi.org/10.1515/crll.1967.225.209) 与 [Moree 综述](https://arxiv.org/abs/math/0412262)。OpenAI/math 于 2026-10-04 发布的预印本另声称每个 admissible base 都有 ≫X/(log X)^2 个原根素数，推出无穷多但不推出正密度；若本端点成立，它对底数 5 给出更强的正密度结论。两项仍需独立审查。Beal55 是内部标签，不表示与 Beal 方程有关。见[冻结声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3811147c6d50e44d92fbf8422d6ad543b7f66461/lean/Conjectures/Erdos/Beal55PrescreenDensity.lean)及[OpenAI/math 预印本](https://github.com/openai/math/tree/main/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026)。 |
| 其他 Artin/椭圆原始点输入 | Anon12Artin 涉及 p=ℓ²+m² 这类特定薄素数族；Ogp14Artin 涉及椭圆曲线约化群生成元计数。 | 仅是受限族与条件性技术输入；不推出一般底数的 Artin 正密度，也不推出椭圆曲线单点正密度。分别见[薄族端点](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/07d9eec62729fd21e4e785a118c8ac2de604b879)及[椭圆曲线端点](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b157799a6d02c1a1c81414b69c9a5f06fb2f1d40)。 |
| Fouvry–Iwaniec 子序列的 Erdős–Kac 型结论 | Ogp12ErdosDistinct/Total 处理特定序列上不同素因子数与总素因子数的分布，是素因子统计路线的已知结果形式化。 | 是特定子序列，不是对全体整数的 Erdős–Kac 定理，也不应算作一般新证明。 |
| 数域素理想计数（ERH 条件链） | Ea14IdealPsi 形式化 Dedekind 理想 Chebyshev 函数的平方根误差；Ea14DegreeOneCount 导出范数为有理素数的素理想计数与 li(X) 的平方根误差。 | 这是下游数域素数分布可用的条件性解析输入；其 Chebyshev 估计依赖导入的扩展 RH 和零点分布定理。EA14 是内部族名，不是 Erdős #14；不记作无条件新成果。见[冻结声明](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/3811147c6d50e44d92fbf8422d6ad543b7f66461/lean/Conjectures/Erdos/Ea14DegreeOneCount.lean)。 |
| 函数域孪生素数类比 | TgfqtTwins 与 C2portTwins 给有限函数域多项式的固定差孪生不可约渐近，覆盖奇特征与特征 2 的受限情形。 | 这是函数域类比，域特征、规模和固定差均不可省略；不推出整数孪生素数猜想。 |
| OEIS A167604 / A087455 / A195441 | A167604 的最小素因子递推达到所有素数；A087455 依赖既有 Benford 声明；A195441 是 Bernoulli 分母方程的序列化形式化。 | 逐项按已知、上游导入或预印本候选区分；不把序列名称本身当成猜想，也不把导入结果写作独立发现。具体声明、提交 SHA 与链接见证据 JSON。 |
| Stoll86 标签 | Stoll86BothSigns 在 g≥1、完备超度量域、Q₂ 等距嵌入与 w^(2g+1)=2 的前提下，断言指定无限乘积收敛到非零 P；对 x=1±4 断言指定曲线点和半除理想表示存在，并推出 d≠0 及 d/P 为平方。 | 不足以推出整体问题；编号尚未映射到标准 Erdős #86 或另一著名问题，只作为条件局部引理保留。 |
| Beal13 / Beal55 标签下的辅助链 | Beal13FrobeniusBasis 给模 169 矩阵的 Jordan 基和行列式平方比；Beal13TraceOrbits 给椭圆曲线迹的缩放不变性及模 17、29 的指定迹与轨道分类；Beal13MillerWitnesses 给 F_(17^156)、F_(29^39) 上的椭圆曲线/Miller/Frobenius 证书与非平凡 13 次单位根。其他 Beal55 模块有分裂计数与二进制 Liouville 相位估计。 | 当前未见从 Beal 方程反例到这些组件、再导出矛盾的总定理；这些模块名不能当作 Beal 猜想进展。Beal55 的底数 5 Artin 端点已在上表单独按实际命题记录。 |

## 两项应保留的反例约束

这两项来自本窗口实际交付的 Cuts 文件，按其数学内容记录为路线约束；它们不是其他日期的 b=0 或空区间命题。声明均未在本轮编译或独立验证。

| 目标路线 | 仓库声明的反例与帮助 | 范围及来源 |
| :--- | :--- | :--- |
| 正定整数对称矩阵的素数行列式分解 | Refutea655ca55924f527e5a495559 否定存在统一阈值，使充分大的正整数 a,b,d 只要 2b²≤ad，矩阵 [[a,b],[b,d]] 都可拆为两个系数全正、行列式为正素数的整数对称矩阵之和。奇数 b 与阶乘倍数 a=d=A 给出奇偶及整除障碍，可排除依赖此全称分解的路线。 | 针对这一具体分解提议，不否定其他矩阵 Goldbach 类比。见[提交 cf09c7d](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cf09c7d280a01754f5224a9f7e2c23d32a886e57)。 |
| ζ 零点截断显式公式的统一小误差 | Refuted522e377bfee9f2e84efa8d1 否定下述最终一致界：用全部虚部绝对值≤T=N 的非平凡零点构造 W 后，对所有 2≤n≤N 同时有 abs(W(n+1/2)−W(n−1/2)−Λ(n))≤1/8。高阶有限差分的解析上界与素数处算术下界给出冲突，可限制用该统一误差推进 Goldbach 的路线。 | 不否定通常的显式公式，也不否定 Goldbach；记录被排除的精确误差形状和量词。见[提交 8972bb2](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8972bb24ceb247508b459d76cc071eaf98c63cbb)。 |

## 完整交付清单与覆盖限制

| 模块族 | Verify L- 提交数 | 模块族 | Verify L- 提交数 |
| :--- | ---: | :--- | ---: |
| Goldbach | 313 | EmberEdisonNumberTheory | 269 |
| Erdos | 168 | FiveFlow | 87 |
| MolsTen | 84 | TwinPrimes | 77 |
| CaccettaHaggkvist | 75 | ListEdgeColouring | 74 |
| TuranHypergraphs | 72 | LogRank | 29 |
| GoldbachOther | 15 | LonelyRunner | 14 |
| Vizing | 10 | Oeis | 4 |
| Cuts | 2 | PerfectFactorsSixtyFour | 1 |

以上数字从冻结 API 提交记录生成，仅描述本次审计窗口，不是目标仓库模块/声明总数。证据 JSON 保留全部 1,294 条提交，并附 16 个模块族覆盖评估和按问题合并的代表 findings；finding 记录声明、提交、来源、帮助关系与限制。族级评估是定理名与代表端点审读，不等于逐一独立复核 1,294 个证明。冻结树 API 响应有 truncated 标记，未以它证明全树文件齐备；提交清单取自完整分页祖先提交响应。

本轮按用户明确要求没有运行测试、Lean 编译、公理打印或内核重放，也没有执行目标仓库 AGENTS.md 的测试命令。工作是公开源码、实际调用链、文献与来源审计，未修改 Lean 模块。上游提交标题的 Verify 或其 CI 接受状态不等于本轮独立核验；对开放问题的候选结论保留数学同行审查、新颖性和 statement matching 边界。署名和工具使用见[归属说明](../../attribution.d/2026-12-15-cross-conjecture-stage.md)。
