# 2026-12-12 阶段审计：12 月 11--12 日证明是否组成其他著名猜想

## 结论先行

在本阶段深入核查的候选中，尚未确认新的、无条件闭合的著名猜想成果。最明确的联系是 `Conjectures.PlanarJacobian.ThreeLayerInverse`：它证明二维 Jacobian 猜想（JC₂）的一个无界次数、三层齐次支撑特例。该定理已完成本地 Lean 编译和端点公理审计，但其整个参数族可由 Nakai–Baba 1977 的分量次数最大公因数定理覆盖。因此应归类为**已知数学结果的形式化**；没有证据支持数学新颖性或“JC₂ 已解决”。这不是对 1002 条提交逐条完成内核验证后的全库否定结论。

Conjectures.NoThreeInLine.DensityGainAllLargeN 与 Green 的 no-three-in-line 问题直接相关，但仓库使用的 6×6、总和 541 的构造已明确归属于 Thomas Prellberg；Prellberg 的 2026-12-07 预印本公开给出 liminf D(n)/n ≥ 1.5050371，强于仓库端点的 D(n) ≥ 1.50005 n。因此它至多是已有构造的形式化候选，不能算新纪录或 Green72 的解决。该闭包在本报告生成时仍处于依赖编译阶段，最终端点和公理审计未完成。

ABC/BSD 方向只得到带有未证中心值估计的条件归约；奇完全数方向只构造了一个满足指定局部除子条件但本身不是完全数的反例模型。两者都没有跨过相应著名猜想的核心门槛。

## 审查范围与可复核快照

- 来源仓库：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)。
- 冻结提交：762c8e6972025590d824ad965b8da34794e4b2e1，提交时间为 2026-12-12 02:35:54（北京时间）。
- 以该提交为 sha 的 GitHub commits API 查询覆盖北京时间 2026-12-11 00:00 至 2026-12-13 00:00 的半开区间，对应 UTC 2026-12-10T16:00:00Z 至 2026-12-12T16:00:00Z；分页为 100×10、2、0，共 1002 个唯一提交，其中 743 个提交主题以 Verify 开头。第 11 页 Link 头标识其为末页，另行请求第 12 页为空。查询参数、页面哈希和覆盖限制已随证据 JSON 归档。这里的提交数是冻结审查语料的测量值，不是工具库模块或声明总数。
- 这个清单只证明冻结 SHA 可达的提交；不覆盖其他分支、孤立提交、PR head、未提交文件，也不覆盖冻结时间之后的 12 月 12 日活动。递归 tree 响应曾被 GitHub 截断，因此文件级证据以固定 Git blob 为准。
- 已按用户要求验证本机 GitHub 凭据，登录账号为 xsyg490423；报告不记录 token 内容。
- 另核查到 upstream main 的 [4e38368c4ef8a8968840fc1f23830dd6a309e8a9](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/4e38368c4ef8a8968840fc1f23830dd6a309e8a9)（2026-12-12 08:45:32 北京），比冻结点多一条提交。它只修改四个 B22 研究 JSON 文件，登记内部总和估计和恢复蕴含式两个任务，没有 Lean 证明源文件变化；任务命题中的 `by classical exact let …` 构造的是命题，不是该命题的证明。因此这一增量不改变分类。

## 逐项数学判断

### 1. 平面 Jacobian 猜想：有直接联系，但不是新数学突破

公开[端点（第 968 行）](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/PlanarJacobian/ThreeLayerInverse.lean#L968)的量词是：任意特征零域 k、任意正整数 h，二元映射 F = X + U + V + W 的三层分量分别齐次于 1+h、1+2h、1+3h，且 Jacobian 恒等于 1，则存在多项式 G，使两种次序的复合都是恒等映射。允许个别层为零；没有额外 Galois 或已存在逆的前提。源码没有给出把任意二维 Keller 映射保持维数地归约到这个支撑族的步骤；一般维数的齐次三次归约也不能补上这个缺口。

**已知结果如何覆盖任意 h。** 设 W 非零。常 Jacobian 的最高次部分给出 W 的两个同次齐次分量 Poisson 括号为零，因而二者成比例。作可逆线性输出组合，在一个分量消去 W、另一个保留次数 1+3h；低次分量仍有非零线性项。所有可能的次数如下：

| 消去 W 后的最高非零层 | 两个分量的次数 | 次数 gcd | 经典定理的后果 |
| --- | --- | --- | --- |
| V 的横向部分非零 | 1+2h，1+3h | 1 | 两个次数均大于 1，与 Theorem 1 矛盾 |
| V 横向为零、U 横向非零 | 1+h，1+3h | gcd(1+h,2)，至多 2 | h≥2 时与 Theorem 2 矛盾；h=1 时含二次分量 |
| U、V 的横向部分都为零 | 1，1+3h | 1 | 含线性分量，为经典可逆情形 |

W=0 时，对最高非零层 V 作同样消去，得到互素次数 1+h、1+2h，或线性分量；只有一个非线性层时同理。由此覆盖全部 h，而不只 h=1 的四次情形。

一手依据是 Y. Nakai 与 K. Baba, *A generalization of Magnus' theorem*, **Osaka J. Math. 14(2) (1977), 403–409**，[DOI 10.18910/8846](https://doi.org/10.18910/8846)；已直接读取[正式发表 PDF](https://ir.library.osaka-u.ac.jp/repo/ouka/all/8846/ojm14_02_08.pdf)。Theorem 1（印刷页 405）说常非零 Jacobian 且 min(m,n)>1 则 gcd(m,n)>1；Theorem 2（页 406）把 1 替换为 2。剩余二次分量由该文 Theorem 3 的素次数情形覆盖，线性分量直接三角化。原文在复数域陈述；任意特征零域上的给定映射只有有限多个系数，其生成子域嵌入复数域，逆的系数再下降到原子域，随后扩张回 k。这里使用标准有限系数域与逆下降论证，没有把原文误记成任意域定理。

仓库内部采用共同齐次幂、线性变换、排除乘积幂 Jacobian mate 以及二次分量等论证。这有形式化价值；但“h 无界、超出某个有限总次数界”不能支持新颖性，因为上述经典归约已经覆盖整个参数族。

验证结果：精确抽取的 9 个项目模块全部退出码 0；端点日志显示 ThreeLayerInverse 仅依赖 [propext, Classical.choice, Quot.sound]。证据在 work/jacobian-kernel-check/compile-results.json、work/jacobian-kernel-check/logs/EndpointAudit.log 和 work/jacobian-kernel-check/manifest.json。这证明形式化实现的当前闭包可编译，不等于独立重放 Mathlib 内核。

同目录的 [GaloisCase](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/PlanarJacobian/GaloisCase.lean#L1496) 额外假设 `IsGalois B L`，[GenericDegreeAtLeastThree](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/PlanarJacobian/GenericDegreeAtLeastThree.lean) 又把 Galois 情形作为前提；它们是有条件的可逆性或反例障碍，不能升级为 JC₂ 一般证明。

GaloisCase 本身也有经典先例：Campbell, *A Condition for a Polynomial Map to be Invertible*, Math. Ann. 205 (1973), 243–248，[DOI 10.1007/BF01349234](https://doi.org/10.1007/BF01349234)，印刷页 244 的定理以处处非零 Jacobian 和正规函数域扩张刻画多项式逆；Razar, *Polynomial maps with constant Jacobian*, Israel J. Math. 32 (1979), 97–106，[DOI 10.1007/BF02764906](https://doi.org/10.1007/BF02764906)，Theorem 2（页 101）直接给出有限 Galois 扩张下的结论。两篇原文均已核对。因此它与著名猜想的关系是已知 Galois 特例的形式化；该端点本轮只核对源码与文献，没有纳入上述 9 模块编译闭包。

### 2. No-three-in-line / Green72：已有构造的形式化，且最终编译尚未完成

端点 DensityGainAllLargeN 的公开常数是：存在阈值后对每个整数 n 有 D(n) ≥ 1.50005 n。源码使用 d = 1/20000、k = floor(n/6)，把合法的 6k 棋盘嵌入 n×n 棋盘，因此量词是 all-large-n，而不是只在子序列成立。

源码的 [WavefrontProgress](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/NoThreeInLine/DensityGain/WavefrontProgress.lean) 和 [ProfileCap](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/NoThreeInLine/DensityGain/ProfileCap.lean#L3) 明确归属相同的 6×6、总和 541 模式。Thomas Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, [arXiv:2612.12629v1](https://arxiv.org/html/2612.12629v1)（2026-12-07）的 Theorem 1 公开主张 liminf D(n)/n ≥ 1.5050371。其量词也是所有充分大的 n：例如取 ε=0.001，就得到最终 D(n)≥1.5040371n，仍严格强于 1.50005n。因此比较没有把子序列结论误当作全序列，也不依赖接受预印本所有证明步骤来认定“仓库已自行归属该构造”。本审计核对了论文陈述和构造来源，没有独立认证论文全部数学正确性或学界共识。

Green72 所问的是：是否存在 N，使所有 n≥N 都不能在 n×n 网格放置 2n 个互不三点共线的点，即最终 D(n)<2n。这里的下界远小于 2n，既不能证明这种最终上界，也不能给出任意大 n 的 2n 点反例。因此有研究方向上的联系，却没有闭合 Green72。

源码依赖不只是抽象“假定存在好点集”：`State` 携带实际合法集，扫描过程只接受保持合法性的插入；有限 `BoardLaw` 从平均值提取见证。其关键链是 `FullDensityGain` 将角向能量上界、实际扫描的风险矩、退休损失和取消概率极限合成为 normalizedLoss→0。静态依赖已读到实际构造，但编译仍未到终点。

还可从 [SweepTails 的定义](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/NoThreeInLine/DensityGain/SweepTails.lean#L9)与 [expected_loss_vanishes](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/NoThreeInLine/DensityGain/FullDensityGain.lean#L16)作一个审计推论：均值除以 6k 趋向 c₀=541·(9983/10000)/360=5400803/3600000≈1.5002230556。若整个闭包成立，则见证提取和 floor(n/6) 嵌入给出 liminf D(n)/n≥c₀。它比公开端点略强，但仍弱于引用论文；这是纸面导出的推论，没有新增并编译为 Lean 端点。

当前形式化验证边界（2026-12-12 09:33:12 北京时间检查点）：从精确 Git blob 抽取的 121 个非 Mathlib 模块中，已有 27 个退出码 0、0 个失败；CornerRegion23 仍在运行。最终 DensityGainAllLargeN 端点的编译与公理打印尚未完成，故本报告不把 NoThree 记为已通过 kernel 的定理。

### 3. ABC/BSD：条件归约，中心假设未闭合

[LlzFreyCentralBoundsToAbc](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/JoshiAbc/LlzFreyCentralBoundsToAbc.lean) 定义真实的 Frey 扭曲 Weierstrass 曲线，并要求 F 是其 LSeries 在 Re(s)>2 上的整函数延拓。令 R=rad(abc)，D=|d|，则尚未解除的前提为：

- H1：每个 η>0 都存在一致常数 K，对每个正互素 a+b=c 存在非零平方自由 d 和延拓 F，使 D≤KR^η 且 R^(−η)/K≤Re F(1)。
- H2：每个 0<η<1/6 都存在一致常数 K，使所有这样的 d、F 满足 Re F(1)≤KR^(1/2+η)D^(1/2+3η)c^(−1/2+η)。

二者合并，再用 D 的上界并令 η 随 ε 缩小，得到 c≤Cε R^(1+ε)。这解释了归约的数学作用，也定位了真正未证的中心值上下界。原端点的第三前提 H3 是指数传递命题；独立文件 LlzAbcExponentTransfer 已证明其所需形式。抽取的三个模块均编译通过，公理列表为 [propext, Classical.choice, Quot.sound]。

审计中另行编译的包装定理 `LlzFreyCentralBoundsToAbc_transfer_discharged` 用该指数传递定理解除 H3，公理仍为上述三个；H1/H2 完整保留。另一个 [LlzBsdToAbc](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/JoshiAbc/LlzBsdToAbc.lean) 全称量化任意函数 N、Nd、L、Sha、Omega、Tam、T，把一套大小估计和 L·T²=Sha·Omega·Tam 当作前提；没有证明它们是真实算术不变量或 BSD 公式。因此分类是**条件归约**。标准公理列表检查的是证明项依赖，不会自动解除定理中的数学前提。

### 4. 奇完全数：局部条件不足的具体模型

[RedAbundancyDivisorDataObstruction（第 49 行）](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/OddPerfect/RedAbundancyDivisorDataObstruction.lean#L49) 取 a=37、b=67、c=4631370533、t=3¹²·7¹⁰·31²，n=a²b²ct，rad(t)=651。它证明素性、指定指数和 (a²+a+1)(b²+b+1)((c+1)/2)∣n，同时给出

    c⁵ < 2⁷a²b²t⁷，且 2⁷a²b²rad(t)¹⁴ < c⁵。

因此所列局部条件不能支持把 t⁷ 替换为 rad(t)¹⁴ 的加强。这比“验算一个数”更有推导审计意义。但端点还证明 ¬n.Perfect，使用 σ(3¹²)=797161 且 797161∤2n；故它不能反驳含“n 是完全数”前提的界，亦不提供奇完全数不存在的证明。该端点已与 Jacobian 闭包一并编译并审计标准公理。

### 5. 其他候选方向

以下是来源语义筛查，未为这些候选各自完成完整 Lean 闭包验证；命名空间本身不构成猜想身份或新颖性证据。

| 候选源码（固定快照） | 读到的有效结论 | 尚缺的门槛 |
| --- | --- | --- |
| [Legendre/RedThetaUniformWeightPrimeRigidity](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/Legendre/RedThetaUniformWeightPrimeRigidity.lean#L1617) | 在 Dirichlet-L GRH 及一个对所有辅助素数 d 和所有 x 一致的强加权 beta-sum 误差界下，约束 p=1 mod 18480 处的权重偏差 | 强加权误差界仍是前提；没有推出每对相邻平方之间有素数 |
| [TwinPrimes/VaughanPerronWeightedRectangleError](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/TwinPrimes/VaughanPerronWeightedRectangleError.lean#L587) | 无条件证明有限矩形上任意复权重的 Perron 截断误差界，可取常数 64，是实质解析工具引理 | 没有孪生素数相关和的主项、足够小的相关误差或素数对无穷性结论 |
| [Erdos/SmoothTriplesDyadicFourierTail](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/Erdos/SmoothTriplesDyadicFourierTail.lean#L3) | 在 Fourier 平方可和、根平均系数传递及 Parseval 恒等式等前提下，证明环面根平均方差趋零和支持测度结论 | 端点没有实例化整数光滑三元组；确切猜想连接未确认 |
| [Tfc/Route251](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/762c8e6972025590d824ad965b8da34794e4b2e1/lean/Conjectures/Tfc/Route251.lean#L3) | 三维 α=1、p=3/2、q=4 下，给出五维低模参数的唯一连续残差图、C¹ 残差映射和地态表示；同参数的中心径向递减地态几乎处处相等 | 缺少残差零点全局唯一性及把全部地态纳入该表示的步骤；著名猜想身份未确认 |

具体地，Legendre 的额外前提是存在 K>0，使所有 d≡9239 mod 18480 的辅助素数、所有 x≥2 的加权 beta-sum 绝对值至多 Kd²/x^(3/4)；它的结论仅为指定同余类素数 p 处的 |w(p)−1|≤1/(p²−1)。内部的 GrhProgressionError 由 GRH 导出，不能与这个额外加权假设混淆。Perron 端点则在 MR≤N 等有限范围条件下，将任意权重和与截断积分之差控制为至多 64N/T 乘权重绝对值总和；这种普适工具没有给出素数相关的抵消。以上区别来自固定 blob 的端点阅读，不把这些尚未编译闭包的来源陈述记为本轮已认证定理。

按照本轮范围约定，GRN 与 Corrádi–Kátai 不计作新成果；已合并的 [log-rank PR #527](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/527) 亦不重复申报。

## 形式化与工具链边界

- Jacobian/OddPerfect 闭包使用 Lean 4.36.0 与 Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842，精确项目源码按 Git blob SHA-1/SHA-256 校验。
- NoThree 闭包使用相同 Lean/Mathlib 固定版本，非 Mathlib import 仅为抽取的 121 个源码模块；依赖对象来自现有预编译 Mathlib 缓存。
- NoThree 前 20 个模块编译时，精确抽取目录位于 LEAN_PATH 首位，旧工作树 fallback 位于末位；这些模块的项目内 import 均已由拓扑序中更早成功构建的精确模块提供。此后的编译路径完全排除了该 fallback，并继续复用前述对象；这是一项明确的环境边界，不声称全程从未出现旧路径。
- 未执行独立 leanchecker 重放 Mathlib 缓存；因此“编译通过”应理解为在固定工具链和已安装 Mathlib 对象上的源码闭包检查。
- 以上分类依据公开定理的精确量词、前提和反例模型，而不是依据提交标题中的 Verify 标签。

## 阶段结论

这次确认了 JC₂ 特例、NoThree 下界、ABC 条件归约与奇完全数推导反例四种不同联系；其中只有 Jacobian 特例与奇完全数端点完成了相应 9 模块闭包与端点审计，ABC 三模块及解除 H3 的包装也已编译。没有据此确认新的著名猜想数学突破。NoThree 的后续价值首先取决于完整依赖编译和端点公理审计；即使通过，其与先行文献的比较仍独立成立。

## 可复核材料

- [冻结来源提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/762c8e6972025590d824ad965b8da34794e4b2e1)
- [Prellberg 预印本](https://arxiv.org/abs/2612.12629)
- [Nakai–Baba 1977](https://doi.org/10.18910/8846)
- [证据 JSON](2026-12-12-cross-conjecture-stage-evidence.json)：包含固定 blob 清单、哈希、分页依据、真实编译退出码与标准公理输出。正文中的 work/ 路径是审计原始记录名，所需证据已嵌入 JSON；私人绝对路径未发布。
