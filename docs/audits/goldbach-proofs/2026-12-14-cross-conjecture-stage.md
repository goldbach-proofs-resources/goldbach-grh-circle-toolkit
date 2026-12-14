# 2026-12-13—14 跨猜想阶段审计：从最终端点追踪实际数学关系

本轮最实质的发现是：冻结源码已经包含 Morton–Silverman 统一有界性、动力系统规范高度下界、一般 Skolem 零点决定与有效零集分解的完整端点声明；Artin 方向则出现带数字筛选的基数 5 原根密度、薄素数族中的原根无穷性，以及高秩椭圆曲线的集体生成计数渐近式。这里的“完整端点”指源码提供了证明体且没有留下相应猜想参数，不能据此替代独立数学评审或内核重放。

来源固定为 [`c8b17f62498809b6253d0336401b942360b878d3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c8b17f62498809b6253d0336401b942360b878d3)，提交时间为上海时间 **2026-12-14 18:49:40**。这是 [12 月 13 日报告](2026-12-13-cross-conjecture-stage.md) 在来源 `5879caf506b1a95698e529f04325f698f4855b5e` / #10613 后的增量审计，覆盖 12 月 13 日后段至 14 日该截止点。后续提交不在本轮结论内。逐项证据、PR 头提交与端点落地时间见 [证据包](2026-12-14-cross-conjecture-stage-evidence.json)。

用户将 GRN 更正为 GRH，并指定 GRH、Corrádi–Kátai、abc 本体不重复计为新成果，允许记录其派生结果。这是本报告的计数口径，不是对这些上游证明的独立确认。本轮按用户要求不运行测试、Lean 编译、公理闭包打印或内核重放；报告依据公开源码、实际调用、提交记录和文献元数据。

## 1. 判定结果及其边界

| 冻结源码端点 | 对应的著名问题 | 本轮可支持的关系 | 必须保留的边界 |
| :--- | :--- | :--- | :--- |
| `Ms19PreperiodicLang` | Morton–Silverman；动力系统 Lang 高度问题 | 端点同时声称次数与数域次数统一的预周期点界，以及游荡点规范高度下界 | 限于 P¹ 上的态射；两结论共享 small-points 核心 |
| `Anon13Decide`、`Anon13Zeros` | 一般 Skolem Problem；有效 Skolem–Mahler–Lech | 任意正阶整数线性递推的零点存在性决定算法与完整零集算法 | 没有复杂度界；不是同名 Skolem Conjecture 的证明 |
| `Beal55PrescreenDensity` | Artin 原根猜想 | 基数 5 的原根素数通过同余与二进制数字筛选后仍有至少 1/12 的下极限相对密度 | 特定基数及联合筛选；解析链调用仓库 ERH |
| `Anon12Artin` | Artin 原根猜想的薄族版本 | 对绝对值非平方的整数底数，在 p=l²+m²、l 为素数的族中给出原根素数定量无穷性 | 下界 cX/(log X)² 不给全体素数正密度或标准 Artin 渐近式 |
| `Ogp14Artin` | 椭圆 Artin / primitive-point 问题 | r≥7 个独立有理点的约化共同生成整群时的素数计数渐近式 | D 可为 0；共同生成不能改写为单点生成 |
| Merel 几何扭点、乘法次数、分点域模块 | 阿贝尔簇统一扭点猜想 | 支持其表示论、几何和分点域环节 | 本轮未定位全维统一扭点界的闭合总端点 |
| `BealEight.assemble` | Beal / 广义 Fermat | 特定指数族的条件装配 | 明确保留 Dyadic、Three、Nine 三个输入 |

早期研究 PR 登记任务，与后来自动合并交付定理，是两类证据。#10840/#10842 的条件归约、#10750 的待供给理想计数，均不能覆盖最终源码中已由定理项供给这些输入的状态。下文以最终端点为准。

## 2. Morton–Silverman 与动力系统 Lang：同一小点界的两个后果

[`Ms19PreperiodicLang`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Ms19PreperiodicLang.lean) 声称存在可计算的正整数函数 c(d,D)、B(d,D)。对任意 d≥2、D≥1、[K:Q]≤D 的数域及任意次数 d 的 P¹ 态射 f，它构造规范高度 u，并同时给出：

1. K 上有限前向轨道点，即 K 有理预周期点，至多 B(d,D) 个。
2. 对无限前向轨道点 x，有严格下界 `H / (c(d,D) d^B(d,D)) < u(x)`。

这里 P¹(K) 编码为 `Option K`；两齐次式在代数闭包没有公共非零零点的 `good` 条件确保态射次数，没有退化成任意有理表达式。H 是 **1 加上 K 共轭模型的系数高度下确界**，点与系数的对数高度均按数域次数归一化。与文献中使用模空间高度的动力系统 Lang 表述比较时，应保留这个精确高度定义；本轮没有另证两种高度在所需统一常数下的等价。

实际主链是 [`Ms19VojtaProductCount`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Ms19VojtaProductCount.lean) → [`Ms19SmallPoints`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Ms19SmallPoints.lean) → `Ms19PreperiodicLang`。最终端点直接调用已提供的 `Ms19SmallPoints`，没有残留 Vojta 或 SmallPoints 参数。`Ms19VojtaProductCount` 自身有证明体，经 `.Table` 中的 `standard_bound (sufficient consistent m D)` 供给可计算搜索深度、次数界和非零例外多项式。深层有效 Vojta / 模型搜索部分承担关键证明责任，不能把最后一段初等装配误称为完整突破的全部理由。

这个中间定理本身也有猜想方向的内容：它在穿孔射影直线乘积的特定范围，用归一化判别式、有限素位接触代价和可计算常数控制高度，并允许一个非零多项式定义的例外集。这是特殊的有效 Vojta 型估计，不能扩大成一般 Vojta 猜想。模型 / 转移开发和有限 trace 证书是需要另行评审的核心，源码中提供了证书不等于本轮核验了它们。

这条关系可以具体推导。设小点集 `{x : u(x)≤H/c}` 至多 B 个：

- 预周期点有 u(x)=0，且 H/c>0，因此全部属于这个小点集，立即得到统一预周期点界。
- 游荡点的前 B+1 个轨道点互异。若 `u(x)≤H/(c d^B)`，利用 `u(f^j(x))=d^j u(x)`，它们全落入小点集，和上界 B 矛盾。

所以这不是仅凭命名把文件联系到猜想：预周期点部分直接对应 Morton–Silverman 在 P¹ 上的统一有界性主张，高度部分给出指定 H 下的动力系统 Lang 型下界；它们来自同一个小点计数核心，不应按互不相关的证明重复计数。Morton–Silverman 的原始问题参见 [1994 年论文](https://doi.org/10.1155/S1073792894000127)。

另一个已经交付的 [`Ms19LongOrbits`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Ms19LongOrbits.lean) 对联合次数受限的二次参数及点 (c,z)，给出编码足够长精确轨道型的可计算有限列表；其证明调用 ParameterCover、PortraitLength 与 PortraitFilter。它没有声称列表为空，也没有给出全部二次轨道型分类。较早 [#10892](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10892) 的 `Ms19Critical.critical_count` 则只计算带符号前驱 `−f_c^[k+1](0)` 的精确周期 n 条件，公式为 `Σ_{j∣n} μ(n/j) 2^(k+j)`；不能把它扩写成临界点 0 的精确尾长定理。

## 3. 一般 Skolem 决定问题：已供给深层输入的算法端点

[`Anon13Decide`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Anon13Decide.lean) 的输入是匹配的整数系数与初值列表，阶数任意且为正；它声称存在可计算 Boolean 算法，准确决定对应线性递推是否有零项。证明直接调用 `SkolemLists.of_active (SkBound.active SkBound.uniformRadical)`。`uniformRadical` 在最终源码由定理证明体提供，不能继续描述成一个尚未传入的开放参数。

[`Anon13Zeros`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Anon13Zeros.lean) 更强地声称可计算返回有限例外零点列表和有限等差数列列表，后者公差严格为正，其并恰好等于所有零点。它调用 `.Enumeration` 与 [`.EffectivePeriod`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Anon13Zeros/EffectivePeriod.lean)；最终周期输入使用 `activeIndex (orbitIndex uniformRadical)`。

这两条声明的含义超出经典结构定理。经典 Skolem–Mahler–Lech 说明零集具有“有限集加有限个等差数列”的形状，却不能仅由这一存在性断言导出输入递推的可计算零点算法。若上述零集算法成立，只须查看例外列表是否非空，或是否存在一个正公差的输出数列，便能决定零项是否存在。因此 `Anon13Zeros` 在数学上已蕴含决定性后果；`Anon13Decide` 将该后果另作直接端点，没有宣称多项式时间或其他复杂度界。

实际证明责任落在活动指标界和统一 radical 界，而不在列表编码。相关链包括 [`SkolemActiveIndex`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/SkolemActiveIndex.lean)、其 `.OrbitIndex`、[`SkolemUniformRadical`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/SkolemUniformRadical.lean) 以及 [`Anon13Decide.Radical`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Anon13Decide/Radical.lean)。`SkolemUniformRadical` 导入 `Ms19VojtaProductCount`，其证明通过模型搜索和一致性构造供给深层有效算术几何输入。这说明 Skolem 与上一节共享有效 Vojta / 高度控制的证明谱系；本轮没有证明经典 abc 单独就足以推出这些算法。

这里 Erdos 名下的 ActiveIndex / UniformRadical 是并行对应声明，不能混写成 Anon13Zeros 对这些文件的直接调用；后者的实际最终调用是其导入命名空间中的 activeIndex (orbitIndex uniformRadical)。证据包将直接调用与并行谱系分别记录。

名称必须分开：这里对应的是 **Skolem Problem** 和 **有效 Skolem–Mahler–Lech**。LICS 2022 的 [*On the Skolem Problem and the Skolem Conjecture*](https://doi.org/10.1145/3531130.3533328) 所说 Skolem Conjecture 是另一个指数局部—整体原则，不能因为名字相近就宣布本轮也证明了它。该论文将一般 Skolem 可判定性列为开放问题；仓库端点因而属于重大解决主张。与此同时，12 月已有相关解决公告：[另一组公开声明的阅读记录](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) 明确把其对应档案界定为 statements-only。该档案与本报告的 Goldbach 冻结源码是不同对象，不能以一方的占位状态判断另一方，也不能把公告用作本仓库的独立证明认证。本轮未穷尽检索截至 2026 年 12 月的所有进展，不宣布首创。

## 4. Artin 原根：Beal 筛选里实际包含的经典问题

### 4.1 基数 5、同余与二进制数字条件的联合下界

[`Beal55PrescreenDensity`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Beal55PrescreenDensity.lean#L397) 声称：任意 ε>0，对充分大的 X，至少 `(1/12−ε)π(X)` 个 p≤X 的素数同时满足：

- p≥7，且 5 在模 p 的乘法阶为 p−1；
- p 模 24 不等于 1 或 19；
- `⌊(p−1)/4⌋` 的二进制数字和为奇数。

最后一个条件针对 `⌊(p−1)/4⌋`，不能替换为 p 的数字和。第一项恰是“5 为模 p 原根”，所以删除另外的筛选后即得到基数 5 的 Artin 正下密度结论。取 ε<1/12 也直接得出联合筛选集合无穷。文件服务于 Beal 路线，不妨碍其端点已经包含 Artin 型内容。

证明的 split-count 分支经过 `Beal55Via.four`、[`Beal55SplitPrimeEstimate`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Beal55SplitPrimeEstimate.lean) 以及 [`.ExplicitFormula`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Beal55SplitPrimeEstimate/ExplicitFormula.lean#L688)，后者实际调用 `OaiDec12B05ExtendedRiemannHypothesis`。ERH 由仓库定理项内部供给，最终签名没有 ERH 条件参数。这区别于“假设 ERH 的条件定理”，但也不等于本报告独立验证了该 ERH 导入闭包。

[Hooley 1967](https://doi.org/10.1515/crll.1967.225.209) 已在相关 GRH 下给出固定可容许底数的标准 Artin 密度结果，因此普通基数 5 的 GRH 派生无穷性不应另算独立解决另一猜想。这里值得单独记录的是与同余和数字奇偶筛选的联合结论；本轮检索尚未确认这一精确组合的文献优先权，故标为候选增量，不标为已确认原创。

### 4.2 p=l²+m² 且 l 为素数的薄族

[`Anon12Artin`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Anon12Artin.lean) 对每个满足 `¬ IsSquare b.natAbs` 的整数 b，声称存在 c>0，使充分大自然数 X 的区间 (X/2,X] 中，至少 `cX/(log X)²` 个素数 p 满足 `p=l²+m²`、l 为素数，并且 b 在模 p 为单位且阶等于 p−1。这里绝对值非平方的限制比常见有符号 Artin 可容许底数条件更窄，尤其排除了绝对值为平方的所有负整数。

由于 `X/(log X)²→∞`，这个端点蕴含每个允许底数的 Artin 无穷性版本，且原根素数落在指定薄族；对正整数底数，它涵盖所有正非平方整数。该下界本身不蕴含它们在全体素数中正密度，也不提供标准 Artin 常数的渐近式。

端点用 `Selberg.window_result`、`Selberg.small_result` 和 `Ray.gaussian_fields` 装配筛法。已追踪的实际调用为 `small_result → small_distribution → ray_counts → dyadic_split → beal55_split_prime_estimate_main → chebyshev_psi_estimate → OaiDec12B05ExtendedRiemannHypothesis`；其中 [`SplitCounts.dyadic_split`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Anon12Artin/SplitCounts.lean) 明确取用 Beal55 的分裂素数估计。故这是复用同一 ERH 解析底座的薄族强化主张，不能把 ERH 本体及各层包装都算成独立突破。其精确薄族的既有文献比较仍未完成，不能据名称或定理体直接宣布首创。

## 5. 椭圆 Artin：集体生成计数渐近式，不保证密度为正

[`Ogp14Artin`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Goldbach/Ogp14Artin.lean) 从整数 Weierstrass 模型得到 Q 上椭圆曲线，显式排除 13 个有理 CM j 值，要求 r≥7 个有理点 P₁,…,Pᵣ 在 Z 上线性独立。它统计良约化素数 p，使这些点的约化**共同生成**整个 E(F_p)，声称存在 D∈[0,1]，对每个 ε>0 有

`| count(X) − D Li(X) | ≤ C X^(1−(r−6)/(6r+4)+ε)`。

这是 [Lang–Trotter primitive-points 方向](https://doi.org/10.1090/S0002-9904-1977-14310-3) 的高秩集体生成版本。共同生成是每个有限群元素都可写成全部约化点的整数线性组合；一个非循环群也可能被多个点共同生成，所以不能改写为存在一个原始点生成整群。

**端点没有 D>0。** r=7 时幂次节省为 1/46；若另有 D>0 且取 ε<1/46，误差才是 Li(X) 的低阶项，从而得到正密度。但当前声明允许 D=0，此时只给出上界，不能单由该端点宣布无穷多个生成素数。

这次已不是早期 #10750 中的“理想计数输入待完成”：最终证明把 [`Ea14DegreeOneCount`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Ea14DegreeOneCount.lean) 传给 `IdealCount.DegreeInput`，再调用 `Cutoff.approximate`、`local_limit` 与 `density_bounds`。前者以 `EAOne.from_psi Conjectures.Erdos.Ea14IdealPsi` 结束；[`Ea14IdealPsi`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/Ea14IdealPsi.lean#L162) 的实际估计来自 `Beal55Split.chebyshev_psi_estimate`，继而回到上节的 OAI ERH 调用链。一个文件导入了其他 ERH 模块，不等于实际估计就取自那个导入；本报告以被调用定理为证。

来源手稿见 `OurGoldbachProofs/anon-manuscript` 的固定 [revision](https://github.com/OurGoldbachProofs/anon-manuscript/blob/75590405a91ea48d3ace18177d47649ecce30220/14-non-cm-elliptic-artin-and-sharp-points/paper/full-quotient.tex)。手稿及仓库验收记录是来源归属，不等同于已建立的同行评议或本轮独立复核。

## 6. Merel 与 Beal：能记录的环节及仍未闭合的范围

### 6.1 全维统一扭点不是 Merel 1996 的直接重述

Merel [1996 年定理](https://doi.org/10.1007/s002220050059) 处理数域上椭圆曲线的扭点统一有界性。固定任意维数 g 及数域次数 d、对全部 g 维阿贝尔簇给出统一扭点界，是更广的猜想；不能把经典一维定理当作已覆盖全部维数。

最终快照中，已读的 [`MerelGeometricTorsion`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/MerelGeometricTorsion.lean) 确实有证明体，给出特征零代数闭包上 n-扭点数 n^(2g)；[`MerelMulDegree`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/MerelMulDegree.lean) 处理乘法映射次数；[`MerelPrimeLevel`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/lean/Conjectures/Erdos/MerelPrimeLevel.lean) 在 p-扭点数为 p^r 时构造有限 Galois 分点域，次数整除 `∏_{j<r}(p^r−p^j)`。这些是有内容的几何与表示论环节。

但 n^(2g) 是随 n 增长的几何扭点计数；分点域界也随 p 增长。它们各自没有给出只依赖 (g,d) 的有理扭点总界。本轮没有定位到全维目标的闭合总端点，因此不把这些 helper 的存在升级为全维猜想已解决，也不声称仓库全部 Merel helper 仍开放。

[#10684](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10684) 指向的外部 [`AllGMerel/MainAssembly.lean`](https://github.com/OurGoldbachProofs/abelian-surface-uniform-torsion/blob/06b888500756a25e94f4f8ad4b43a9bbd278800c/lean/AllGMerel/MainAssembly.lean#L196-L212) 在该固定 revision 保留 Laws、h4–h6、weak Lang 等装配输入。其 [手稿](https://github.com/OurGoldbachProofs/abelian-surface-uniform-torsion/blob/06b888500756a25e94f4f8ad4b43a9bbd278800c/paper_yau_journal/main.tex#L126-L134) 使用包括正超越次数在内的有限生成特征零域上的强 Bombieri–Lang 输入，经弱 Lang 非稠密性和模空间 / 纤维幂路线服务统一性。仅有数域版本不能未经论证就替代这个域范围。这个关系值得记录为 Bombieri–Lang 方向的证明责任，尚不足以认定本轮已经验证了全维扭点闭包。

### 6.2 特定 Beal 指数族的显式条件接口

[#10878](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10878) 的 [`BealEight`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c8b17f62498809b6253d0336401b942360b878d3/research/reference-proofs/BealEight.lean) 保留 `assemble (hd : Dyadic) (ht : Three) (hn : Nine) : Target`。其对象是 x³+y⁴=z^p、p≡13 mod24 的特定族及带符号倍数。这里三个输入确实是显式前提，与前面已由 theorem 项供给的 Skolem 输入情形不同。它可以记录为 Beal / 广义 Fermat 路线的条件环节，不能由这一文件推断完整 Beal 猜想已证，也不能据它推断仓库其他 Beal 模块的状态。

## 7. 未合入提案和覆盖边界

在本轮采集的头提交中，[#10822](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10822) 是实质性的 11 状态素性判定机器核心，未据此建立素数 Goldbach 端点；[#10677](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10677) 的矩阵行列式方案虽有 PR 正文论述，差异主要为任务登记，不能按正文替代最终定理。有限 rough-fifth 的 [#10954](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10954) 与 [#11014](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11014) 自述仍留 Lean 证明或全局 / 跨行抵消环节。它们的采集头 SHA 单列于证据包，不混入冻结 main 的已交付结果。

本轮先筛选 #10613 后的 PR 元数据与非 CI 标题条目，再针对研究参考证明和自动合并后的最终端点追踪。标题过滤不能代替证明交付审计；最终端点的提交记录正是为避免遗漏 CI 合并中的数学内容而补充。本报告没有声称遍历全部依赖、完整审计所有文件，亦未把一次树差异采集中的 added 标记或文件总数作为新证明覆盖证据。

文献确认强度也须分开：Morton–Silverman、Merel、Lang–Trotter 与 LICS 2022 的书目信息已通过 DOI / Crossref 对照；这确立问题归属，不认证 2026 年仓库结论的正确性。Artin 精确数字筛选与薄族结论的文献优先权尚未确立。上述结果应以“仓库声明及其实际供给的证明链”记录，后续若要认证，需对有效 Vojta / 模型搜索与 ERH 底座进行独立评审；本轮没有执行这些验证。
