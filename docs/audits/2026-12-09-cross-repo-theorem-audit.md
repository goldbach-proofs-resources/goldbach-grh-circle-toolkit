# 跨仓库 Lean 定理审计归档（2026-12-09）

## 范围与方法

本归档整理对公开仓库 `goldbach-proofs` 及 `Visio-Vanitas` 名下 Lean 4 / 数论相关仓库所做的定理级扫描。下表中的来源均固定到公开 commit。审计结合 Git tree 盘点、声明签名提取、分层抽样，以及对候选声明和前提的定点阅读。静态文本计数仅用于说明扫描规模，不代表证明通过数或内核认证数；大仓库的路径盘点也不表示逐一定理审查。

按去重后的主题簇统计：**A 类 11、B 类 9、C 类 8、D 类 4**，另有 **U 类待定 9**。这些是本次审计的主题计数，不是工具库模块或声明总数。A01 后由 [PR #470](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/470) 合并，合并提交为 `f50bd40e0ac1f2c93b56e3a2f96764f6ea88f8e0`。A02–A11 仍为候选。本归档不提交 Lean 代码，也不声称这些候选已在工具库编译。

主仓覆盖包括 46,896 条 Lean 路径的 tree 盘点；另对 `Conjectures` 的 14 个簇各抽取 5 个文件，共 70 份样本、104,181 行源码及 4,363 个文本层声明命令。样本中没有直接命中 `sorry` / `admit` / `axiom` 词元；这不等于传递依赖公理审计或内核认证。对下列 Visio 仓库，能获取的文件数、行数和声明文本数按来源表记录；机器提取在 `let` 等结构处可能不完整，固定 commit 的原始 Lean 源码才是最终依据。

## 固定来源快照

| 仓库 | 固定 commit | 公开快照与许可信息 |
|---|---|---|
| [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/973bfd113bf6cbe80f4bd3b008e888def801b414) | `973bfd113bf6cbe80f4bd3b008e888def801b414` | 盘点 46,896 条 Lean 路径；抽检 `Conjectures` 与 `Migrated`。根目录 Apache-2.0；`Migrated` 必须按子目录追溯许可与归属。 |
| [Visio-Vanitas/goldbach-sieve-parity-toolkit](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/tree/45d84ca2e8d1cbf91c205cdf0f42d087002edae4) | `45d84ca2e8d1cbf91c205cdf0f42d087002edae4` | 49 个 Lean 文件、92,992 行、2,537 个 theorem/lemma 文本声明；Apache-2.0。README 署名 Anon.；UyNewNas/MathlibNt 通知仅适用于注明的来源片段。 |
| [Visio-Vanitas/goldbach-chowla](https://github.com/Visio-Vanitas/goldbach-chowla/tree/963361c85a9920abcf38ea93133ed7d69a134bfa) | `963361c85a9920abcf38ea93133ed7d69a134bfa` | 22 个 Lean 文件、92,947 行、2,470 个 theorem/lemma 文本声明；Apache-2.0；第三方来源通知仍需逐段保留。 |
| [Visio-Vanitas/linnik-goldbach-k3-grh-eh](https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh/tree/fd881078060b8813d124fba223c2d093e335895e) | `fd881078060b8813d124fba223c2d093e335895e` | 92 个 Lean 文件、57,246 行、2,131 个 theorem/lemma 文本声明；Apache-2.0。识别出 30 个命名空间包装重复文件，未将其重复计为独立贡献。 |
| [Visio-Vanitas/neg-moments-grh](https://github.com/Visio-Vanitas/neg-moments-grh/tree/02b57c825391cb355bb86493d6c5e3498b312916) | `02b57c825391cb355bb86493d6c5e3498b312916` | 110 个 Lean 文件；重点完整阅读 14 个初等 `MertensRH` 模块。Apache-2.0；需保留仓库 NOTICE。 |
| [Visio-Vanitas/buchstab-switching](https://github.com/Visio-Vanitas/buchstab-switching/tree/9ec62da6f397948f98a60e16ab9a62d982e5eaa2) | `9ec62da6f397948f98a60e16ab9a62d982e5eaa2` | k3：158 个 Lean 文件、2,529 个文本声明；k4：12 个 Lean 文件、32 个 theorem 文本声明。LICENSE 仅在 k3 目录，正文与标准 Apache 许可有实质差异；未将其视为覆盖 k4 或 peer 内容。 |
| [Visio-Vanitas/goldbach-polylog-bose-chowla](https://github.com/Visio-Vanitas/goldbach-polylog-bose-chowla/tree/cec3cb9f1965196e3508b19d32b0769f2bb30235) | `cec3cb9f1965196e3508b19d32b0769f2bb30235` | 核对 Bose–Chowla 签名及 GRH 入口闭包；Apache-2.0。 |
| [Visio-Vanitas/goldbach-single-n-shifts](https://github.com/Visio-Vanitas/goldbach-single-n-shifts/tree/bf72d593a684aaaba13140ee819e8de7d9fff4d5) | `bf72d593a684aaaba13140ee819e8de7d9fff4d5` | 46 个 Lean 文件、103,161 行、2,640 个 theorem/lemma 文本声明；阅读 Core、Interpolation、Assembly；Apache-2.0。 |
| [Visio-Vanitas/lean-prune-tools](https://github.com/Visio-Vanitas/lean-prune-tools/tree/a694df355bd35c3fe4c03363df04bc904a71d767) | `a694df355bd35c3fe4c03363df04bc904a71d767` | 2 个 Lean 文件、311 行、17 个 theorem 文本声明；核对 Soundness 图不变量；Apache-2.0。 |
| [Visio-Vanitas/goldbach-below-two](https://github.com/Visio-Vanitas/goldbach-below-two/tree/60d0d51c4b8e2813d26611c9a321fe2906b791f0) | `60d0d51c4b8e2813d26611c9a321fe2906b791f0` | 此快照未发现 Lean 源码，也未发现明确 LICENSE；本审计不允许复制或改编代码。 |
| [Visio-Vanitas/riemann-hypothesis](https://github.com/Visio-Vanitas/riemann-hypothesis/tree/75e2012dcc6f3093e223ef8d327b88395ff7d27c) | `75e2012dcc6f3093e223ef8d327b88395ff7d27c` | README 明确说明实现未获复用许可；不复制或改编实现。 |
| [Visio-Vanitas/walsh-dirichlet-uncertainty](https://github.com/Visio-Vanitas/walsh-dirichlet-uncertainty/tree/51a849f10d7c6dbd233561c4a15b3f79f5ed8a2f) | `51a849f10d7c6dbd233561c4a15b3f79f5ed8a2f` | 1 个 Lean 文件、289 行；完整阅读该文件与 README。未发现 LICENSE、COPYING、NOTICE 或 README 授权声明；不允许复用。 |
| [Visio-Vanitas/dual-smale-conjecture](https://github.com/Visio-Vanitas/dual-smale-conjecture/tree/ae95e8ecfe0e322a112fdbc2cc9decbc238befe2) | `ae95e8ecfe0e322a112fdbc2cc9decbc238befe2` | 盘点 279 个 Lean 文件、69,829 行；与本工具库相关性低，未进行逐文件语义审查。 |

## A 类：可独立复用候选（11）

以下为候选主题，不代表已抽提或已编译通过。依赖描述来自静态签名和重点闭包阅读；难度为改编估计。路径与行号对应上节固定 commit。

| ID | 候选主题与公开来源 | 依赖、难度、许可 | 状态与排重结论 |
|---|---|---|---|
| A01 | 奇素数有限集的 Jacobi 符号恒等式及所有素数均为 `1 mod 4` 时的推论：[`lean/SieveParity/AlgebraicIdentities.lean:350–519`](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/AlgebraicIdentities.lean#L350-L519)。主要声明为 `sqfArithDeriv`、`lagarias_derivative_jacobi`、`lagarias_derivative_jacobi_one_mod_four`。 | Mathlib；低；Apache-2.0；README 署名 Anon. | **已由 #470 合并。** 审计时在目标模块及所查 Open PR 中未发现等价 API。必要前提不能删：例如把集合中的素数条件放宽到任意奇数，`{3,9}` 会使 Jacobi 符号为 0，而符号公式右侧为 1。该有限反例只说明假设边界，不替代 Lean 证明。 |
| A02 | 有序除数系数 `ζ^k`、素数幂 multichoose，以及 `τ_k τ_l ≤ τ_(kl)`、`τ_k^r ≤ τ_(k^r)`（输入非零）：[`lean/GoldbachChowlaUpstream/FareyHyperbolaRectangles.lean:5166–5281`](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/GoldbachChowlaUpstream/FareyHyperbolaRectangles.lean#L5166-L5281)。 | Mathlib `ArithmeticFunction`；中；Apache-2.0；适用时保留 UyNewNas/MathlibNt 来源通知。 | 比现有普通 `τ₂` 次幂增长界更一般。 |
| A03 | 有限 Hermitian 核、非负参数及 `R=2^m` 时的谱 Hölder：[`lean/GoldbachChowla/Reductions/Stage3MinorSplit.lean:2633–2816`](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/GoldbachChowla/Reductions/Stage3MinorSplit.lean#L2633-L2816)。 | Mathlib；中；Apache-2.0；需抽出局部矩阵幂闭包。 | 现有一次 Cauchy 界不包含任意二次幂迭代；Hermitian 条件不可删除。 |
| A04 | 有限幂和几何界推出每个根的模界：[`lean/GoldbachChowlaUpstream/FareyHyperbolaRectangles.lean:4351–4435`](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/GoldbachChowlaUpstream/FareyHyperbolaRectangles.lean#L4351-L4435)。 | Mathlib Cesàro / 复分析；中；Apache-2.0，保留来源通知。 | 工具库未见该有限根与幂和接口。 |
| A05 | Möbius 函数乘 rough 指示函数等于 smooth 除数卷积：[`lean/GoldbachChowla/LichtmanCore.lean:143–271`](https://github.com/Visio-Vanitas/goldbach-chowla/blob/963361c85a9920abcf38ea93133ed7d69a134bfa/lean/GoldbachChowla/LichtmanCore.lean#L143-L271)，`rough_mobius_divisor_identity` 位于 `:201`。 | Mathlib；低至中；Apache-2.0。 | 不同于现有带 log 权或最小素因子截断的恒等式。 |
| A06 | 平均线性 cutoff 的 Mellin 变换与反演，含连续性、竖线可积性，适用于 `σ>0`：[`lean/GoldbachChowlaUpstream/GrhProgressionError.lean:63–283`](https://github.com/Visio-Vanitas/goldbach-chowla/blob/963361c85a9920abcf38ea93133ed7d69a134bfa/lean/GoldbachChowlaUpstream/GrhProgressionError.lean#L63-L283)。 | Mathlib Mellin；中；Apache-2.0，逐段保留通知。 | 扩展了现有单位 Riesz / `σ≥1` 子计算。 |
| A07 | `k≥3` 时模 `2^k` 的奇平方根，以及给定模 8 同余条件下的二阶单位实字符平凡性：[`lean/GoldbachChowla/MajorArcAndSiegel.lean:227,267`](https://github.com/Visio-Vanitas/goldbach-chowla/blob/963361c85a9920abcf38ea93133ed7d69a134bfa/lean/GoldbachChowla/MajorArcAndSiegel.lean#L227-L267)。 | Mathlib；中；Apache-2.0。 | 一般 `2^k` 结论不同于工具库已有的固定模数结果。 |
| A08 | 两两不交素数块、每块命中且平方自由支撑下的移位 Ramaré 精确权恒等式：[`lean/GoldbachChowla/LichtmanCore.lean:50–136`](https://github.com/Visio-Vanitas/goldbach-chowla/blob/963361c85a9920abcf38ea93133ed7d69a134bfa/lean/GoldbachChowla/LichtmanCore.lean#L50-L136)，`ramare_exact_weight_identity` 位于 `:72`。 | Mathlib；中；Apache-2.0。 | 与已有平均分母恒等式不同，新增选中素数剔除接口；平方自由、互不交和命中条件限定结论范围。 |
| A09 | `M≥3`、`r≥0` 且 M 个等间隔投影均不超过 `r cos(π/M)` 时，推出向量范数不超过 `r`：[`lean/LinnikK3/Constants.lean:59–141`](https://github.com/Visio-Vanitas/linnik-goldbach-k3-grh-eh/blob/fd881078060b8813d124fba223c2d093e335895e/lean/LinnikK3/Constants.lean#L59-L141)。 | Mathlib 三角函数 / 复数 argument / 取整；中；Apache-2.0；README 署名 Anon. | 对比 Fejér 谱包络相关工具后，未发现由有限半平面证书推出圆盘范数界的接口。 |
| A10 | 正尺度且 `log X≥1` 时，对指数成本与对数成本平衡给出最优上下界：[`lean/MertensRH/Scales.lean`](https://github.com/Visio-Vanitas/neg-moments-grh/blob/02b57c825391cb355bb86493d6c5e3498b312916/lean/MertensRH/Scales.lean)、[`lean/MertensRH/ContourBalance.lean`](https://github.com/Visio-Vanitas/neg-moments-grh/blob/02b57c825391cb355bb86493d6c5e3498b312916/lean/MertensRH/ContourBalance.lean)。 | Mathlib `exp`、`log`、`rpow`；中；Apache-2.0，并保留 NOTICE。 | 与 AP theta 单调性及 Perron 端点界不同。 |
| A11 | 右边界弦 / profile 衰减、最终预算界及 little-o 结论：[`lean/MertensRH/RightEdgeChord.lean`](https://github.com/Visio-Vanitas/neg-moments-grh/blob/02b57c825391cb355bb86493d6c5e3498b312916/lean/MertensRH/RightEdgeChord.lean)、[`lean/MertensRH/RightEdgeAsymptotics.lean`](https://github.com/Visio-Vanitas/neg-moments-grh/blob/02b57c825391cb355bb86493d6c5e3498b312916/lean/MertensRH/RightEdgeAsymptotics.lean)、[`lean/MertensRH/DynamicBlocks.lean:138–148`](https://github.com/Visio-Vanitas/neg-moments-grh/blob/02b57c825391cb355bb86493d6c5e3498b312916/lean/MertensRH/DynamicBlocks.lean#L138-L148)。 | Mathlib 凸性 / 积分 / 渐近；中；Apache-2.0，并保留 NOTICE。 | 形式化的是显式 profile；不是实际 L 函数的无条件界。 |

A10–A11 的解析结论依赖声明中显式给出的输入，不能改述为 zeta 或 L 函数的无条件估计。有限计算探针仅辅助查验边界，不是证明依据。

## B 类：已覆盖或重叠（9）

| ID | 主题簇 | 覆盖依据 |
|---|---|---|
| B01 | 有限 DFT 反演、离散 Parseval 与剩余类正交。 | 目标 Fourier API 已有有限群反演 / 正交接口；抽检的来源签名包括主仓 [`lean/Conjectures/Goldbach/FourierInversion.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/973bfd113bf6cbe80f4bd3b008e888def801b414/lean/Conjectures/Goldbach/FourierInversion.lean) 与 `goldbach-single-n-shifts` 的 [`lean/SingleNShifts/Core.lean:248`](https://github.com/Visio-Vanitas/goldbach-single-n-shifts/blob/bf72d593a684aaaba13140ee819e8de7d9fff4d5/lean/SingleNShifts/Core.lean#L248)。 |
| B02 | Linnik 连续 Parseval。 | `ContinuousParsevalTrigKit` 对有限支撑、复权和移位区间提供更一般接口。 |
| B03 | 基本 Ramanujan 和恒等式与界。 | 目标已有 Möbius、gcd 范数及平方自由消失等 Ramanujan 工具接口。 |
| B04 | Bonferroni 与交替二项式和。 | 审计时公开 PR 集合中的 #192 已覆盖同类主题；k4 来源也直接使用 Mathlib 的交替组合和恒等式。此处只记录主题重叠，不复述在途证明细节。 |
| B05 | H-adic 行列式整除。 | `SparseFourierSpacingKit.modulus_dvd_determinant` 覆盖整除核心；转成来源使用的同余 / 符号表达属于接口转换。 |
| B06 | Minor divisor bounds。 | `ArithmeticDivisorConstantsKit` 已覆盖；来源明确保留 Crescent12138 归属，包装副本不算独立新工具。 |
| B07 | 普通有限 Cauchy–Schwarz 与二阶矩推出正比例下界。 | 目标已有有限 Cauchy 工具；来源中额外结论以显式二阶矩为前提。 |
| B08 | 非单位 von Mangoldt 恒等式与基本特征和。 | 抽检签名与目标 Mangoldt / character 接口相符。 |
| B09 | 普通 CRT、基础 Rankin 与 Liouville 乘法工具。 | 目标已有 CRT 和筛权基础功能；这不覆盖独立的 A01 Jacobi 恒等式或 A02 一般除数矩界。 |

## C 类：真实但任务绑定的胶水（8）

| ID | 主题簇 | 不适合沉淀为通用模块的边界 |
|---|---|---|
| C01 | sieve 的任务专用 CRT/Cramer、`1+1` mimic 与 automorphic 接口。 | 依赖固定多变量坐标和原任务定义；这些接口假设本身不是新解析估计。 |
| C02 | Chowla H-adic 状态与阶段组装。 | 最终接口显式接受 hGRH，且绑定多种状态 / fiber 参数；保留在来源项目。 |
| C03 | Linnik 固定 margin 证书与 GRH/EH 模型组装。 | 已将通用 polygon 结果单列为 A09；其余为具体证书和前提拼接。 |
| C04 | 负矩中的曲线包络、轮廓几何和 block-deficit 模型。 | 依赖显式 Euler–Maclaurin、体积、可积性或预算输入；是条件模型，不等于已证明的 zeta 估计。 |
| C05 | single-n 插值与最终组装。 | 插值上界作为输入；最终结果另需解析输入及 hGRH。 |
| C06 | Buchstab k3/k4 reduction 与固定 `1+4` 权。 | k4 reduction 需要解析输入，或条件输入加 hGRH，不能简写成 GRH 已推出的无条件工具。 |
| C07 | `lean-prune-tools` OLean pruning 与 `closeFix_sound`。 | soundness 结论要求 `allNodes` 完整枚举；图不变量真实，但属于构建 / 剪枝工程主题。 |
| C08 | 主仓 RotationNorm、固定阈值及包装器。 | RotationNorm 是直接派生的平方和恒等式；抽检的加权 PNT 包装器显式假设 `θ(x)/x → 1`，不能称为已证明 PNT。 |

## D 类：有具体依据的证明边界风险（4）

以下结论仅针对固定来源中的具体接口或文件，不表示整个仓库空真、不健全或 kernel 无效。

| ID | 固定公开路径与行号 | 可观察事实与结论边界 |
|---|---|---|
| D01 | [`k3/BuchstabSwitching/External/CharacterSums/DirichletGRH.lean:28–33`](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k3/BuchstabSwitching/External/CharacterSums/DirichletGRH.lean#L28-L33) | `ExplicitPrimeInAPPremise` 允许 main term 直接取实际计数、error 取 0，因此接口强度不足以表达有实质内容的 GRH 估计。这不是 `False.elim`，也不能据此指称整个仓库不一致。 |
| D02 | [`k3/comparator/ChallengeK3Reduction.lean:81,95,101,108`](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k3/comparator/ChallengeK3Reduction.lean#L81-L108) | challenge/comparator 文件中有四处显式 `sorry` 占位；这些 `Challenge*.lean` 中的 `sorry` 属于 `lake comparator` 的目标规范约定。生产库入口不导入这类文件，因此这些占位不能作为已闭合结果采入。 |
| D03 | [`k4/lean/AllEvenOnePlusFour/Challenge.lean:60–62`](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k4/lean/AllEvenOnePlusFour/Challenge.lean#L60-L62) 与 [`k4/lean/AllEvenOnePlusFour/comparator/ChallengeReduction.lean:56–62`](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k4/lean/AllEvenOnePlusFour/comparator/ChallengeReduction.lean#L56-L62) | 两个 challenge 文件共三处显式 `sorry` 占位。这些 `Challenge*.lean` 中的 `sorry` 属于 `lake comparator` 的目标规范约定；生产库入口不导入这些文件，不能因此将普通 reduction 一并说成未完成。 |
| D04 | [`lean/GoldbachPolylog/GrhPolylogBoseChowla.lean:38,143`](https://github.com/Visio-Vanitas/goldbach-polylog-bose-chowla/blob/cec3cb9f1965196e3508b19d32b0769f2bb30235/lean/GoldbachPolylog/GrhPolylogBoseChowla.lean#L38-L143) | 文件声明并调用 `dirichlet_grh : DirichletGRH`，入口还接受解析输入。该闭包不属于 Tier 1 纯 Mathlib；本条不声称 GRH 假设为假，也不声称绕过 kernel。 |

没有足够依据将其他来源整体归为“空真”或“水定理”。文本搜索没有命中活动 `sorry` / `axiom` 不等于传递公理审计。D02–D03 记录的是 `lake comparator` 的目标规范占位，生产库入口不导入这些 `Challenge*.lean` 文件；D01 是输入过弱，D04 是具名 GRH 公理，四者性质不同。

## U 类：待定候选（9）

以下主题尚未归入 A–D。内容只概述公开签名与待办工作，不发布 open / submitted 任务的证明细节。

| ID | 候选主题 | 待完成审查 |
|---|---|---|
| U01 | 主仓有限矩阵分解：阶数至少为 2 的矩阵可写成两个可逆矩阵之和，含 Field 与 `ZMod` 版本（[`lean/Conjectures/Goldbach/R20MatrixUnitSumField.lean:360`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/973bfd113bf6cbe80f4bd3b008e888def801b414/lean/Conjectures/Goldbach/R20MatrixUnitSumField.lean#L360)、[`lean/Conjectures/Goldbach/R20MatrixUnitSumZmod.lean:526`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/973bfd113bf6cbe80f4bd3b008e888def801b414/lean/Conjectures/Goldbach/R20MatrixUnitSumZmod.lean#L526)）。 | 签名仅依赖 Mathlib，主仓根许可为 Apache-2.0；仍需完整比较目标语义并核对局部证明 / 公理闭包。 |
| U02 | 奇模上任意元素可写成两个单位之和（[`lean/Conjectures/Goldbach/R20ZmodUnitSumOddComplete.lean:91`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/973bfd113bf6cbe80f4bd3b008e888def801b414/lean/Conjectures/Goldbach/R20ZmodUnitSumOddComplete.lean#L91)）。 | Mathlib-only 候选；需与既有单位和及环提升工具排重。 |
| U03 | 一般 Bose–Chowla 多重集唯一性及 `s! |Z|^s` 能量界（[`lean/GoldbachPolylog/PolylogBoseChowla.lean:93,143,195,219`](https://github.com/Visio-Vanitas/goldbach-polylog-bose-chowla/blob/cec3cb9f1965196e3508b19d32b0769f2bb30235/lean/GoldbachPolylog/PolylogBoseChowla.lean#L93-L219)）。 | 应单独审查纯组合部分，不因同仓 GRH 入口而一概否定；仍需完成工具库排重。 |
| U04 | 有限特征 2 立方相关的桥接结论，带有界函数与维数前提（[`lean/Conjectures/TwinPrimes/Char2ChowlaGowersHypercubeBridge.lean:413`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/973bfd113bf6cbe80f4bd3b008e888def801b414/lean/Conjectures/TwinPrimes/Char2ChowlaGowersHypercubeBridge.lean#L413)）。 | 将完整有限群命题及全部假设与现有有限平均 / Gowers 工具比较。 |
| U05 | 设计中均匀点与点对的二阶矩恒等式（[`lean/Conjectures/LogRank/DesignSecondMoment.lean:3`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/973bfd113bf6cbe80f4bd3b008e888def801b414/lean/Conjectures/LogRank/DesignSecondMoment.lean#L3)）。 | 与现有设计及有限矩 API 比较。 |
| U06 | Linnik dyadic window、stepped Parseval、kernel spacing 与 hyperbolic cutoff Fourier 扩展。 | 普通 Parseval/Cauchy 子计算属于 B；其余窗口和 cutoff 接口需完整语义比较后再定级。 |
| U07 | rough 数的 `y^Ω(n) ≤ n` 及推论 `n < y^k → Ω(n) < k`（[`k4/lean/AllEvenOnePlusFour/AllEvenOnePlusFour/Weights.lean:29–51`](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k4/lean/AllEvenOnePlusFour/AllEvenOnePlusFour/Weights.lean#L29-L51)）。 | 主题通用但较小；Mathlib 排重和 k4 许可范围仍未解决。 |
| U08 | 主仓强末端结论簇，包括抽检到的乘法大筛主题。 | 不按名称定为 A 或 D；继续检查实际依赖、公理闭包和公开状态，不公开 open 任务证明细节。 |
| U09 | Walsh/Dirichlet 两步传递算子不等式及有限 negacyclic 符号和恒等式（[`lean/WalshDirichletUncertainty.lean:78–147,207–239`](https://github.com/Visio-Vanitas/walsh-dirichlet-uncertainty/blob/51a849f10d7c6dbd233561c4a15b3f79f5ed8a2f/lean/WalshDirichletUncertainty.lean#L78-L239)）。 | 已核对签名，但没有明确许可，不能复用；目标语义排重仍未完成。README 描述强于部分声明：传递算子声明是对任意布尔参数的实数不等式，而名为 gamma 比较的声明只是有理数幂比较，本身不推出解析对数指数界。 |

## 许可与 Tier 2 待确认事项

- **没有明确复用许可：** `goldbach-below-two`、`walsh-dirichlet-uncertainty`。仅保留链接和数学价值供沟通授权，未经许可不复制或改编代码。
- **明确不允许复用：** `riemann-hypothesis` 声明其实现未获复用许可，不复制或改编。
- **许可局部且文本有修改：** `buchstab-switching` 的 LICENSE 仅位于 k3，正文与标准 Apache-2.0 有实质差异；未找到覆盖仓库根目录、k4 或 peer 内容的许可声明。复用代码前请管理员确认适用范围及许可条款。
- **逐子目录核查归属：** 主仓 `Migrated` 含第三方来源；不能默认继承根目录 Apache-2.0，需检查各子目录许可、版权通知和固定来源。
- **Tier 2 上游闭包待核：** Buchstab 的 hGRH 与外部前提、Chowla 最终 GRH wrapper、Linnik GRH/EH assembly、single-n 解析输入，以及 polylog 的具名 GRH 公理均需固定上游闭包审查；不应作为 Tier 1 纯 Mathlib 结果提交。许可合规和数学闭包是两个独立门槛。

## 审计限制

本报告基于公开源代码、签名级盘点和部分闭包定点阅读，不认证所有来源定理，不证明所有导入闭包仅依赖标准公理，也不替代 Lean 编译或 kernel 复核。候选评级和难度估计仅适用于表列固定快照。
