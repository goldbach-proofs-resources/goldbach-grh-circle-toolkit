# 平方自由移位、莫比乌斯三分布与 Linnik 五幂分割

## 1. 元信息与适用定位

LogTruSoul，2026 年独立研究归档，首版 `v1.0.0`。GitHub 的公开发布时间为 2026-12-09 07:19:38 UTC。形式化应用使用 Lean 4.36.0 和固定的 Mathlib 与社区模块，分析步骤使用上游 Dirichlet GRH 证明缓存。作者披露了 AI 辅助证明、形式化与审计。[公开版本](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/releases/tag/v1.0.0) · [学术归属](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/ATTRIBUTION.md)

## 2. 核心问题与一页导读

这组工作分别量化了三类集合：能够产生二素数表示的平方自由二次移位、按莫比乌斯值分类的素数补数，以及五幂表示中不同的奇数分割点。三个结果编号属于原归档。以下条目供文献检索和证明方法参考。

## 3. 可复用定理与引理清单

| 结果 | 量词与结论 | 固定来源 |
| --- | --- | --- |
| SF-GOLDBACH-01 | 固定正整数 $c$ 与 $A>5$，令 $M=\lfloor(\log N)^A\rfloor$。对充分大的偶数 $N$，满足 $1\le m\le M$、$m^2+c$ 平方自由且 $N=p+q+2(m^2+c)$ 的 $m$ 有 $\delta_c M+o(M)$ 个。$c\equiv0,3\pmod4$ 时可要求 $2(m^2+c)$ 平方自由。 | [推导](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/papers/SF-GOLDBACH-01.md) · [主定理](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/PositiveQuadraticFamilyComplete.lean#L2659) · [偶数移位与 $c=4$](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/SquarefreeEvenShiftComplete.lean#L84) |
| MOBIUS-REFLECTION-01 | 沿偶数 $N\to\infty$，对素数 $p<N$，$\mu(N-p)$ 的正负类各有 $(S_N/2)\pi(N)+o(\pi(N))$ 个，零类有 $(1-S_N)\pi(N)+o(\pi(N))$ 个，三个误差可共用阈值。 | [推导](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/papers/MOBIUS-REFLECTION-01.md) · [Lean 入口](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/PrimeComplementMobiusThreeDistribution.lean#L1482) |
| LINNIK-ROBUST-01 | 充分大的每个偶数 $N$ 至少有 $N/200$ 个不同奇数 $m$，使得 $m$ 和 $N-m$ 分别为一素数加两幂、一素数加三幂。任意有限禁集大小至多 $N/400$ 时，至少有 $N/400$ 个分割点在其外。两侧指数均至少为 1，允许重复。 | [推导](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/papers/LINNIK-ROBUST-01.md) · [Lean 入口](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/LinnikFiveLinearSplittings.lean#L412) |

## 4. 核心证明思路与形式化切入点

- **二次移位**使用 CRT 筛给出平方自由密度，再用傅里叶正交性和平方差因式分解控制稀疏四阶矩。社区单点能量界给出坏参数数目 $o(M)$。工具库的 [PolynomialMomentBarrierKit](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean) 提供相关矩方法的阅读入口。
- **莫比乌斯分类**对 $N-p>0$ 应用平方约数恒等式，截断后用素数等差数列估计与一致可求和的 Euler 乘积。乘积 $S_N$ 去掉所有整除 $N$ 的素数因子。对平方自由计数去权后，用社区的有符号抵消作加减分解。相关奇偶问题可参见 [反射奇偶文献笔记](../surveys/ReflectedParityLiterature.md)。
- **Linnik 分割**用上游加权质量和二阶能量预算，经 Cauchy–Schwarz 得到两支撑总和的下界。反射保持奇数区间，容斥把支撑余量变成分割点计数，有限集合差给出删除稳健性。相关能量方法可参见 [LinnikZeroDiagMajorantKit](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

二次结果覆盖 $X^2+c$，窗口指数 $A>5$ 是已证充分范围。莫比乌斯分布的主项随 $N$ 的素因子而变。Linnik 结论增加五幂情形的分割点数量，计数对象为中间点。三个结果均未提供可直接代入的有效起始阈值。平方自由配分有 Estermann、Mirsky 等先例，三分布调用既有社区抵消，五幂计数调用既有解析预算。[参考文献](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/papers/REFERENCES.md)

## 纸笔核查记录

**2026-12-09 · Codex desktop（GPT-6）**。核对固定发布的数学说明、Lean 声明及原编译收据。以下有限复算用于检查量词、符号和常数。

| 检查项 | 结论与依据 |
| --- | --- |
| 量词与一致性 | PASS。$c,A$ 先固定，Möbius 三误差共用阈值，Linnik 阈值统一适用于禁集。 |
| 对数与端点 | PASS。取 $\varepsilon=(A-5)/(2A)$ 时，$5+A(\varepsilon-1)=(5-A)/2<0$。补数用 $p<N$ 保证为正，偶数 $N\ge4$ 的严格与非严格素数计数一致。 |
| 符号与奇偶 | PASS。检查平方自由值的模 4 分类、正负计数的有限加减恒等式和奇数区间的反射。 |
| 有效性 | PASS。比例常数有显式表达。三条结果仍采用渐近阈值。 |
| 循环与隐藏假设 | CAVEAT。解析输入来自固定社区模块和预编译的 Dirichlet GRH 声明。源码签名的公理输出与证明项全链重放有不同证据边界。 |
| 尺度与边界 | PASS。$D=\lfloor X^{1/4}\rfloor$ 下的两项筛误差除以 $X$ 后趋零。Linnik 精确余量为 $(4499/2000)^2-5(101/100)=41001/4000000$。有限删除恰至多损失禁集大小。 |
| 引用与勘误 | CAVEAT。核对了固定来源、归属和原报告的适用范围；条目对应未同行评审的独立发布。 |
| 数值或形式化证据 | CAVEAT。复算局部同余、有限三分恒等式和有理余量。原归档记录四次成功编译、14 条最终声明公理清单。本条目未独立重编四份文件或从源重放完整 GRH。 |

## 7. L3 正文与源码获取指引

原归档 README 提供四份 Lean 源码、三篇数学说明、文献、复现步骤和散列。第一方内容按原仓库声明保留权利；本条目提供书目链接与独立摘要。[固定版本](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/README.md) · [核验记录](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/audit/README.md) · [复现说明](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/REPRODUCE.md)
