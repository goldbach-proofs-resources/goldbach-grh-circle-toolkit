# The Dynamics of Group Codes: Dual Abelian Group Codes and Systems (`forney-trott-2004-dual-group-codes`)

## 1. 元信息与适用定位

G. David Forney, Jr. 与 Mitchell D. Trott，2004。[期刊版](https://doi.org/10.1109/TIT.2004.838340) 载于 *IEEE Transactions on Information Theory* 50(12), 2935–2965。以下定位采用 [arXiv:cs/0408038v1](https://arxiv.org/abs/cs/0408038v1) 的 §V-A，第 12 页。核查于 2026-12-26。

本条按 `PARTIAL_TOOL_ONLY` 收录。用有限离散群的状态空间计算码张量沿一次二分的矩阵秩，适合分析共享坐标、校验关系和带重复标签的关联矩阵。

## 2. 核心问题与一页导读

原文研究群码和对偶码的状态空间、可控性及可观测性。这里只问一个有限问题。给定左右两部分读数，什么时候它们来自同一个码字？把两侧坐标分别合并到阿贝尔群 $A,B$，令 $C\le A\times B$。对平移 $t$，记
$$
M_t(a,b)=\mathbf 1_{(a,b)-t\in C}.
$$
同一个状态的左右读数可以任意拼接。不同状态的读数不能拼接。矩阵中未出现的标签对应零行或零列。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

- Forney–Trott 定理 5.1 前的定义把状态空间写成码对两个单侧子码之和的商。定理 5.2 用投影像对同侧子码取商描述同一个空间。有限离散情形下投影像自动闭。原文的最小实现结论与下述矩阵秩推论应分开引用。
- [`rank_cutMatrix_range`](../../../lean/GoldbachCircleToolkit/AbelianCodeCutRankKit.lean) 允许用有限阿贝尔群 $G$ 和任意两个同态 $f:G\to A,\ g:G\to B$ 参数化 $C=\operatorname{im}(f,g)$。此时 $\operatorname{rank}M_0=|G/(\ker f+\ker g)|$。同一对读数即使有多个原像也只记一次。
- `rank_cutMatrix_mul_card` 给出 $\operatorname{rank}M_t\cdot|C|=|\pi_A C|\cdot|\pi_B C|$。出处为 [*Arithmetic tensor geometry*](./openai-2026-arithmetic-tensor-geometry.md) 定理 A.1，第 92 页及证明中的式 (A.7)，第 96 页。本仓将域推广到任意非平凡交换环，秩取 Mathlib 的 `Matrix.rank`。乘积在自然数中计算。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

此处仅标明本次形式化的边界。没有形式化最小状态实现、定理 5.3 的对偶性、一般拓扑群的闭性问题或后续预印本式 (A.1) 的高斯积分。没有把这些命题用作前提。

## 4. 核心证明思路与形式化切入点

对 $x,y\in G$，若存在 $z$ 同时满足 $f(z)=f(x)$ 和 $g(z)=g(y)$，则 $x-y=(x-z)+(z-y)$ 属于两个核之和。反过来若 $x-y=u+v$ 且 $f(u)=g(v)=0$，取 $z=x-u=y+v$ 即可。

每个商类选一个代表，用其左右读数抽取子矩阵。上述等价关系说明该子矩阵是单位阵，给出下界。每一非零列与某个代表列相等，故代表列张成列空间，给出上界。令 $G=C$ 并取左右投影。两核交为零，子群指数的乘法公式给出自然数等式。仿射平移只置换行列。

Mathlib 的 `Matrix.rank_submatrix_le`、`Matrix.rank_eq_finrank_span_cols` 与 `AddSubgroup.index_ker` 分别提供子矩阵比较、列空间和单核计数。`TensorAdelicSoftMaxKit` 处理误差阈值等标量估计，`SeparatedPolynomialFiberKit.rank_bound` 使用对角矩阵分解。两者均未计算状态商的秩。

## 5. 已知勘误、边界局限与排雷警示

参数群的大小不能替代码的大小。例如 $G=\mathbb Z/4$，两侧同取模 $2$，矩阵是二阶单位阵，码大小为 $2$，参数群大小为 $4$。按原像计重会在特征 $2$ 下得到零阵。若两侧读数独立而形成整个直积，则矩阵全为一，秩为 $1$。零环会破坏这个例子，故显式排除。

## 纸笔核查记录

2026-12-26，GPT-6 / Codex 独立核对有限部分并运行 Lean，尚无人工复核。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 任意二分合并成两组字母表。第一条无需联合单射，第二条允许任意平移。 |
| `log_and_boundary_terms` | N/A | 不取对数或极限。 |
| `sign_and_parity` | N/A | 不涉及筛或符号估计。 |
| `effectiveness_clarity` | PASS | 精确基数等式，无渐近常数。 |
| `circularity_hidden_assumptions` | PASS | 用代表行列证明上下界，无谱泛函或对偶性前提。 |
| `scaling_edge_cases` | PASS | 核对上面的二阶单位阵、满直积、未使用标签与重复参数。 |
| `citation_and_errata` | CAVEAT | 页码和编号仅按 v1 核对，未逐页比对期刊排版。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译模块及[两个例子](../../../lean/Examples/AbelianCodeCutRankKitDemo.lean)并审计依赖。另枚举两侧阶数各为 1 至 6 的循环群的所有子群和平移，在特征 2、3、5 下用消元核对。 |

## 7. L3 正文与源码获取指引

[Forney–Trott 原文，第 12 页](https://arxiv.org/pdf/cs/0408038v1#page=12) · [后续预印本式 (A.7) 的源码定位](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L7367-L7383) · [归属与许可](../../attribution.d/AbelianCodeCutRankKit.md)。

仅提供引文和独立转述。第三方论文版权归原权利人。
