# On inverses of Vandermonde and confluent Vandermonde matrices (`gautschi-1962-vandermonde-inverses`)

## 1. 元信息与适用定位

Walter Gautschi，[Numerische Mathematik 4（1962），117–123](https://doi.org/10.1007/BF01386302)。核查于 2026-12-27，使用[作者存放于普渡大学的原刊扫描件](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=2)。定位为第 118 页式 (1.4)、(2.1) 和第 119 页 §3 定理 1，特别是式 (3.1)–(3.2)。

本条为 `PARTIAL_TOOL_ONLY`。核查普通 Vandermonde 矩阵的逐行上界，推广到赋范域上的加权系数和。另把它用于[算术张量几何](./openai-2026-arithmetic-tensor-geometry.md)引理 16.6 的一元情形。

## 2. 核心问题与一页导读

给出多项式在一些点上的值，恢复系数会把测量误差放大多少？固定互异节点集 $S$，记
$$
L_x(T)=\prod_{y\in S\setminus\{x\}}\frac{T-y}{x-y}.
$$
Gautschi 按列放节点，矩阵的行从零次幂开始。将 $L_x$ 的系数按升幂排成一行，乘上该矩阵即得到在 $x$ 处为一、其余为零的行。因此定理 1 中的逆矩阵行和可以用基多项式来研究。原文式 (1.4) 取各行绝对值和的最大值。

第一步控制给定节点的权重。第二步处理只能从指定集合 $E$ 取样的情形。若无法用 $D$ 个小球覆盖 $E$，就能取得 $D+1$ 个互相分开的点，统一控制上式的分母。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

[`BoundedInterpolationKit`](../../../lean/GoldbachCircleToolkit/BoundedInterpolationKit.lean) 中有三条独立声明。

- `sum_norm_coeff_basis_le` 将式 (3.1) 写成逐行、任意截断的加权形式。对 $w\ge 0$ 和自然数 $m$，
  $$\sum_{k<m}\lVert[T^k]L_x\rVert w^k\ \le\ \prod_{y\in S\setminus\{x\}}\frac{w+\lVert y\rVert}{\lVert x-y\rVert}.$$
  当 $x\in S$、$w=1$、$m=|S|$ 时，左端包括这一行全部系数。若 $x\notin S$，按同一乘积可把 $x$ 看作额外插入的节点。
- `exists_separated_of_measure` 适用于带测度的伪度量空间。设 $\delta\ge0$，每个以 $E$ 中点为中心、半径为 $\delta$ 的闭球测度至多为 $V$，且 $DV<\mu(E)$。存在 $S\subseteq E$，大小为 $D+1$，不同点之间的距离严格大于 $\delta$。
- `exists_bounded_coeff_recovery` 要求 $\delta>0$，且赋范域中的 $E$ 落在以零为中心的半径 $R$ 闭球内。在上一步的测度假设下，存在同一组节点 $S$ 与系数 $a_{x,k}$，对所有次数至多 $D$ 的多项式及所有自然数 $k$ 满足
  $$[T^k]p=\sum_{x\in S}p(x)a_{x,k},\qquad \lVert a_{x,k}\rVert\le ((1+R)/\delta)^D.$$

[两个示例](../../../lean/Examples/BoundedInterpolationKitDemo.lean) 专门处理复平面。若 $R>0$ 且集合面积占整个圆盘的比例至少为 $\theta>0$，取 $\delta=R\sqrt{\theta/(D+1)}$。令 $B=((1+R)/\delta)^D$。`diskRecoveryDemo` 给出乘子界 $B$，`sampleErrorDemo` 给出逐点误差至多 $\varepsilon$ 时各系数的误差界 $(D+1)\varepsilon B$。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

没有验证原文取等条件、合流 Vandermonde 矩阵的逆或求积公式的数值算法。对 [OpenAI，*Arithmetic tensor geometry*，2026 年 12 月，引理 16.6，第 82 页](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6173-L6196) 只给出一元显式乘子估计。多元情形的纤维选择、递归插值和统一渐近记号都不在本模块内。

## 4. 核心证明思路与形式化切入点

1. 原文式 (2.1) 用初等对称函数来界定分子的系数和。这里逐个乘上 $T-y$。乘以 $T$ 使次数上移，加权和至多乘 $w$。减去 $y$ 倍的原多项式再用三角不等式，得到因子 $w+\lVert y\rVert$。逐项除以 $\lVert x-y\rVert$ 后归纳即可。
2. 已选 $n\le D$ 个点时，闭球并的测度至多为 $nV$。由严格不等式，$E$ 仍有点落在并集外。用 `measure_biUnion_finset_le`，不需要各球不交或集合可测。
3. 取 $a_{x,k}=[T^k]L_x$。对 `Lagrange.eq_interpolate` 的两侧取系数。第一步取 $m=k+1$、$w=1$，非负和控制其中第 $k$ 项。其余节点恰有 $D$ 个，乘积中每个分式都至多为 $(1+R)/\delta$。
4. 由 `Complex.volume_closedBall` 和 $D\delta^2<\theta R^2$ 得到面积预算。选点与输入多项式无关，因此同一权重也可以应用于带误差的观测。

Mathlib 的 `Lagrange.coeff_eq_sum` 给出 $|S|-1$ 次系数的公式，`Lagrange.basis` 定义基多项式。仓库 `PolyDualMarkovKit` 研究导数泛函，`CertifiedInterpolationCellKit` 研究区间上的插值余项。本条给出所有系数的显式权重界和测度选点保证。

## 5. 已知勘误、边界局限与排雷警示

原文第 120 页提醒，式 (3.1) 取等无法反推出全体节点在同一射线上。这里仅使用上界。闭球并的测度预算要严格小于集合的测度。取 $D=1$ 和单点质量时，若放宽为等号就可能选不到两个点。$D=0$ 时只需一个点，乘子界为一。$\delta=0$ 只适用于选点引理，恢复定理需用正分离度作分母。

## 纸笔核查记录

2026-12-27，OpenAI GPT-6 / Codex 自动核查，尚无人工复核。对照原刊第 118、119 页的图像裁片（PDF 第 2、3 页），逐项确认式 (1.4) 取行和，式 (2.1) 的常数项为一，式 (3.1) 的分母逐项排除当前节点。以节点 $0,2$ 为例，两个基多项式为 $1-T/2$ 和 $T/2$，行和分别为 $3/2$ 和 $1/2$。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 先选点及权重，再量化多项式、次数索引和观测误差。 |
| `log_and_boundary_terms` | PASS | 一元示例给出显式的幂界，含零次情形。没有对零乘子直接取对数。 |
| `sign_and_parity` | PASS | 列节点约定与式 (3.2) 的行指标相符，取范数前保留有向差。 |
| `effectiveness_clarity` | PASS | 圆盘分离半径与放大因子都显式。选点为存在性结论。 |
| `circularity_hidden_assumptions` | PASS | 从一次因子直接估计，不调用逆矩阵范数结论。 |
| `scaling_edge_cases` | PASS | 面积按半径平方缩放，闭球排除边界，常数多项式允许单点。 |
| `citation_and_errata` | CAVEAT | 对照作者扫描件和 DOI。第 120 页反例只针对取等逆命题。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译与公理检查通过。另用 Python 整数与有理数复算下述样本。 |

抽验枚举实轴整数 $-3$ 至 $3$ 以及 $\pm i,\pm 2i$ 组成的集合中大小为 1 至 6 的所有子集，共 1485 组。用高斯整数逐因子展开分子，与 $\prod(T+|y|)$ 逐系数比较模平方，再清除公共分母，对所有次数小于节点数的单项式核对系数恢复。覆盖 7018 行、35178 个系数。另对 $0\le D\le100$、$\theta\in\{1,1/2,1/7,1/100\}$、$R\in\{1,3/2,9/10\}$ 复核 1212 组面积预算。

## 7. L3 正文与源码获取指引

[原刊第 119 页](https://www.cs.purdue.edu/homes/wxg/selected_works/section_01/016.pdf#page=3) · [DOI](https://doi.org/10.1007/BF01386302) · [模块归属](../../attribution.d/BoundedInterpolationKit.md)。

仅保留链接、独立数学转述与核查记录。第三方版权归原权利人。
