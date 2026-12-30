# Algebraically Solvable Problems: Describing Polynomials as Equivalent to Explicit Solutions (`schauz-2008-grid-coefficients`)

## 1. 元信息与适用定位

Uwe Schauz，[The Electronic Journal of Combinatorics 15(1)，#R10，2008-01-07](https://www.combinatorics.org/ojs/index.php/eljc/article/view/734)，[DOI 10.37236/734](https://doi.org/10.37236/734)。[arXiv:1212.5694v1](https://arxiv.org/abs/1212.5694v1) 于 2012-12-22 以 *Quantitative Combinatorial Nullstellensatz* 为题存档，书目信息指向上述期刊论文。以下页码按 arXiv v1，核查日期为 2026-12-27。

本条为 `PARTIAL_TOOL_ONLY`。核查第 6 页引理 1.3、第 10 页定理 2.5 以及第 14–16 页定义 3.1、定理 3.2(i) 和 3.3(i)。工具适用于有限多个变量、任意特征的域。

## 2. 核心问题与一页导读

多项式在网格上的取值未必决定整个多项式，但可能已经决定了某个系数。例如在 $\{0,1\}^2$ 上，$X^2$ 与 $X$ 的值相同，因而无法从这些值区分它们的 $X$ 系数。若目标改为 $XY$ 的系数，这两项在 $Y$ 方向都是常数，作一次差分就能一起消去。

令 $S_i$ 为第 $i$ 个坐标上的有限非空节点集，$d_i=|S_i|-1$。对 $t\in S_i$ 记
$$L_{i,t}(T)=\prod_{u\in S_i\setminus\{t\}}(T-u)/(t-u).$$
目标指数为 $e$。使用每个坐标上相应次数的 Lagrange 系数作权重，再把权重相乘。对任意支撑指数 $b\ne e$，只要存在一个坐标 $i$ 使 $b_i\le d_i$ 且 $b_i\ne e_i$，这个单项式对加权和的贡献就为零。不同单项式可以使用不同的坐标。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

[`GridCoefficientKit`](../../../lean/GoldbachCircleToolkit/GridCoefficientKit.lean) 的三个结论都以等式给出系数。

- `coeff_eq_sum_of_moments` 单独抽出第 15 页的线性化步骤。设采样点 $x_j$、权重 $w_j$，在 $P$ 的每个支撑指数 $b$ 上有 $\sum_j x_j^b w_j=\mathbf 1_{b=e}$，则 $[X^e]P=\sum_j P(x_j)w_j$。此步骤只需交换半环，并允许非网格样本及重复点。
- `coeff_eq_sum_grid_of_leading` 对应[定理 3.2(i)](https://arxiv.org/pdf/1212.5694v1#page=14)。若 $e_i\le d_i$ 且满足上面的逐单项式条件，则
  $$[X^e]P=\sum_{x\in\prod_i S_i}P(x)\prod_i [T^{e_i}] L_{i,x_i}(T).$$
- `coeff_eq_sum_grid_top` 对应[定理 3.3(i)](https://arxiv.org/pdf/1212.5694v1#page=16)。若 $\deg P\le\sum_i d_i$，则
  $$[X^d]P=\sum_{x\in\prod_i S_i}\frac{P(x)}{\prod_i\prod_{y\in S_i\setminus\{x_i\}}(x_i-y)}.$$

[示例](../../../lean/Examples/GridCoefficientKitDemo.lean) 给出两种用法。`boxRecoveryDemo` 假设对每个 $i$ 都有 $\deg_i P\le d_i$，直接恢复盒内任意系数。`booleanDifferenceDemo` 取每个 $S_i=\{0,1\}$，只要求总次数至多为变量个数，得到权重 $(-1)^{\#\{i:x_i=0\}}$。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

一般交换环上的整网格、局部化、图着色、永久式和 Chevalley–Warning 型应用均未形式化。这里的第一条引理需要单项式矩条件，不保证任意一组采样点都能恢复系数。第二、三条在直积网格上具体构造权重并验证该条件。

## 4. 核心证明思路与形式化切入点

1. 用 `MvPolynomial.eval_eq'` 逐项展开，交换样本和支撑上的有限和。只有 $b=e$ 一项可能保留。若 $e$ 不在支撑内，则两侧同时为零。
2. 将一元插值恒等式 `Lagrange.eq_interpolate` 应用于 $T^r$，对两边取 $T^s$ 的系数。当 $r<|S_i|$ 时得到 $\sum_{t\in S_i}t^r[T^s]L_{i,t}=\mathbf 1_{r=s}$。用 `Finset.prod_univ_sum` 合并各坐标，对应原文式 (34)–(35)。
3. 若一个支撑指数处处不小于 $d$ 且不等于 $d$，其坐标和就会严格超过总次数上界。故最高混合项满足定义 3.1，对应式 (33)。再用 `Lagrange.leadingCoeff_basis` 化简分母。

**查重。** Mathlib 的 `MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero` 给出非零取值点。仓库 `PolynomialCoordinateListKit` 控制多元零点，`PolyDualMarkovKit` 研究导数泛函。[Cslib Frontier 的公开文档](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/Additive/CombinatorialNullstellensatzDysonAndRegularSubgraph.html) 另列有支撑极大指标的相关公式。本模块独立依据论文证明，可对不处于最高角的指定系数取权，还把非网格样本的单项式检验独立成引理。未使用外部 Lean 库或其实现。

## 5. 已知勘误、边界局限与排雷警示

坐标上的指数必须与该坐标的节点数比较。不能仅凭 $b_i\ne e_i$ 断言矩为零。例如节点 $\{0,1\}$ 上的 $T^2$，按插值多项式取一次项得到一，而实际一次项是零。最高系数公式不要求每个坐标都满足各自次数上界。分母为有向差，在特征不为二时反转单个因子的差会改变符号。

## 纸笔核查记录

2026-12-27，OpenAI GPT-6 / Codex 自动核查，尚无人工复核。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 每个不等于目标的支撑指数各自选取区分坐标，权重先由网格和目标确定。 |
| `log_and_boundary_terms` | PASS | 不涉及对数。单节点的空积为一，目标次数只需严格小于节点数。 |
| `sign_and_parity` | PASS | 分母为当前节点减其余节点，布尔例子在零坐标处产生负号。 |
| `effectiveness_clarity` | PASS | 节点与求和、求积范围均显式，权重不依赖未知系数。 |
| `circularity_hidden_assumptions` | PASS | 一元基多项式的插值性质足以完成证明，没有调用待证的网格公式。 |
| `scaling_edge_cases` | PASS | 包含空变量集、单节点网格、缺失系数、特征二与高次数越界的例子。 |
| `citation_and_errata` | CAVEAT | 两个公开版本题名不同。公式编号依 arXiv v1，一般整网格结论不外推。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译及公理审计通过。另对 110 个小网格作独立模运算检查。 |

数值核对使用 $\mathbf F_2,\mathbf F_3,\mathbf F_5,\mathbf F_7$，将一元基多项式按线性因子展开，再在直积点上直接求和。在满足定义 3.1 的 7458 个单项式与目标组合中，5776 个至少有一个坐标的指数超出网格范围。另核对 575 个总次数受限的最高系数和 396 个布尔差分实例。

## 7. L3 正文与源码获取指引

[期刊条目](https://www.combinatorics.org/ojs/index.php/eljc/article/view/734) · [arXiv v1 第 15 页的证明](https://arxiv.org/pdf/1212.5694v1#page=15) · [模块归属](../../attribution.d/GridCoefficientKit.md)。

仅保留书目、独立数学转述及核查说明。第三方著作权归各自权利人。
