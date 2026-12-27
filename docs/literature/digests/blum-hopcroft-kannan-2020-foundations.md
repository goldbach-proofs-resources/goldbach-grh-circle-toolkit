# Foundations of Data Science (`blum-hopcroft-kannan-2020-foundations`)

## 1. 元信息与适用定位

Avrim Blum、John Hopcroft、Ravindran Kannan，[Cambridge University Press，2020](https://doi.org/10.1017/9781108755528)。[第 3 章](https://doi.org/10.1017/9781108755528.003) 讨论最优子空间和奇异值分解。下文编号均按 [2020-02-27 作者版](https://ttic.edu/blum/book.pdf#page=47)，核查日 2026-12-26。

定位为 `PARTIAL_TOOL_ONLY`。核查 §3.5 的引理 3.5、定理 3.6 和证明（第 47–48 页），并回查第 44 页定理 3.1 关于最佳拟合子空间的论证。只取 Frobenius 范数下的低秩逼近。可用于张量展平、数值秩下界和矩阵压缩的误差预算。

## 2. 核心问题与一页导读

给定矩阵 $A$，允许用秩至多 $k$ 的矩阵 $B$ 近似。若按元素的误差平方求和，最小可能值是多少？教材把实矩阵的每一行看作数据点。给定候选行空间后，逐行正交投影能使误差最小。取前 $k$ 个右奇异向量张成的空间即得到最优截断。

[本仓模块](../../../lean/GoldbachCircleToolkit/FrobeniusApproximationKit.lean) 直接研究任意竞争矩阵 $B$ 的核。核上的每个向量都见到 $A$ 的完整作用，给出误差下界。随后在右奇异向量基上构造取等矩阵，证明不预设极小值存在。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

令 $A,B$ 为 $m\times n$ 的实或复矩阵。令 $\sigma_i$ 为 $A$ 从下标 $0$ 开始的降序奇异值，按重数计、不足补零。调用者可在局部使用 `open scoped Matrix.Norms.Frobenius`。

- `singular_tail_le_frobenius_sq` 给出定理 3.6 的下界。若 $\operatorname{rank} B\le k$，则
  $$\sum_{k\le i<n}\sigma_i^2\le \lVert A-B\rVert_F^2.$$
- `exists_best_rank_le` 把引理 3.5 的截断构造和定理 3.6 的最优性合在一起。对任意自然数 $k$，存在秩至多 $k$ 的 $B$ 达到该尾和，同时给出与每个可行矩阵比较的范数不等式。
- `rank_defect_mul_le` 不需要计算奇异值。若对每个单位向量 $x$ 都有 $\lVert Ax\rVert^2\ge c$，则 $(n-\operatorname{rank}B)c\le\lVert A-B\rVert_F^2$。取 $A=I_n,c=1$，若误差平方至多 $\epsilon^2 n$，就有 $\operatorname{rank}B\ge(1-\epsilon^2)n$。见 [`identityRankDemo` 和 `approximationBudgetDemo`](../../../lean/Examples/FrobeniusApproximationKitDemo.lean)。前者对应 [*Arithmetic tensor geometry* 定理 2.1 第 6 页](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L480-L489) 的单位块估计。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

本条不涵盖教材定理 3.9 的算子范数结论、浮点算法、误差稳定性或最优解唯一性。也没有验证[算术张量几何](./openai-2026-arithmetic-tensor-geometry.md)定理 2.1 中的选块、子式整除或最终双误差比较。

## 4. 核心证明思路与形式化切入点

1. 在 $\ker B$ 中取正交规范基 $(v_j)$。逐行使用 Bessel 不等式，得 $\sum_j\lVert Av_j\rVert^2\le\lVert A-B\rVert_F^2$。基的大小由秩零化度公式给出。
2. 设 $(e_i)$ 是 $A^*A$ 的降序正交规范特征基，展开得 $\sum_j\lVert Av_j\rVert^2=\sum_i\sigma_i^2 w_i$，其中 $w_i=\sum_j|\langle v_j,e_i\rangle|^2$。Bessel 不等式给出 $0\le w_i\le1$，Parseval 等式给出 $\sum_i w_i=n-\operatorname{rank}B$。
3. 以 $\sigma_k^2$ 为阈值，逐项比较 $(\sigma_i^2-\sigma_k^2)w_i$ 与后段的差值。前段非负，后段下界由 $w_i\le1$ 给出。加回阈值项得到尾和下界。证明不用除法，适用于重根和零奇异值。
4. 在前 $k$ 个基向量上保持 $A$ 的作用，其余基向量送到零。像空间由至多 $k$ 个向量生成。换到该正交规范基计算误差，恰好留下尾和。

Mathlib 提供 `LinearMap.sq_singularValues_fin`、`Orthonormal.sum_inner_products_le` 和 `Matrix.frobenius_norm_def`。仓库 `SingularComparisonKit` 给出复线性映射的逐项奇异值扰动界，`ProjectionCostKit` 给出截断谱和的界。两者均未提供实、复矩形矩阵的最小 Frobenius 误差及取等矩阵。本模块只导入 Mathlib。

## 5. 已知勘误、边界局限与排雷警示

例如 $A=I_n$ 时前 $n$ 个奇异值均为 $1$，最小误差平方等于 $\max(n-k,0)$。当 $0<k<n$ 时不同的坐标投影都取等，不能据此断言唯一。$k=0$ 时只有零矩阵可行。$k\ge n$ 或列指标为空时尾和为空。教材采用实矩阵并在非零奇异值范围内写截断，以上边界和复数情形由本模块独立处理。范数若换为算子范数，误差平方公式不再适用。

## 纸笔核查记录

2026-12-26，OpenAI GPT-6 / Codex 自动核查。尚无人工复核。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 任意有限行列指标、任意自然数预算。取等矩阵只依赖目标与预算。 |
| `log_and_boundary_terms` | PASS | 用半开区间求和。若预算大于列数，尾和为零。 |
| `sign_and_parity` | N/A | 不涉及奇偶性或带符号计数。 |
| `effectiveness_clarity` | PASS | 精确最小值，单位阵给出可达常数。 |
| `circularity_hidden_assumptions` | PASS | 先对每个竞争矩阵给出下界，取等构造独立于下界。 |
| `scaling_edge_cases` | PASS | 核查零矩阵、空指标、超额预算、重奇异值和矩形情形。 |
| `citation_and_errata` | CAVEAT | 页码和编号取作者版。出版社目录核对章节和 DOI，不假定排版相同。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 通过编译与公理检查。另用实、复矩阵进行 7056 次数值比较，仅作交叉检查。 |

## 7. L3 正文与源码获取指引

[作者版第 47 页](https://ttic.edu/blum/book.pdf#page=47) · [出版社第 3 章](https://doi.org/10.1017/9781108755528.003) · [模块归属](../../attribution.d/FrobeniusApproximationKit.md)。

作者版仅供个人阅读。此处只提供链接、独立数学陈述与核查记录，不镜像原书。
