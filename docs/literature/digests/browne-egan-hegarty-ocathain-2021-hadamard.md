# A Survey of the Hadamard Maximal Determinant Problem (`browne-egan-hegarty-ocathain-2021-hadamard`)

## 1. 元信息与适用定位

Patrick Browne、Ronan Egan、Fintan Hegarty、Padraig Ó Catháin，[Electronic Journal of Combinatorics 28(4)，P4.41（2021）](https://doi.org/10.37236/10367)。核查于 2026-12-26。正文按 [arXiv:2104.06756v4](https://arxiv.org/pdf/2104.06756v4#page=2)，2021-11-03，§1 第 2–3 页定理 1 及其证明。

本条为 `PARTIAL_TOOL_ONLY`。从最大行列式问题提取行长度乘积界，另给出适合误差分析的均方根形式。可独立应用于实、复矩阵，允许奇异矩阵。

## 2. 核心问题与一页导读

若矩阵元素都在复单位圆盘内，行列式的绝对值至多多大？综述定理 1 给出 $(\sqrt n)^n$。证明把行列式的模平方写作行 Gram 矩阵的行列式，利用主子式的递推关系证明其上界为对角元的乘积，再用每一行的长度至多 $\sqrt n$ 得出结论。

若只知道所有元素的平方和，用最大的单个元素代替每个元素会损失尺度。这里先对 Gram 矩阵的非负特征值用算术—几何平均不等式，直接从 Frobenius 范数得到估计，再做逐行归一化得到一般的行长度界。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

[`HadamardDeterminantKit`](../../../lean/GoldbachCircleToolkit/HadamardDeterminantKit.lean) 的矩阵范数使用 `open scoped Matrix.Norms.Frobenius`。记 $r_i^2=\sum_j |A_{ij}|^2$，$r_i\ge0$。

- `norm_det_le_prod_row_norm`。对 $n$ 阶矩阵，$|\det A|\le\prod_i r_i$。对应定理 1 证明中第 3 页式 (2) 后得到的 Gram 对角元乘积界。若每个元素的模至多 $1$，则 $r_i\le\sqrt n$，即 [`unitDiskDemo`](../../../lean/Examples/HadamardDeterminantKitDemo.lean)。
- `norm_det_le_pow_of_frobenius_le`。若 $c\ge0$ 且 $\lVert A\rVert_F\le\sqrt n\,c$，则 $|\det A|\le c^n$。写成乘法预算避免 $n=0$ 时的分母。
- `norm_det_submatrix_sub_le`。对同形状矩形矩阵 $A,E$，若 $r_i\le c$ 且 $\lVert E\rVert_F\le\sqrt s\,\delta$，其中 $c,\delta\ge0$，则 $A-E$ 的任一 $s$ 阶子式的模至多 $(c+\delta)^s$。行、列分别由单射选取，允许不同的指标集。实际声明用行范数平方与 $c^2$ 比较。

在 [*Arithmetic tensor geometry* 第 6 页定理 2.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L504-L511) 中，取 $A=I_r$，$s>0$ 且 $\lVert E\rVert_F\le\epsilon\sqrt r$。代入 $c=1$、$\delta=\epsilon\sqrt{r/s}$，得到 $(1+\epsilon\sqrt{r/s})^s$ 的上界。见 [`identityMinorDemo`](../../../lean/Examples/HadamardDeterminantKitDemo.lean)。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

没有验证综述中更精细的极值界、取等分类、组合构造或 Hadamard 矩阵的普遍存在性。没有验证[算术张量几何](./openai-2026-arithmetic-tensor-geometry.md)定理 2.1 的整除下界、选块和最终双误差结论。

## 4. 核心证明思路与形式化切入点

1. $G=AA^*$ 半正定。其特征值之积等于 $|\det A|^2$，和等于 $\lVert A\rVert_F^2$。若 $n>0$，算术—几何平均不等式给出乘积至多 $(c^2)^n$。空积另算。
2. 以 $r_i^{-1}$ 缩放每一行。若 $r_i=0$，逐项非负性说明该行全为零。缩放后每行范数至多 $1$，再乘回对角矩阵能逐行恢复 $A$。故上一步给出行长度乘积界，零行也包括在内。
3. 用行列单射分别对非负和作子集比较。所选块的误差不超过全矩阵误差，参考块的 Frobenius 范数至多 $\sqrt s\,c$。三角不等式和第一步给出子式界。

Mathlib 提供 `Matrix.posSemidef_self_mul_conjTranspose`、`Matrix.IsHermitian.det_eq_prod_eigenvalues`、`Matrix.IsHermitian.trace_eq_sum_eigenvalues` 与 `Real.geom_mean_le_arith_mean`。仓库 `SingularComparisonKit` 中的 `TripleCompression.minor_bound` 用最大几个奇异值的乘积控制复线性映射的正交压缩。本工具直接接受行长度和误差预算，不要求给出奇异值。

## 5. 已知勘误、边界局限与排雷警示

一般 Gram 矩阵只能保证半正定。证明无需假设行向量线性无关。单位矩阵的非主子矩阵可能含零行，不能直接把它等同于同阶单位阵。若重复取行或列，限制后的 Frobenius 范数可能增大。这里用单射保证每个元素至多计一次。$A=cI_n$ 且 $c\ge0$ 时均方根界取等。

## 纸笔核查记录

2026-12-26，OpenAI GPT-6 / Codex 自动核查，尚无人工复核。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 逐行上界对全部行统一，误差条件对任意一对行列单射均适用。 |
| `log_and_boundary_terms` | PASS | 两条一般估计没有维数分母，含 $r/s$ 的例子假设 $s>0$。 |
| `sign_and_parity` | N/A | 行列式取模，不使用符号或奇偶假设。 |
| `effectiveness_clarity` | PASS | 常数为一，标量单位矩阵取等。 |
| `circularity_hidden_assumptions` | PASS | 先证特征值均值界，再归一化，全程不调用待证行列式界。 |
| `scaling_edge_cases` | PASS | 检查空积、零行、奇异 Gram 矩阵及非主子式。 |
| `citation_and_errata` | CAVEAT | 定位采用 arXiv v4。对角元为零的情形单独核查，未使用严格正定性。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译与公理审计通过。另以整数运算检查 2275 个高斯整数矩阵和 10240 个扰动单位阵子式。 |

## 7. L3 正文与源码获取指引

[v4 第 2 页](https://arxiv.org/pdf/2104.06756v4#page=2) · [期刊目录](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i4p41) · [模块归属](../../attribution.d/HadamardDeterminantKit.md)。

只保留文献链接、独立陈述和核查笔记。第三方版权归各自权利人。
