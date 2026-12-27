# Partition rank and analytic rank over finite field (`chen-ye-2026-partition-rank`)

## 1. 元信息与适用定位

Qiyuan Chen、Ke Ye（2026）。[arXiv:2611.30721v2](https://arxiv.org/abs/2611.30721v2)，2026-12-11，核查于 2026-12-26。元数据采用本页标题，[PDF](https://arxiv.org/pdf/2611.30721v2#page=6) 首页题为 *Partition rank is linearly equivalent to analytic rank over finite fields*。编号采用 v2，第 6 页 §4 引理 4.1。

本条按 `PARTIAL_TOOL_ONLY` 收录。只取单变量多项式矩阵的秩估计，用于从有限个特化值控制一般秩，也可反向限制发生大幅降秩的点数。

## 2. 核心问题与一页导读

原文研究有限域上多重线性型的解析秩与划分秩。在相对 Schur 补的论证里，要从一族具体矩阵恢复有理函数域上的秩信息。直接数行列式的零点会漏掉同一点上多维的秩损失。作者选取一个最大非零子式，用零点重数记录损失。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

设 $K$ 为域，$M\in K[X]^{m\times n}$ 的每个元素次数至多 $d$，记 $q=\operatorname{rank}_{K(X)} M$，$r_a=\operatorname{rank}_K M(a)$。下列声明均在 [`PolynomialRankDropKit`](../../../lean/GoldbachCircleToolkit/PolynomialRankDropKit.lean) 中。

- **引理 4.1 的求和形式**。`sum_rank_drop_le` 对每个有限集 $S\subset K$ 证明
  $$\sum_{a\in S}(q-r_a)\le qd.$$
  差值使用自然数截断减法。若 $|S|=\delta>d$，且各 $r_a\le b$，则 $(\delta-d)q\le\delta b$，即 $q-b\le db/(\delta-d)$。见 [`uniformRankDropDemo`](../../../lean/Examples/PolynomialRankDropKitDemo.lean) 的自然数版本。
- **方阵特化**。`pow_dvd_det_of_eval` 对 $n$ 阶方阵证明 $(X-a)^{n-r_a}\mid\det M$。这条整除式允许行列式恒为零，只有转为根重数下界时才要求它非零。
- **同余矩阵**。`pow_dvd_det_of_dvd_sub` 对整环单射 $f:R\to T$、同阶方阵 $A,B$，由 $u\mid B_{ij}-f(A_{ij})$ 推出 $u^{n-\operatorname{rank}_R A}\mid\det B$。这也提炼了 [*Arithmetic tensor geometry*](./openai-2026-arithmetic-tensor-geometry.md) 第 6 页定理 2.1 的整除步骤。乘 $2^b$ 清除分母后，用 $u=2^{q_0+b}$ 即得 `dyadicMinorDemo`，其中 $q_0$ 是整除误差的二进指数。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

本条不对预印本定理 1.1、相对 Schur 补或解析秩与划分秩的全局比较作验证结论。算术张量几何定理 2.1 的 Frobenius 误差估计、子式上界和最终双误差秩下界也未形式化。

## 4. 核心证明思路与形式化切入点

1. 写 $B=f(A)+uE$，按列多线性展开。非零项中保留自 $f(A)$ 的列线性无关。沿单射把线性关系从 $R$ 映入 $T$，可知原列也无关，所以至少有 $n-\operatorname{rank} A$ 列贡献因子 $u$。
2. 在 $K\hookrightarrow K[X]$ 下把 $M(a)$ 当作常数矩阵。每个差值都被 $X-a$ 整除，第一步给出所需幂次。
3. 在 $K(X)$ 上先选一组列基，再在所选列中选一组行基，得到固定的 $q$ 阶子式 $D\ne 0$。其特化秩不超过 $r_a$。因此 $q-r_a$ 不超过 $a$ 在 $D$ 中的重数。将重数相加，再用行列式各项次数至多 $qd$ 收尾。

Mathlib 中 `AlternatingMap.map_add_univ`、`Matrix.rank_submatrix_le`、`Polynomial.le_rootMultiplicity_iff` 与 `Polynomial.card_roots'` 可分别完成展开、子矩阵比较和根计数。仓库 `ModularKernelDetKit.prime_pow_dvd_det_of_modular_kernel` 需要模素数的独立核向量，适用于整数方阵。它不直接给出任意整环同余下的幂次或多点求和结论。

## 5. 已知勘误、边界局限与排雷警示

有限域上要区分多项式与它诱导的函数。取 $K=\mathbb F_p$，$M=(X^p-X)I_2$。一般秩为 $2$，所有 $p$ 个特化秩都为 $0$，总损失恰为 $2p$。因此求和界可取等，$\delta=d$ 时不能再除以 $\delta-d$。重复采样同一点也不能重复计数。若 $q=0$，空子式的行列式为 $1$，求和界两边均为零。

## 纸笔核查记录

2026-12-26，GPT-6 / Codex 核查原文与独立 Lean 证明，尚无人工复核。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 对任意域、有限行列指标和有限点集选取同一个非零子式。 |
| `log_and_boundary_terms` | PASS | 用自然数乘法，只有转成分式时要求 $\delta>d$。 |
| `sign_and_parity` | N/A | 无符号抵消或筛法假设。 |
| `effectiveness_clarity` | PASS | 求和界常数为一，例子可达。 |
| `circularity_hidden_assumptions` | PASS | 从同余关系和线性无关性推得幂次，不要求多重线性型的秩比较。 |
| `scaling_edge_cases` | PASS | 核对零秩、恒零行列式、空样本、矩形矩阵与有限域退化例子。 |
| `citation_and_errata` | CAVEAT | 预印本未审。区分元数据与 PDF 标题，按 v2 定位，不将旧版编号混用。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译并审计主引理与示例。另在特征 2、3、5 下用非零子式与逐点消元交叉核对，包括二元域上所有二阶一次矩阵束。 |

## 7. L3 正文与源码获取指引

[预印本第 6 页](https://arxiv.org/pdf/2611.30721v2#page=6) · [算术张量几何的子式展开](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L488-L508) · [模块归属](../../attribution.d/PolynomialRankDropKit.md)。

只记录版本、定理定位与独立转述。第三方作品版权归原权利人。
