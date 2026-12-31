# Sieve Methods Lecture Notes, Spring 2023 (`ford-2023-sieve-methods`)

## 1. 元信息与适用定位

Kevin Ford，[作者公开的 2023 年春季讲义](https://ford126.web.illinois.edu/sieve2023.pdf#page=23)，§2.2.4，第 23–25 页，定理 2.8 的证明。2026-12-29 核对。这里抽取对乘法阶作加权求和的方法，适用于含合数和重复素因子的模数族。

[Lean 工具](../../../lean/GoldbachCircleToolkit/RomanoffMassKit.lean) · [调用示例](../../../lean/Examples/RomanoffMassKitDemo.lean) · [归属](../../attribution.d/RomanoffMassKit.md)

## 2. 核心问题与一页导读

定理 2.8 讨论可写成素数加二的非负整数次幂的正整数所占的比例。控制表示数的二阶矩时，需要统计同余的幂。对奇数 $m$，幂指数之差是 $r_m=\operatorname{ord}_m(2)$ 的倍数。于是第 24 页式 (2.13) 出现了权重 $1/(m r_m)$。讲义先估计阶不超过 $t$ 的模数倒数和，再利用式 (2.14) 求和。

独立工具保留两个参数。底数 $a$ 是大于一的整数，$r_m$ 指 $a$ 在与之互素的模数 $m$ 上的乘法阶。阶可取任意正实数次幂。下文的对数均为自然对数。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

命名空间为 `GoldbachCircleToolkit.RomanoffMass`。

- `sum_divisors_reciprocal_le` 给出第 25 页因子估计的显式版本。对 $N\ge1$，

  $$\sum_{d\mid N}\frac1d\le15+2\log(1+\log N).$$

- `sum_reciprocal_of_order_le` 对应第 24 页的 $t_k$ 及第 25 页的覆盖论证。整数 $t\ge1$，有限集 $S$ 中每个 $m$ 均与 $a$ 互素且 $r_m\le t$ 时，

  $$\sum_{m\in S}\frac1m\le15+2\log(1+\log a)+4\log t.$$

- `summable_reciprocal_order_rpow` 将式 (2.13) 所需的可和性推广为对每个实数 $u>0$，

  $$\sum_{\substack{m\ge1\\(m,a)=1}}\frac1{m r_m^u}<\infty.$$

示例 `oddOrderSeriesDemo` 取 $a=2,u=1$。另一个例子在 $r_m\le(\log m)^b$ 上取 $u=v/b$，得出 $1/(m(\log m)^v)$ 的可和性，对任意 $b,v>0$ 成立。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

本条只核查上述工具。定理 2.8 的正下密度结论、素数对筛法上界和式 (2.14) 的等式链均未在本模块形式化。加权级数收敛本身也不提供逐个模数的阶下界。

## 4. 核心证明思路与形式化切入点

令 $S_N=\sum_{d\mid N}1/d$，$T_N=\sum_{d\mid N}(\log d)/d$。按一对因子的大小排序，用调和和估计较小一项，得到

$$S_N^2\le2\sum_{d\mid N}\frac1d\sum_{1\le k\le d}\frac1k\le2(S_N+T_N).$$

用 von Mangoldt 恒等式展开 $\log d$。当 $k\mid d\mid N$ 时，$(d,k)\mapsto(k,d/k)$ 单射到正因子集的平方。所有项非负，故

$$T_N\le S_N\sum_{k\mid N}\frac{\Lambda(k)}{k}.$$

在 $x=1+\log N$ 截断。小项用已有 `MertensElementary.sum_mangoldt_div_le` 控制，大项总和至多为 $(\log N)/x\le1$。由 $\log 4\le3/2$，上式右侧至多为 $S_N(\log x+13/2)$。约掉正数 $S_N$ 即得第一条。常数及对数矩论证由本模块独立给出。

现在取 $N=\prod_{k=1}^{t}(a^k-1)$。因 $m\mid a^{r_m}-1$，每个 $m\in S$ 都整除 $N$。结合 $1\le N\le a^{t^2}$ 得第二条。最后把任意有限和按 $2^j\le r_m<2^{j+1}$ 分组。每一组至多为

$$\bigl(15+2\log(1+\log a)+4(j+1)\log2\bigr)2^{-ju}.$$

对 $u>0$，这组上界可和。Lean 用 `summable_of_sum_le` 从一致有限和界得出结论。

## 5. 已知勘误、边界局限与排雷警示

- 原文用渐近量级。显式界特意写成 $\log(1+\log N)$，覆盖 $N=1$。$t=1$ 也无需另定例外常数。
- 阶在模一时为一。$a>1$ 与互素条件排除了模零。模数相互之间可以有公因子。
- 若去掉 $u>0$，上述几何级数论证失效。可和性没有给出最优的尾项常数。
- 查重时，Mathlib 已有 `ArithmeticFunction.vonMangoldt_sum` 和 `harmonic_le_one_add_log`，工具库已有 `MertensElementaryKit` 的截断和以及 `PrimeBandReciprocalMassKit` 的素数区间估计。这里的求和集是单个整数的全体因子，继而是小阶模数集。两者都允许素数幂和合数。

## 纸笔核查记录

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 有限界与模数上限无关。级数固定底数和正指数。 |
| `log_and_boundary_terms` | PASS | $x\ge1$，$N=1$ 和 $t=1$ 有定义，空模数集合法。 |
| `sign_and_parity` | PASS | 负项没有参与扩大求和集。底数为二时互素条件恰为奇数。 |
| `effectiveness_clarity` | PASS | 两条有限界给出数值常数，级数结论陈述可和性。 |
| `circularity_hidden_assumptions` | PASS | 仅调用初等 Mertens 工具和 Mathlib，无需定理 2.8。 |
| `scaling_edge_cases` | PASS | 同一阶可以出现多次，每个模数只计一次。 |
| `citation_and_errata` | CAVEAT | 作者讲义没有固定版号。以下载日期、节号、页码及文件摘要定位，按未审稿材料登记。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译与公理审计通过，另以有限因子集和二进区间独立复算。 |

## 7. L3 正文与源码获取指引

[作者 PDF 第 24 页](https://ford126.web.illinois.edu/sieve2023.pdf#page=24) 含两条编号公式，下一页给出因子和界。[L1 条目](../index.d/ford-2023-sieve-methods.json) 记录来源文件的 SHA-256。只提供链接与独立转述，不收录讲义正文。
