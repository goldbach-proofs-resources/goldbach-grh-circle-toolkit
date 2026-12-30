# On integers of the form $2^k+p$ and some related problems (`erdos-1950-integers-power-prime`)

## 1. 元信息与适用定位

Paul Erdős，Summa Brasiliensis Mathematicae 2（1950），第 8 分册，第 113–123 页。[原刊扫描件](https://old.renyi.hu/~p_erdos/1950-07.pdf#page=2) 于 2026-12-29 核对。定理 2 见第 113 页式 (3)，本条使用其证明中第 117–118 页的式 (15)–(17)。

[Lean 工具](../../../lean/GoldbachCircleToolkit/PrimeSupportCountKit.lean) · [调用示例](../../../lean/Examples/PrimeSupportCountKitDemo.lean) · [归属](../../attribution.d/PrimeSupportCountKit.md)

## 2. 核心问题与一页导读

原文研究正整数表示成一个素数与二的幂之和的方式数。定理 2 控制每个固定正整数次的平均矩。第 117 页式 (14) 需要带有不同素因子个数权重的乘法阶级数。Erdős 把其中乘法阶较小的奇数单独取出，用式 (15) 的幂差限制可出现的素因子，再分两类计数。

独立问题如下。给定有限集合 $P$，要估计不超过 $X$ 且所有素因子都在 $P$ 中的正整数个数。对素因子较少的整数，可以记录每个指数。对素因子较多的整数，知道它含有某个给定大小的无平方因子除数就已足够。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

命名空间为 `GoldbachCircleToolkit.PrimeSupportCount`。设 $S$ 是 $[1,X]$ 中不同整数的有限集，$P(n)$ 为 $n$ 的素因子集，$r$ 为非负整数。设 $b\ge2$ 为整数，$L=\lfloor\log_b X\rfloor$，$H(P)=\sum_{p\in P}1/p$。第一条和第三条要求 $P$ 的各元素至少为 $b$。

1. `card_fixed_support_le_choose` 对应第 118 页式 (16)。若 $P(n)=P$ 对所有 $n\in S$ 成立，则 $|S|\le\binom L{|P|}$。
2. `card_many_prime_divisors_le` 对应式 (17)。若每个 $n\in S$ 都满足 $|P(n)\cap P|\ge r$，则 $|S|\le XH(P)^r/r!$。这里允许出现 $P$ 以外的素因子。
3. `card_supported_le` 结合两侧。若 $P(n)\subseteq P$ 对所有 $n\in S$ 成立，则

   $$|S|\le\sum_{0\le j<r}\binom{|P|}{j}\binom Lj+X\frac{H(P)^r}{r!}.$$

示例 `supportSizeDemo` 只需已知 $|P|\le K$，就能用 $K$ 替代第一项中的 $|P|$，用 $\log(K+1)$ 替代第二项中的 $H(P)$。`smallOrderCountDemo` 将此用于所有不超过 $X$、二的乘法阶不超过 $t$ 的奇模数，取 $b=3$ 和 $K=t(t-1)/2$，其中 $t$ 为自然数。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

本条未形式化原文定理 2、式 (14) 的带权收敛、式 (16)–(19) 的渐近化简或最优阈值。有限不等式没有给出每个模数的乘法阶下界。

## 4. 核心证明思路与形式化切入点

**固定素因子。** 设 $P=\{p_1<\cdots<p_j\}$ 且 $n=\prod_i p_i^{e_i}$，各 $e_i\ge1$。由 $b^{\sum_i e_i}\le n\le X$ 得 $\sum_i e_i\le L$。把 $n$ 映到 $j$ 个严格递增的累加值 $\{e_1,e_1+e_2,\ldots,\sum_i e_i\}$。将它们按大小排列并作差可恢复每个指数，因此为单射。式 (16) 中逐个估计指数的做法在此细化为选择 $j$ 个位置。

**很多不同素因子。** 枚举 $P$ 的所有 $r$ 元子集 $T$。若 $T\subseteq P(n)$，则 $\prod_{p\in T}p$ 整除 $n$。每个满足条件的 $n$ 至少被计一次。对每个 $T$ 使用倍数个数的上界，再用 `BrunPureSieve.esymm_le_pow_div_factorial` 控制初等对称和。相较式 (17) 计入各素数幂的写法，这一步只需要一次幂。

**小阶模数。** 式 (15) 启发取 $P$ 为 $2^k-1$（$1\le k\le t$）所有素因子的并集。每个相关奇模数整除其中一个幂差。每个幂差至多有 $k-1$ 个不同素因子，因为这些素数的乘积至少为二的相应次幂，且严格小于 $2^k$。从而 $|P|\le K$，且 $P$ 里的素数至少为三。按大小排列 $P$，第 $i$ 项至少为 $i+1$，用调和和界即可得到 $H(P)\le\log(K+1)$。

## 5. 已知勘误、边界局限与排雷警示

- 原文的阈值为对数表达式。工具将阈值明确取为自然数 $r$，按 $j<r$ 和 $j\ge r$ 分组，避免取整歧义。
- $X=0$ 时 $S$ 为空，Lean 使用 `Nat.log` 的全定义。$P(1)$ 为空集。$r=0$ 时第二项即为 $X$。若 $r>|P|$，可以单用第一条逐集合求和去掉宽松的尾项。
- 示例用 $t$ 给出的粗界可能大于 $X$。知道实际的 $P$ 时，宜保留 $H(P)$ 并比较几个不同阈值。
- 查重时，Mathlib 中的 `Nat.prod_primeFactors_pow_factorization`、`Nat.card_multiples`、`Finset.card_powersetCard` 分别提供重构、倍数计数与子集计数。库内 `BrunPureSieveKit` 提供阶乘分母，`LargeValuesRankinSieveKit` 估计光滑数，`PrimeProductRatioFibersKit` 限制单个整数的大素因子个数。这里同时处理任意指定的素因子集合和不同整数的计数。

## 纸笔核查记录

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 阈值独立于集合，第二条只要求交集中素因子够多。 |
| `log_and_boundary_terms` | PASS | 使用整数对数。实对数只作用于 $K+1$。 |
| `sign_and_parity` | PASS | 主引理不需要奇偶性。示例使用奇模数和奇幂差。 |
| `effectiveness_clarity` | PASS | 每一项均显式，未使用未定常数。 |
| `circularity_hidden_assumptions` | PASS | 仅用素因子分解、有限计数、初等对称和及示例中的调和和界。 |
| `scaling_edge_cases` | PASS | 包括空集合、模一、$r=0$ 和超过素因子数的阈值。 |
| `citation_and_errata` | CAVEAT | 扫描本的文本识别会错读乘法阶下标与指数，已对照第 117–118 页图像。未采用后续渐近式。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译与公理检查通过，另以有限枚举核查编码、分类与奇模数上界。 |

## 7. L3 正文与源码获取指引

[扫描件第 6 页](https://old.renyi.hu/~p_erdos/1950-07.pdf#page=6) 对应第 117 页，[第 7 页](https://old.renyi.hu/~p_erdos/1950-07.pdf#page=7) 对应第 118 页。[L1 元数据](../index.d/erdos-1950-integers-power-prime.json) 保留文件摘要和版本。只提供链接与独立的数学转述。
