# On the periods of the linear congruential and power generators (`kurlberg-pomerance-2005-multiplicative-orders`)

## 1. 元信息与适用定位

Pär Kurlberg、Carl Pomerance，[Acta Arithmetica 119(2)，149–169（2005）](https://doi.org/10.4064/aa119-2-2)。预印本以单数 *On the period of the linear congruential and power generators* 为题。定位按 [arXiv:math/0405120v2，2004-05-24](https://arxiv.org/pdf/math/0405120v2#page=4) §2 第 4–6 页引理 5、引理 6 和式 (2)，复核于 2026-12-30。

本条为 `PARTIAL_TOOL_ONLY`。提取有限模数的两种估计。其一是从局部乘法阶到整体乘法阶的整除关系，其二是小乘法阶所对应的模数能占据多大的最小公倍数。另给出小阶素数的显式计数界和加权可和性，以及只由这些素数组成的正整数的欧拉乘积和计数界。均无条件。

## 2. 核心问题与一页导读

对正整数 $n$ 和满足 $\gcd(a,n)=1$ 的自然数 $a$，记 $r_n=\operatorname{ord}_n(a)$，$\lambda$ 为 Carmichael 函数，$\varphi$ 为 Euler 函数。模一的单位群平凡，取 $r_1=\lambda(1)=\varphi(1)=1$。原文的修正阶先从模数中剔除所有与底数共有的素因子。本条在互素情形下使用普通乘法阶。

原文引理 5 在这些假设下给出 $n r_n\ge \lambda(n)\prod_{p\mid n}r_p$。为什么不能直接把各素数上的阶相乘？因为不同阶可能有很大的公因子。保留原证明中的最小公倍数，可以更精确地衡量这种损失。反过来，若许多模数的阶只取很少几种值，就可以把它们全部放进同一个由幂差构成的有限乘积的约数集中。

## 3. 可复用定理与引理清单

### ✅ 经核查可安全复用的独立引理/恒等式/脚本

[`SmallOrderBoundsKit`](../../../lean/GoldbachCircleToolkit/SmallOrderBoundsKit.lean) 中，$P_p=p^{v_p(n)}$，对每个 $p\mid n$ 可任选 $m_p\mid P_p$，记 $I_p=\lambda(P_p)/r_{m_p}$。

- `order_index_dvd_lcm` 证明 $\lambda(n)/r_n\mid\operatorname{lcm}_{p\mid n} I_p$。选择 $m_p=p$ 只需素数上的阶，选择 $m_p=P_p$ 则保留完整素数幂信息。缺失局部数据时允许取 $m_p=1$。
- `carmichael_mul_prod_order_dvd` 证明 $\lambda(n)\prod_{p\mid n}r_{m_p}\mid r_n\varphi(n)$。这比先把 $\varphi(n)$ 放宽成 $n$ 再取不等式保留了更多信息。
- `log_lcm_le_sum_orders` 对 $a>1$ 和与 $a$ 互素的模数有限集 $S$，令 $T=\{r_m:m\in S\}$。则
  $$\log\operatorname{lcm}_{m\in S}m \le \left(\sum_{k\in T}k\right)\log a.$$
  $T$ 按集合求和，重复的阶只出现一次。

[两个示例](../../../lean/Examples/SmallOrderBoundsKitDemo.lean) 分别代入素因子和两两互素的模数族。若 $m\ge L>1$ 且 $r_m\le H$ 对 $S$ 中每个模数成立，并且模数两两互素，则
$$|S|\log L\le \frac{H(H+1)}2\log a.$$
特别地，可直接计数某个区间内具有小阶的素数。

[`LowOrderSeriesKit`](../../../lean/GoldbachCircleToolkit/LowOrderSeriesKit.lean) 接着处理引理 6 的素数计数和可和性，给出三个可脱离素数分类使用的工具。

- `sum_le_of_order_majorant` 对有限的两两互素模数集 $S$，要求 $m>1$、$(a,m)=1$、$a>1$。若 $w\ge0$ 且 $r_m f(m)\le(\log m) w(r_m)$，则
  $\sum_{m\in S} f(m)\le(\log a)\sum_{k\in\{r_m:m\in S\}} w(k).$
- `summable_log_weight_of_order_le` 在同样的互素条件下允许无限集合。给定实数 $u<v$，若 $r_m^2(\log m)^v\le m$ 对每个 $m$ 成立，则 $\sum_{m\in S}(\log m)^u/m$ 收敛。
- `hasSum_and_hasProd_of_prime_support` 处理式 (2)。若素数集 $P$ 满足 $\sum_{p\in P}1/p<\infty$，则只含这些素因子的正整数的倒数和与 $\prod_{p\in P}(1-1/p)^{-1}$ 收敛到同一实数。结论同时给出 `HasSum` 和 `HasProd`。

[调用示例](../../../lean/Examples/LowOrderSeriesKitDemo.lean) 把整除底数的素数单独加入，令其余素数满足 $r_p^2(\log p)^2\le p$。由此得到引理 6 的小阶素数倒数和、式 (2) 及可带任意 $u<2$ 对数权重的加强版。对整数 $X>1$，这样的素数在 $X$ 以内的个数至多为
$\omega(a)+\sqrt{X}+\frac{8X\log a}{(\log X)^3}.$
这里 $\omega(a)$ 是不同素因子的个数。在 $\sqrt X$ 以上，$r_p\le 2\sqrt X/\log X$ 且 $\log p\ge(\log X)/2$。有限转移界取 $f(p)=(\log X)/2$、$w(k)=k$ 即可。

[`PrimeSupportDensityKit`](../../../lean/GoldbachCircleToolkit/PrimeSupportDensityKit.lean) 给出式 (3) 的显式有限形式。设 $P$ 是允许的素数集合，$A\ge0$，对每个自然数 $y$ 有 $\pi_P(y)(\log y)^3\le Ay$。设 $S$ 是 $[1,X]$ 中正整数的有限集，其每个元素的所有素因子都属于 $P$。记 $D$ 为这些整数的正因子集合之并，$H_D=\sum_{d\in D}1/d$。

- `sum_log_cube_le_of_prime_count` 给出 $\sum_{n\in S}(\log n)^3\le156AXH_D^2$。
- `sqrt_mul_log_cube_le` 对实数 $x\ge1$ 给出 $\sqrt x(\log x)^3\le11x$。
- `card_mul_log_cube_le_of_prime_count` 对 $X\ge1$ 给出 $|S|(\log X)^3\le(11+1248AH_D^2)X$。若需除以 $(\log X)^3$，须取 $X>1$。

[因子计数示例](../../../lean/Examples/PrimeSupportDensityKitDemo.lean) 将 $S$ 限制在同一个整数的正因子集中。对原文的小阶素数集，令 $H$ 为式 (2) 的级数和，则 $H_D\le H$。在 [`lowOrderSupportedCountDemo`](../../../lean/Examples/LowOrderSeriesKitDemo.lean) 中取 $A=11(\omega(a)+1)+8\log a$，便得到式 (3) 所需的一致上界。$A$ 和 $H$ 均不随 $X$ 和 $S$ 改变。

### ⛔ 未证或存疑的主结论（禁止当作已证定理引用）

本条未形式化引理 6 的式 (4) 所述分层归纳，或定理 1(1) 及定理 11 的密度结论。没有定义非互素底数的一般修正阶。单个模数的估计不自动断言某个邻域里必有大阶模数。未使用任何有关零点分布的假设。

## 4. 核心证明思路与形式化切入点

1. 由模数间的自然映射和单位群的指数，$r_{m_p}$ 同时整除 $r_n$ 和 $\lambda(P_p)$。于是每个 $\lambda(P_p)$ 都整除 $r_n\operatorname{lcm}_p I_p$。再用 `ArithmeticFunction.carmichael_factorization`，并约去正数 $r_n$。
2. 以 $\prod I_p$ 作为最小公倍数的倍数。乘回 $\prod r_{m_p}$ 后，用 $\lambda(P_p)\mid\varphi(P_p)$ 和 `Nat.totient_eq_prod_factorization`。这一论证对二的幂也成立，无需假设各单位群都是循环群。
3. 引理 6 证明的第一步将阶为 $k$ 的模数放入 $a^k-1$ 的约数集。对互异的 $k$ 相乘，所有模数的最小公倍数都整除这个正整数。用 $a^k-1\le a^k$ 并取对数。两两互素时再用 `Finset.lcm_eq_prod`。
4. 对一个固定的阶 $k$，两两互素使这组模数的乘积等于最小公倍数，故对数和至多为 $k\log a$。将各项的不等式相加后约去 $k>0$，再按不同的阶求和。取
   $w(k)=\frac{1}{k(\log(k+1))^{1+v-u}}\quad (k\ge1).$
   因 $r_m\le\varphi(m)<m$，有 $\log(r_m+1)\le\log m$。配合门槛条件，$f(m)=(\log m)^u/m$ 满足所需的不等式。用 Cauchy 凝聚判别法，凝聚后的项在 $j\ge1$ 时至多为 $(j\log 2)^{-(1+v-u)}$。
5. 对 $P$ 的有限子集 $Q$ 先用 Mathlib 的 `EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric`。有限乘积至多为 $\exp(2\sum_{p\in Q}1/p)$，故一致有界。每组有限多个正整数的素因子只占有限多个位置，扩大 $Q$ 后可覆盖每个有限和。由此得到整个级数的可和性，再由同一逼近证明乘积极限相同。
6. 原文第 6 页按不同素因子数归纳。这里另证三次矩估计。写 $p^k\parallel n$，$j=\omega(n)$。幂平均不等式给出 $(\log n)^3\le j^2\sum_{p^k\parallel n}(\log p^k)^3$。对每一项，$j^2\le3\cdot2^{j-1}\le3\tau(n/p^k)$，其中 $\tau$ 是正因子数。因此可以枚举有序分解 $n=p^kde$。由 $(d,e,k,p)$ 可唯一恢复原来的整数、素数和标记的因子。
7. 由 $p\ge2$，有 $p\le X/(de\,2^{k-1})$。对固定 $d,e,k$ 应用素数计数假设，贡献至多为 $Ak^3X/(de\,2^{k-1})$，再乘上上一步的因子 3。级数 $\sum_{k\ge1} k^3/2^{k-1}=52$，在 Lean 中用多项式除以二的幂给出有限和的望远镜上界。于是得到 $3\cdot52=156$。对 $n>\sqrt X$ 用 $(\log X)^3\le8(\log n)^3$，其余项用平方根界。这给出 $8\cdot156=1248$。

**查重。** Mathlib 的 `orderOf_map_dvd`、`ArithmeticFunction.carmichael_dvd_totient` 和 `Finset.lcm_dvd_prod` 分别处理映射、指数及有限最小公倍数。本仓 `OrderKit` 侧重素数模数，`CyclotomicValuationKit` 处理幂差整除和赋值，`DyadicTotientMomentKit` 统计幂在剩余类中的命中。这里处理局部指数的合并和由互异阶支撑决定的模数族上界。

加权部分复用 `summable_condensed_iff_of_nonneg` 和 `Real.summable_one_div_nat_rpow`。库内 `RomanoffMassKit` 对任意互素底数的模数求和时在分母保留阶的正幂。这里限制模数之间的公因子并假设阶的上界，最终分母只要一次模数，分子还能保留对数权重。

计数部分用到 `Nat.card_divisors`、`Nat.factorization_ordCompl` 和 `Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg`。`PrimeSupportCountKit` 以允许素数的个数和倒数和作分组。这里的输入是允许素数在各个截断点的计数界，适用于无限素数集合。

## 5. 已知勘误、边界局限与排雷警示

以 $a=2$、$n=119=7\cdot17$ 为例，局部阶分别是 3 和 8，局部指数商都是 2，$\lambda(119)=48$。保留最小公倍数给出的阶下界为 24，换成指数商乘积后为 12。直接验证 $r_{119}=24$。

计数示例中的两两互素条件不能直接删除。例如 $7,9,21,63$ 的最小公倍数是 63，远小于乘积，各自对底数 2 的阶只取 3 和 6。此例仍适用于第三条主引理。即使证明小阶集合密度为零，也不能据此排除个别局部聚集。

加权界中不包含模一，因而 $\log m>0$。式 (2) 的正整数集合包含一。凝聚判别要求 $u<v$，未断言端点收敛。整除底数的素数至多有 $\omega(a)$ 个，可在求和时单独处理。

式 (3) 要求每个素因子都在小阶素数集合中。这与整数本身满足同样门槛一般互不推出。例如取底数 3 和门槛 $r_m\log m\le\sqrt m$。模 2 的阶为 1，而模 16 的阶为 4，故 16 的所有素因子满足门槛但 16 本身不满足。反向例子为 $6560=3^8-1$。它的阶至多为 8，满足门槛，但其素因子 5 上的阶为 4，超过门槛。

## 纸笔核查记录

2026-12-28 至 2026-12-30，OpenAI GPT-6 / Codex 自动核查，尚无人工复核。

| 项目 | 结论 | 依据 |
| --- | --- | --- |
| `quantifiers_uniformity` | PASS | 对每个素因子分别选择局部模数，底数和整体模数固定。 |
| `log_and_boundary_terms` | PASS | 覆盖乘积为正，空集的最小公倍数为一，模一按平凡群处理。 |
| `sign_and_parity` | PASS | 素数 2 不作循环群假设。计数式中 $H(H+1)$ 为偶数，转为实数时精确。 |
| `effectiveness_clarity` | PASS | 有限不等式和整除式都给出完整常数，未主张密度定理的有效误差项。 |
| `circularity_hidden_assumptions` | PASS | 仅用映射、群指数、最小公倍数和幂差，不使用待证渐近结果。 |
| `scaling_edge_cases` | PASS | 包含空素因子集、重复阶、素数幂以及不两两互素的模数族。 |
| `citation_and_errata` | CAVEAT | 期刊与预印本题名有单复数差异。页码按 v2，通常阶与修正阶的范围已区分。 |
| `empirical_or_formal_check` | PASS | Lean 4.36.0 编译和公理检查通过。另对有限模数、阶分组和截断欧拉乘积作独立核对。 |

独立枚举 $1\le n\le100$ 的 3044 个单位，逐一定义阶，取群中所有阶的最小公倍数为指数。对 13323 组局部因数选择核对两条整除式，其中 5042 组的局部指数商最小公倍数严格小于乘积。对 $2\le a\le7$，从 $1\le m\le24$ 中选取至多四个与底数互素的模数组成有限集，共 18011 组，直接核验幂差乘积的整除关系与取对数前的不等式。

另查 936 组加权有限和、1404 组门槛样本、5187 组素数计数和 652 组截断欧拉乘积。对三次矩独立检查 10000 个正整数、121510 个标记分解、2304 组有限计数和 200 项望远镜恒等式。有限枚举只用于核对公式，收敛性由 Lean 证明。

## 7. L3 正文与源码获取指引

[arXiv v2 引理 5](https://arxiv.org/pdf/math/0405120v2#page=4) · [引理 6](https://arxiv.org/pdf/math/0405120v2#page=5) · [期刊 DOI](https://doi.org/10.4064/aa119-2-2) · [有限阶界归属](../../attribution.d/SmallOrderBoundsKit.md) · [级数工具归属](../../attribution.d/LowOrderSeriesKit.md) · [计数工具归属](../../attribution.d/PrimeSupportDensityKit.md)。

仅保留定位、独立转述与核查说明。第三方著作权归原权利人。
