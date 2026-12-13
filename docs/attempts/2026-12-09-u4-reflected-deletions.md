# U4 反射计数的有限反例

对筛到某个界的每个素数平均预留一次删除，可能低估反射计数。下面的例子满足 [U4 公开题面](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9631ac92/research/problems/sieve-parity/routes/04-type1-clearance-and-capacity/tasks/L-sieve-parity-u4-beurling-capacity-obstruction.json)中的有限交换条件，特征检验可取指数 $C_0=0$。

## 交换与检验

取 $H=68$，删除集合 $D=\{37,47,53,61\}$，新增集合 $A=\{35,38,40,54\}$。四个删除数都是素数，四个新增数都是合数，而且两组数都大于 $H/2$。原有无序素数对只有 $7+61$ 和 $31+37$，各有一个端点被删除。新增数对应的补数是 $33,30,28,14$，均为合数。两个新增数的和大于 $H$。因此交换后的集合没有和为 $68$ 的数对。

任意狄利克雷特征的模至多为 $1$，两组各有四项，故两组特征和之差的模至多为 $8<\sqrt{68}$。这对所有模数成立，也覆盖题面要求的 $q\le\sqrt H$。

## 五次反射计数

取全部不超过 $7$ 的素数 $P=\{2,3,5,7\}$。按被删素数列出满足 $p\mid H-r$ 的 $p\in P$。

| 被删素数 $r$ | $68-r$ | 命中的受检素数 |
| ---: | ---: | --- |
| 37 | 31 | 无 |
| 47 | 21 | 3、7 |
| 53 | 15 | 3、5 |
| 61 | 7 | 7 |

因此 $\sum_{p\in P}\#\{r\in D:p\mid H-r\}=5>|P|=4$。即使从 $P$ 中去掉整除 $H$ 的素数 $2$，左边仍然是 $5$。

[上游有限实验](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py#L348-L356)选取原有素数对的较大端作为删除集。在该实验中，每个删除数的补数是素数，一个给定的 $p$ 最多对应一个删除数。公开题面允许额外删除 $47$ 和 $53$ 这样的素数。[研究路线提案 #8596](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/8596) 在反射小素因子子题中保留了这项删除计数。

这个例子排除的是对上述计数直接使用 $|P|$ 作为统一有限上界。单个 $H$ 无法反驳允许任意起始阈值和隐常数的渐近容量命题。
