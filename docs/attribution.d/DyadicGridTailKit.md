# DyadicGridTailKit

Hao Wu（@thehowiewu）贡献了 [Lean 形式化](../../lean/GoldbachCircleToolkit/DyadicGridTailKit.lean) 和[调用示例](../../lean/Examples/DyadicGridTailKitDemo.lean)。代码由 GPT-6 通过 OpenAI Codex CLI 0.177.1 编写和本地核验，按 [Apache-2.0](../../LICENSE) 发布。

## 平移网格上的大值估计

令 $e(t)=\exp(2\pi i t)$、$S(x)=\sum_{j=0}^{N-1}w_j e(2^{h+j}x)$，其中 $N>0$、$h\ge 0$ 为整数，$|w_j|\le 1$。取无平方因子的正整数 $q$ 和满足 $N\le 4L$、$2^{L+1}\le q$ 的自然数 $L$。对任意实数 $\beta$ 和 $r\ge0$，`card_large_squarefree_le` 给出

$$
\frac{1}{q}\#\{u\bmod q: |S(u/q+\beta)|\ge rN\}
\le 4\exp(-r^2N/16).
$$

计数覆盖所有剩余类，包括偶模数下经倍乘后重合的采样点。对 $r>0$，`card_ratio_le_inv_pow` 还给出任意自然数 $k$ 下的上界 $4k!(16/r^2)^k/N^k$。网格大小条件与 $k$ 无关。

**证明方法**　`grid_riesz_product` 计算有限里斯乘积在网格上的均值。每个新频率大于此前频率之和，且总和小于网格的相异点数，所以所有带非零频率的项都被正交性消去。将指数函数在 $[-1,1]$ 上用端点连线控制，得到单块的指数矩界。对 $B$ 个区块先减去与各自长度成比例的二次项，再用凸性合并。最后从实部和虚部的四个方向控制模长。

更一般地，若 $N\le BL$，且对每个自然数 $s$ 均有 $q/\gcd(q,2^s)\ge2^L$，则 `card_large_block_le` 对绝对阈值 $R\ge0$ 给出 $4q\exp(-R^2/(4BN))$ 的计数上界。这里 $B>0$，无需各块独立。

## 核函数与原帖的关系

若 $V\subseteq\{x:|S(x)|\ge rN\}$，$K$ 是连续的 1 周期复值函数，则 `integral_grid_energy_le` 给出

$$
\int_{(0,1]\cap V} \sum_{u\bmod q}|K(x-u/q)|^2\,dx
\le 4q\exp(-r^2N/16)\int_0^1 |K(t)|^2\,dt.
$$

取 $h=1$、$w_j=1$、$K(t)=\sum_{n=1}^X e(nt)$。示例 `dyadicGridDirichletKernelDemo` 在 $N\ge18$、$2^N\le X\le q^3$ 时自动选取 $L=\lceil N/4\rceil$，再由 Parseval 等式将右端积分算成 $X$。

## 来源与边界

- 问题和核函数应用来自 @zxcipo753 的[议题 524 第 1 节](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/524)。这里独立形式化了有限网格上的指数尾界和相应的移位核积分估计。原帖中最近分数之外的余项估计、完整的模型转移渐近式及第二节的标量障碍均不在本模块的结论内。
- 直接导入 [GridMomentTransferKit](../../lean/GoldbachCircleToolkit/GridMomentTransferKit.lean)，复用 Hao Wu 在 [PR 564](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/564) 中证明、这次公开为 `grid_eChar_sum_zero` 的单频正交性。指数记号和 Parseval 等式来自 @waw129420-tech 的 [ContinuousParsevalTrigKit](../../lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean)。
- 示例与 @zhaojianqing93 的 [DyadicExpSumOrbitCountingKit](../../lean/GoldbachCircleToolkit/DyadicExpSumOrbitCountingKit.lean) 中的 `dyadicExpSum` 对接。该模块已有奇模数单位群上的双区块估计。本次证明允许任意有界复系数，按全部剩余类计数，并给出任意区块数的结果。以上本仓依赖均采用 Apache-2.0，未引入额外公理。
