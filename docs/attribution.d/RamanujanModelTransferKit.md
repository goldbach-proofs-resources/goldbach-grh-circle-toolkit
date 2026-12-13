# RamanujanModelTransferKit

Hao Wu（@thehowiewu）贡献了 [Lean 证明](../../lean/GoldbachCircleToolkit/RamanujanModelTransferKit.lean) 和[调用示例](../../lean/Examples/RamanujanModelTransferKitDemo.lean)。由 GPT-6 通过 OpenAI Codex CLI 0.177.1 编写和本地核验，按 [Apache-2.0](../../LICENSE) 发布。

## 结论与用法

设 $X$ 为正整数，$e(t)=\exp(2\pi i t)$，$\ell=\lfloor\log_2(X/(16\log^2X))\rfloor$，对数未标底数时取自然对数。令

$$
z_X(x)=\frac{1}{\ell}\sum_{\nu=1}^{\ell} e(2^\nu x),\qquad
S_R(x)=\sum_{1\le q\le R}\frac{\mu(q)}{\varphi(q)}
\sum_{u\bmod q}^{*}\sum_{n=1}^{X}e\bigl(n(x-u/q)\bigr).
$$

星号表示取遍模 $q$ 的既约剩余类。令 $W=(0,1]\cap V$，其中 $V\subseteq\{x:|z_X(x)|\ge r\}$，$r>0$ 固定。记 $I=\int_W|S_R-S_Q|^2$。$Q,R$ 为自然数，允许 $Q,R,V$ 随 $X$ 变化。

- **渐近式**　`sharp_model_transfer` 证明，若存在常数 $a,b>0$、$t<1/2+r^2/32$ 使充分大时 $aX^{1/4}\le Q\le R\le bX^t$，则 $I/X\to0$。无需 GRH 或额外的测度衰减假设。
- **定量界**　若进一步有 $t<1/2$，则对任意固定自然数 $k$，`sharp_model_log_bound` 给出充分大时 $I\le4608R^2(\log X)^4|W|+X/(\log X)^k$。取 $k=4$ 即可覆盖原帖的定量要求。
- **示例**　`sharpRamanujanFourierDemo` 验证 $S_R$ 的第 $n$ 项系数就是 $\sum_{q\le R}\mu(q)c_q(n)/\varphi(q)$，其中 $c_q$ 为经典 Ramanujan 和。`sharpRamanujanLittleODemo` 直接使用仓库的 `dyadicExpSum`，在原帖的 $1/3$ 和 $4999/10000$ 指数下给出 $o(X)$。`sharpRamanujanBeyondSqrtDemo` 取 $r=1/2$，$Q=\lfloor X^{1/4}\rfloor$，$R=\lfloor X^{101/200}\rfloor$，覆盖整个大值集。

## 有限估计怎样推出极限

`model_restriction` 允许把大值条件换成 $|\sum_{j=0}^{N-1} w_j e(2^{h+j}x)|\ge rN$，其中 $|w_j|\le1$，$h\ge0$ 为整数。对自然数 $0<N\le4L$、$2^{L+1}\le Q+1$、$Q\le R$、$R>0$ 和实数 $r\ge0$，令 $M=3(1+\log R)$。该定理给出

$$
I\le 2\bigl(4MR\log(2R^2)\bigr)^2|W|
 +8 M^2 X \exp(-r^2N/16).
$$

第一项来自[变宽区间分离估计](FareyKernelPackingKit.md)。对第二项，先把各既约剩余类的核平方和扩到全部剩余类，再用平移网格尾界和 Parseval 等式。部分求和给出无平方因子分母上的 $\sum 1/\varphi(q)\le M$，从而 $\sum q/\varphi(q)^2\le M^2$。

`volume_large_le` 把常数核代入辅助素数网格的积分估计，消去网格大小后得到 $|W|\le4\exp(-r^2N/16)$。取 $N=\ell$ 时，`dyadicLength_estimates` 保证充分大时 $\ell\ge\log X$ 且 $2^{\lceil\ell/4\rceil+1}\le aX^{1/4}$。于是第一项除以 $X$ 后至多为常数乘以 $(\log X)^4 X^{2t-1-r^2/16}$，这给出了上述 $t$ 的范围。`model_transfer_tendsto` 还支持一般权重和其他满足增长条件的长度。

## 来源与边界

- 模型转移问题、原参数、近点核积分方法来自 @zxcipo753 的[议题 524 第 1 节](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/524)。本模块独立形式化该节的正向结论。第 2 节的标量障碍、真实素数和与模型的逼近、完整的 Goldbach–Linnik 问题均在范围之外。
- 直接导入 Hao Wu 的 [FareyKernelPackingKit](../../lean/GoldbachCircleToolkit/FareyKernelPackingKit.lean) 与 [DyadicGridTailKit](../../lean/GoldbachCircleToolkit/DyadicGridTailKit.lean)（[PR 567](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/567)，基于 [PR 564](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/564)）。间接使用 @Crescent12138 的 [FareySobolevKit](../../lean/GoldbachCircleToolkit/FareySobolevKit.lean) 中的欧拉函数求和界和 @waw129420-tech 的 [ContinuousParsevalTrigKit](../../lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean) 中的 Parseval 等式。
- 示例另用 @waw129420-tech 的 [CoprimeRamanujanExponentialKit](../../lean/GoldbachCircleToolkit/CoprimeRamanujanExponentialKit.lean) 和 @zhaojianqing93 的 [DyadicExpSumOrbitCountingKit](../../lean/GoldbachCircleToolkit/DyadicExpSumOrbitCountingKit.lean)。上述仓内依赖均采用 Apache-2.0。
