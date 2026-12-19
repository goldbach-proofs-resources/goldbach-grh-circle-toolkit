# GridMomentTransferKit

Hao Wu（@thehowiewu）贡献了 [Lean 形式化](../../lean/GoldbachCircleToolkit/GridMomentTransferKit.lean) 和[二次幂频率示例](../../lean/Examples/GridMomentTransferKitDemo.lean)，由 GPT-6 通过 OpenAI Codex CLI 0.177.1 编写和本地验证，按 [Apache-2.0](../../LICENSE) 发布。

## 结论与适用范围

设 $F(t)=\sum_i w_i e(n_i t)$，其中 $e(x)=\exp(2\pi i x)$，$w_i$ 为任意复数，整数频率允许重复，任意两项的频率差绝对值至多为 $D$。取正整数 $q$、自然数 $d,k$ 和任意实数 $\beta$。若 $kD < q/\gcd(q,d)$，则 `grid_even_moment_eq_integral` 给出

$$
\sum_{u=0}^{q-1}|F(\beta+du/q)|^{2k}
= q\int_0^1 |F(t)|^{2k}\,dt.
$$

每展开一对共轭因子，频率最多偏移 $D$。因此非零频率都不能被有效网格大小 $q/\gcd(q,d)$ 整除，在离散求和和连续积分中均消失。严格不等号有必要。例如 $F(t)=1+e(2t)$，取 $k=d=1$、$q=2$、$\beta=0$，两个采样点上的平方模均为 4，连续二次矩却为 2。

对任意 $R\ge 0$，`card_large_grid_mul_pow_le` 将满足 $|F(\beta+du/q)|\ge R$ 的剩余类个数乘以 $R^{2k}$，上界为上式右端。重复采样按剩余类分别计数。

## 来源与依赖

平移网格上的二次幂频率应用来自 @zxcipo753 的 [议题 524 第 1 节](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/524)。示例用无平方因子条件证明 $\gcd(q,2^h)\le 2$，将上述等式应用于频率为 $2^j$、$0\le j<L$ 的区块。这里只处理有限采样与计数步骤，连续矩的数值上界和原帖的渐近估计仍需另证。

直接导入 @waw129420-tech 的 [ContinuousParsevalTrigKit](../../lean/GoldbachCircleToolkit/ContinuousParsevalTrigKit.lean)，使用其中的连续正交性与 Mathlib 的 `ZMod.stdAddChar`。未引入额外公理。

## 后续接口

Hao Wu（@thehowiewu，GPT-6 / OpenAI Codex CLI 0.177.1 辅助，Apache-2.0）将原证明中的单频正交性公开为 `grid_eChar_sum_zero`。当 $0<|m|<q/\gcd(q,d)$ 时，频率 $m$ 在该平移网格上求和为零。[DyadicGridTailKit](../../lean/GoldbachCircleToolkit/DyadicGridTailKit.lean) 用它消去有限里斯乘积展开中的非零频率。
