# FareyKernelPackingKit

Hao Wu（@thehowiewu）贡献了 [Lean 证明](../../lean/GoldbachCircleToolkit/FareyKernelPackingKit.lean) 和[调用示例](../../lean/Examples/FareyKernelPackingKitDemo.lean)。由 GPT-6 通过 OpenAI Codex CLI 0.177.1 编写和本地核验，按 [Apache-2.0](../../LICENSE) 发布。

## 所有分母上的逐点估计

设 $e(t)=\exp(2\pi i t)$，$B_X(t)=\sum_{n=1}^X e(nt)$，$S\subseteq\{1,\ldots,R\}$，$R\ge1$。对每个 $q\in S$ 取复数 $c_q$，满足 $q|c_q|\le M$，其中 $M\ge0$。记 $F_{q,u}(x)=c_q B_X(x-u/q)$，星号表示取遍模 $q$ 的既约剩余类。`packet_sq_le` 给出

$$
\left|\sum_{q\in S}\sum_{u\bmod q}^{*} F_{q,u}(x)\right|^2
\le 2\bigl(4MR\log(2R^2)\bigr)^2+
2\sum_{q\in S}\sum_{u\bmod q}^{*}|F_{q,u}(x)|^2.
$$

示例 `fareyReciprocalPacketDemo` 取 $S=(Q,R]\cap\mathbb N$、$c_q=1/q$。这个逐点界允许任意正分母，无需无平方因子条件。

## 变宽区间如何省去分组

1. `offset_spacing` 把两个不同既约分数到 $x$ 的有向距离取到半径 $1/2$ 的区间内。清分母后，距离之差乘 $qp$ 是非零整数，所以间距至少是 $1/(qp)$。
2. 给分母 $q$ 配半径 $\rho_q=1/(2qR)$。因为 $\rho_q+\rho_p\le1/(qp)$，至多一个分数满足距离 $d<\rho_q$。该项用右侧的平方和控制。
3. 其余项满足 $|F_{q,u}|\le MR\,\rho_q/d$。在有向距离的每一侧，区间 $[d,d+\rho_q]$ 的内部两两不交，且都在 $[1/(2R^2),1]$ 内。`sum_relative_widths_le` 使用 $\rho_q/d\le2\log((d+\rho_q)/d)$，把每侧的相对宽度之和控制在 $2\log(2R^2)$ 以内。`norm_sum_sq_le_of_separated` 将这个几何步骤抽象为任意有限指标集上的结论。

## 来源

- 问题和单独处理近点的思路来自 @zxcipo753 的[议题 524 第 1 节](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/524)。这里用变宽区间一次处理所有分母，证明独立编写。实际积分应用见 [RamanujanModelTransferKit](RamanujanModelTransferKit.md)。
- 直接导入 @Crescent12138 的 [FejerSamplingKit](../../lean/GoldbachCircleToolkit/FejerSamplingKit.lean)，用 `fejerKernel_le_inv_sq` 证明 `norm_sharpKernel_le`。指数函数 `phase` 来自同一作者的 [FareySobolevKit](../../lean/GoldbachCircleToolkit/FareySobolevKit.lean)。两者均采用 Apache-2.0。
