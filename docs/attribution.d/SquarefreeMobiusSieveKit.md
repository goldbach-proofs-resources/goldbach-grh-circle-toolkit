# SquarefreeMobiusSieveKit

由 LogTruSoul 的独立研究归档改编，固定提交为 `388a5f38310981e6fec4bacf7f70c546f02f2adf`。本次提取的代码与证明说明采用 Apache-2.0。对应原研究为 SF-GOLDBACH-01 和 MOBIUS-REFLECTION-01。[平方自由移位源证明](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/SquarefreeEvenShiftComplete.lean#L24) · [平方约数筛](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/PrimeComplementMobiusThreeDistribution.lean#L563) · [三分计数](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/PrimeComplementMobiusThreeDistribution.lean#L429)

## 证明

1. **整二次移位。** 令 $y=m^2+c$。平方数模 $4$ 只能是 $0$ 或 $1$。当 $c\equiv0,3\pmod4$ 时，若 $y$ 偶，则 $4\mid y$。平方自由的 $y$ 因此与 $2$ 互素，乘上平方自由的 $2$ 保留平方自由性。反向由平方自由性传给因子得到。该接口允许任意整数 $m,c$，只要求指定同余。
2. **平方约数筛。** 对固定 $n>0$，指示函数 $d\mapsto\mathbf 1_{d^2\mid n}$ 是乘法函数。因为互素的 $a,b$ 的平方仍互素，同时整除 $n$ 当且仅当乘积整除。把这个函数代入 Mathlib 的 Möbius 和式乘积公式，得到 $\prod_{p\mid n}(1-\mathbf 1_{p^2\mid n})$，它恰等于 $\mu(n)^2$。有非零贡献的 $d$ 满足 $1\le d\le\lfloor\sqrt n\rfloor$，反过来这个区间内满足 $d^2\mid n$ 的 $d$ 一定是 $n$ 的约数。用同一指标 $d$ 识别非零项即得两个有限和相等。
3. **三分计数与误差。** 对有限指标集和映射 $f$，设 $Q$ 为平方自由像的指标数，$U$ 为 $\mu(f(x))$ 的有符号和。每个指标处 $\mu$ 取 $-1,0,1$ 中一个值。逐点累加给出 $Q=C_++C_-$、$U=C_+-C_-$ 和 $C_0+Q=|s|$。当 $Q$ 对主项的绝对误差至多 $e_Q$、$|U|\le e_U$ 时，正负类各受 $(e_Q+e_U)/2$ 控制，零类只承担 $e_Q$。指标按其在集合中的出现计数，$f$ 可以有重复像。

## 依赖与示例

模块直接导入 Mathlib；平方约数公式使用现有乘法函数工具。外部归档的素数等差数列估计、Euler 乘积渐近和有符号抵消仍由原研究提供。使用示例展示 $c=4$ 和素数补数的有限误差传递。此模块没有外部解析假设或 GRH 导入。[Lean 示例](../../lean/Examples/SquarefreeMobiusSieveKitDemo.lean) · [原研究归属](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/ATTRIBUTION.md)

工具辅助使用 GPT-6 系列与 Codex Desktop，具体构建号未提供。归属和验证范围在 PR 中记录。
