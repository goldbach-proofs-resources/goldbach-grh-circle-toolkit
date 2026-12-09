# ReflectedSupportSurplusKit

由 LogTruSoul 的独立研究归档改编，固定提交为 `388a5f38310981e6fec4bacf7f70c546f02f2adf`。本次提取的代码与证明说明采用 Apache-2.0。原研究 LINNIK-ROBUST-01 的奇数支撑容斥改成了任意有限载体上的对合反射。[原有限证明](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/proofs/LinnikFiveLinearSplittings.lean#L64) · [原解析预算与归属](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/papers/LINNIK-ROBUST-01.md)

## 证明

设 $T$ 是有限载体，反射 $r$ 在 $T$ 内闭合并满足 $r(r(x))=x$。第一和第二支撑为 $A=\{x\in T:P(x)\}$ 与 $B=\{x\in T:Q(x)\}$。

1. 一个点 $a$ 是交点当且仅当 $a\in A$ 且 $r(a)\in B$。用 $r(a)$ 作原像，或对等式 $r(b)=a$ 再施加一次 $r$，得到交点集正是 $A\cap r(B)$。
2. $r$ 在 $B$ 上单射，因此 $|r(B)|=|B|$。由 $A\cup r(B)\subseteq T$ 和有限集容斥，得到 $|A|+|B|\le |T|+|A\cap r(B)|$。
3. 对任意禁集 $E$，将交点集按是否属于 $E$ 分割。被移除的交点数至多 $|E|$，所以 $|A|+|B|\le |T|+|(A\cap r(B))\setminus E|+|E|$。

在 Linnik 示例中，$T$ 为严格位于 $0$ 与偶数 $N$ 之间的奇数，$r(m)=N-m$。映射 $j\mapsto2j+1$ 给出 $|T|=N/2$。若两支撑的总基数至少是 $(101/100)|T|$ 且 $|E|\le N/400$，上述不等式给出剩余交点至少 $N/400$。示例同时核算原加权预算使用的有理余量 $(4499/2000)^2-5(101/100)=41001/4000000$。

## 依赖边界

模块只使用 Mathlib 的有限集合论。示例显式接收支撑总基数下界。上游加权质量与能量估计、将其转化成支撑下界的完整应用，以及最终五幂表示仍见原研究。未引入原稿中改编自社区的加权 Cauchy–Schwarz 源码。[Lean 示例](../../lean/Examples/ReflectedSupportSurplusKitDemo.lean) · [原研究归属](https://github.com/LogTruSoul/goldbach-squarefree-mobius-linnik/blob/388a5f38310981e6fec4bacf7f70c546f02f2adf/ATTRIBUTION.md)

工具辅助使用 GPT-6 系列与 Codex Desktop，具体构建号未提供。归属和验证范围在 PR 中记录。
