# TwistedCharacterInterval 的归属和用法

[显式假设版](../../lean/TwistedPrimeSumGRH/TwistedCharacterIntervalOfGRH.lean) 和[使用上游 GRH 证明的推论](../../lean/TwistedPrimeSumGRH/TwistedCharacterInterval.lean) 均属 Tier 2。贡献者为 ZC635。新增代码按 [Apache-2.0](../../LICENSE) 发布，改编部分保留下方的 MIT 许可。

## 如何调用

这条估计依赖广义黎曼猜想（GRH）。`norm_sum_Ioc_le` 通过 `Main` 中的 `LFunction_ne_zero_of_half_lt_re` 取得 GRH。若调用者已有 GRH 的证明，可改用 `norm_sum_Ioc_le_of`。

对任意 $\varepsilon>0$，存在只依赖于 $\varepsilon$ 的常数 $C>0$。设 $q$ 是正整数，并令 $\chi$ 为模 $q$ 的非主狄利克雷特征，允许非本原特征。若 $u$ 为实数，且 $L,R$ 为自然数并满足 $X\ge\max(1,R)$，则

```math
\left\lvert \sum_{k=L+1}^{R} \chi(k)\,k^{-iu} \right\rvert \leq C\sqrt{X}\,\bigl(q(1+\lvert u\rvert)X\bigr)^{\varepsilon}
```

这里对区间内的所有整数求和。平方根中的 $X$ 控制右端点。这条估计没有给出区间长度的平方根界。取 $u=0$ 可直接用于未扭曲的特征和。

导入 `TwistedPrimeSumGRH.TwistedCharacterInterval` 后，可使用上游提供的 GRH 证明。该模块末尾有取 $u=0$ 的完整示例。

```lean
obtain ⟨C, hC, bound⟩ := TwistedCharacterInterval.norm_sum_Ioc_le hε
have h := bound q χ hχ u X L R hX hR
```

如只需显式假设版，导入 `TwistedPrimeSumGRH.TwistedCharacterIntervalOfGRH` 即可，无需 `Main`。它把 [`TwistedGRH.GRHH` 的定义](../TWISTED_PRIME_SUMS.md)直接写在参数类型中，因而也无需导入整个扭曲素数和模块。已有 `hGRH : TwistedGRH.GRHH` 时可直接传入。

```lean
obtain ⟨C, hC, bound⟩ := TwistedCharacterInterval.norm_sum_Ioc_le_of hGRH hε
have h := bound q χ hχ u X L R hX hR
```

两种调用都需要 `[NeZero q]`、`hε : 0 < ε`、`hχ : χ ≠ 1`、`hX : 1 ≤ X` 和 `hR : (R : ℝ) ≤ X`。证明先用部分和的 Mellin 积分得到 $|L(s,\chi)|\le q |s|/\Re s$，再把各个虚部的估计平移到同一高度，最后在半整数截点应用 Perron 公式。

## 来源与改编

- 锁定 [goldbach-proofs 的 e708c93](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/e708c93cd2e7ee185622af40972874eea0bb4172/lean)，使用 Lean 4.36.0 和该版本的 Mathlib。`norm_sum_Ioc_le` 所在的模块直接导入 [Main](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e708c93cd2e7ee185622af40972874eea0bb4172/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean) 中 Levent Alpöge 与 Claude 的 `LFunction_ne_zero_of_half_lt_re`。使用这一推论时，调用者无需另传 GRH。
- 绝对收敛区的逐项上界和实部为 2 的下界改编自 Mark Vladimir Prizmic 的 [Dirichlet.lean](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/d8f3b6f06e7462ff68f4ef4a4bb251174a681e3c/LindelofGRH/Dirichlet.lean)。这里以 `HasSum.norm_le_of_bounded` 比较尾和。对数估计直接调用同一作者的 [Littlewood 模块](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e708c93cd2e7ee185622af40972874eea0bb4172/lean/Conjectures/EmberEdisonNumberTheory/OeisLindelofDirichletFromGrh/Littlewood.lean)，见 [上游 PR #11082](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/11082)。
- 直接导入 lixiang90 及贡献者的 [HalfIntegerPerron](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e708c93cd2e7ee185622af40972874eea0bb4172/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletSeries/HalfIntegerPerron.lean) 和 [PerronRectangle](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/e708c93cd2e7ee185622af40972874eea0bb4172/lean/Conjectures/EmberEdisonNumberTheory/HalfIntegerPerron/AnalyticNumberTheory/DirichletSeries/PerronRectangle.lean)。源版本为 `ee0c5f6412e1e6b564f60fda355415ff90173ee3`，许可为 Apache-2.0。
- 主定理公理检查只列出 `propext`、`Classical.choice`、`Quot.sound`。复验时需使用真实依赖，方法见 [Tier 2 审计指南](../TWISTED_PRIME_SUMS.md#validation-scope-and-axiom-audits)。
- 生成模型为 OpenAI Codex（GPT-6，主会话未显示更细版本号），Mellin 积分部分另由 gpt-6.3-astra 协助。运行工具为 Codex CLI 0.180.0-alpha.5.1。未记录人工逐行证明复核。

## 改编部分的许可

```text
MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
