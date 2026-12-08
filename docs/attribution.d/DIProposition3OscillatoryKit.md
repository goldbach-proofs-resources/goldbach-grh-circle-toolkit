# DIProposition3OscillatoryKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3OscillatoryKit.lean) · [示例](../../lean/Examples/DIProposition3OscillatoryKitDemo.lean) · [许可证](../../LICENSE)

本模块冻结 [Deshouillers–Iwaniec](https://eudml.org/doc/142975) Proposition 3 的估计 (1.27)（印刷页 229），并机器核查其证明中印刷页 256–257 上属于初等分析与算术的部分。

**范围说明。** 本模块**不**证明 (1.27)。它证明的是：

* `u ≠ A` 的格点步 `|A − u| ≥ 1/c`（印刷页 257）；
* 截断的 Poisson 对偶尾的绝对可和性 `N ∑_{|u|≤M, u≠A} (|A−u|N)^{-p} ≤ 6 N (c/N)^p`（印刷页 257 的 `≪` 的一个显式常数实例）；
* `u = A` 时的剩余类塌缩 `α₁ ≡ α₂ (mod c) ⟹ δ₁ ≡ δ₂ (mod c)`（印刷页 257）；
* `f̂(A) ≪ N` 的平凡估计（印刷页 257）；
* `gcd/|m₁ − m₂|` 行和与 `ε` 预算。

**印刷论证只覆盖 (1.27) 的一部分。** 印刷页 256 开头写明 "Now we proceed to prove (1.27) for `c ≦ N^{1−ε}`, the remaining range `N^{1−ε} < c ≦ N` being covered by (1.26)"。本模块只形式化 `c ≦ N^{1−ε}` 这一半，(1.26) 那一半不在此。

**两条未证义务。** Poisson 求和 `∑ f(n) = ∑ f̂(u)`（`diPoissonSummationObligation`）与反复分部积分 `f̂(u) ≪ N(|A−u|N)^{-p}`（`diIntegrationByPartsObligation`）以 `Prop` 形式陈述，未被证明，也未被本模块任何定理假设。第三条义务 `diZeroFrequencyGcdObligation`（零频率 Ramanujan 界）由上游 von Sterneck 界 `RamanujanGcdBound.toolkit_ramanujanSum_norm_le_gcd` 证掉。

**两处与印刷文本的差异，均已在模块 docstring 中写明：**

* 印刷页 256 的截断是 `η(x) = 1 if x ∈ (1,2]; 0 if x ∉ (1/2,3)`，故 `η(t/N)` 的支集是 `[N/2, 3N]`。印刷页 257 的 `|B|/2√t ≦ (√2−1)θc^{-1}` 用了 `√t > √N`，只在整个支集的 `t ≥ N` 部分成立；在整个支集上常数变成 `2 − √2`，相位导数的余量 `1 − (2−√2)θ` 仅在 `θ < (2+√2)/2 ≈ 1.707` 时为正，印刷的 `θ < 2` 并不足够。
* `diIntegrationByPartsObligation` 因此取 `θ < (2 + √2)/2`，并把印刷的 `≪` 常数显式化为 `∃ K`，该 `K` 在 `p`、`θ`、`η` 之后、`N, ω, B, c` 之前量化。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
