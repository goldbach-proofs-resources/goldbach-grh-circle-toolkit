# DIProposition3OscillatoryKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3OscillatoryKit.lean) · [示例](../../lean/Examples/DIProposition3OscillatoryKitDemo.lean) · [许可证](../../LICENSE)

本模块冻结 [Deshouillers–Iwaniec](https://eudml.org/doc/142975) Proposition 3 的估计 (1.27)（印刷页 229），并机器核查其证明中印刷页 256–257 上属于初等分析与算术的部分。

**范围说明。** 本模块**不**证明 (1.27)。它证明的是：

* `u ≠ A` 的格点步 `|A − u| ≥ 1/c`（印刷页 257）；
* 截断的 Poisson 对偶尾的一致界 `N ∑_{|u|≤M, u≠A} (|A−u|N)^{-p} ≤ 6 N (c/N)^p`（印刷页 257 的 `≪` 的一个显式常数实例）；
* `u = A` 时的剩余类塌缩 `α₁ ≡ α₂ (mod c) ⟹ δ₁ ≡ δ₂ (mod c)`（印刷页 257）；
* `f̂(A) ≪ N` 的平凡估计（印刷页 257）；
* `gcd/|m₁ − m₂|` 行和与 `ε` 预算。

**印刷论证只覆盖 (1.27) 的一部分。** 印刷页 256 开头写明 "Now we proceed to prove (1.27) for `c ≦ N^{1−ε}`, the remaining range `N^{1−ε} < c ≦ N` being covered by (1.26)"。本模块只形式化 `c ≦ N^{1−ε}` 这一半，(1.26) 那一半不在此。

**已形式化的路线也不覆盖印刷的全部 `θ` 范围。** 冻结陈述按印刷量化 `0 < θ < 2`，但 `diIntegrationByPartsObligation` 只在 `θ < (2+√2)/2 ≈ 1.707` 下陈述，因为全支集相位导数余量 `1 − (2−√2)θ` 恰好在该阈值以下为正。故 `θ ∈ [(2+√2)/2, 2)` 不在本模块的路线之内；印刷的 `θ < 2` 能否通过例如在 `t = N` 处切分积分来恢复，此处未决。

**隐含常数的读法。** 印刷 (1.27) 写 `≪_ε`；印刷页 232 Theorem 5 (1.38) 明确写明 "the constant implied in ≪ depending on ε alone"。`proposition3Estimate127` 依此把 `∃ C` 放在 `ε` 之后、`P` 之前，即 `C` 对尖点 `a`、`q`、`c` 一致。这是对印刷文本的一种读法，在此记录，因为印刷 (1.27) 本身未明说。

**未证义务。** Poisson 求和 `∑ f(n) = ∑ f̂(u)`（`diPoissonSummationObligation`）与反复分部积分 `f̂(u) ≪ N(|A−u|N)^{-p}`（`diIntegrationByPartsObligation`）以 `Prop` 形式陈述，未被证明，也未被本模块任何定理假设。

**印刷的零频行未证。** 印刷页 257 的 `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)` **未**被本模块证掉：印刷的 `δ₁`-和取遍 (2.15)–(2.16) 的解集，该集合一般是 `(ZMod c)ˣ` 的**真子集**，因此本模块由上游 von Sterneck 界 `RamanujanGcdBound.toolkit_ramanujanSum_norm_le_gcd` 证掉的完全单位群 Ramanujan 界（`diUnitGroupRamanujanGcdObligation`）是**另一个命题**。具体反例：`q = 12, w = 4, u = 1, γ = 1`，则 `modulusOne = 3`、`gcdWQ = 1`、`modulusC = 12`，`δ₁ = 2` 满足 `Nat.Coprime 2 3`、`IsCoprime 3 4` 与模 `gcdWQ = 1` 的 (2.15) 同余，故 `2 ∈ deltaSet`，但 `Nat.gcd 2 12 = 2 ≠ 1`。

**与印刷文本的差异，均已在模块 docstring 中写明：**

* 印刷页 256 的截断是 `η(x) = 1 if x ∈ (1,2]; 0 if x ∉ (1/2,3)`，故 `η(t/N)` 的支集是 `[N/2, 3N]`。印刷页 257 的 `|B|/2√t ≦ (√2−1)θc^{-1}` 未写出 `t` 的范围；使其在支集上成立的唯一读法是 `√t > √N`，即只在 `t ≥ N` 部分成立——这个限制是本模块的重建，不是印刷文本。在整个支集上常数变成 `2 − √2`。
* `diIntegrationByPartsObligation` 因此取 `θ < (2 + √2)/2`，并把印刷的 `≪` 常数显式化为 `∃ K`，该 `K` 在 `p`、`θ`、`η` 之后、`N, ω, B, c` 之前量化。
* 印刷页 257 只给出合并后的 `≪ θ^{-1}cN^{1+ε}‖b_N‖₂⁴`；`∑_{m₁≠m₂} |b_{m₁}b_{m₂}| (m₁−m₂,c)/|m₁−m₂| ≪ N^ε ‖b_N‖₂²` 是本模块自己的中间步骤，不是印刷行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
