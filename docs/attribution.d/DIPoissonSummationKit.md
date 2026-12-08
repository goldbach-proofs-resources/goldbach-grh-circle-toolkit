# DIPoissonSummationKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIPoissonSummationKit.lean) · [示例](../../lean/Examples/DIPoissonSummationKitDemo.lean) · [许可证](../../LICENSE)

本模块证明 [Deshouillers–Iwaniec](https://eudml.org/doc/142975) 印刷页 256–257 的 Poisson 求和步，即 `DIProposition3OscillatoryKit` 留下的未证义务 `diPoissonSummationObligation`。

**所证结论。** 对 `N > 0` 与 `η : ℝ → ℝ`，若 `η` 是 `C^∞` 且 `supp η ⊆ [diCutoffSupportLo, diCutoffSupportHi] = [1/2, 3]`，则

> `∑_n η(n/N) e(An + B√n) = ∑_u ∫ η(t/N) e((A − u)t + B√t) dt`

其中 `e(x) = exp(2πi x)`，与论文约定一致。

**证明路线。** 不需要新的分析。Mathlib 已有 Schwartz 函数的 Poisson 求和公式 `SchwartzMap.tsum_eq_tsum_fourier`，而其 Fourier 变换 `Real.fourier_eq'` 取的正是论文的负号约定 `𝓕 f w = ∫ v, exp(−2πi⟪v, w⟫) • f v`，因此义务右端直接等于 `∑_u 𝓕 f u`，无需重指标。剩下的只是说明被积函数 `t ↦ η(t/N) e(At + B√t)` 是 Schwartz 函数：

- **光滑性。** `Real.contDiffAt_sqrt` 给出 `√·` 在每个 `t ≠ 0` 处对任意阶 `n : WithTop ℕ∞` 光滑，故相位 `t ↦ At + B√t` 在原点之外光滑。在 `t = 0` 处，支集假设给出 `η(t/N) = 0` 对一切 `t < N/2` 成立，而 `0 < N/2`，所以被积函数在 `0` 的一个邻域上恒等于零函数，于是在该点也光滑。
- **紧支集。** 同一支集假设给出被积函数的支集含于 `[N/2, 3N]`。
- 由 `HasCompactSupport.toSchwartzMap` 得到 `𝓢(ℝ, ℂ)` 中的元素。

**光滑阶。** 义务给出的是 `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η`，即 `C^∞`，这正是 `HasCompactSupport.toSchwartzMap` 要求的阶，也是本模块 `diSmoothOrder` 所命名的阶，无需降级。这里不能写成裸的 `⊤`：在 `ContDiff` 中 `⊤ : WithTop ℕ∞` 是 `ω`（解析），而支集在 `[1/2, 3]` 内的解析函数恒为零，会使义务空真。

**未被使用的假设。** 义务的两条 `Summable` 假设与 `|η t| ≤ 1` 假设在本证明中都没有被使用：`SchwartzMap.tsum_eq_tsum_fourier` 是 `tsum` 之间的无条件恒等式。实际用到的只有 `0 < N`、支集假设与 `η` 的 `C^∞` 光滑性。因此本模块所证的等式略强于义务本身。

**不在本模块范围内的内容。** 本模块只 discharge `diPoissonSummationObligation` 这一个义务，**不证明 (1.27)**。`diIntegrationByPartsObligation`（其陈述本身只覆盖 `θ < (2+√2)/2`）与印刷页 257 的零频行 `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)` 仍是未证义务；`DIProposition3OscillatoryKit` 已说明其 `diUnitGroupRamanujanGcdObligation` 不蕴含该零频行。上游也没有任何模块消费本模块的结论。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
