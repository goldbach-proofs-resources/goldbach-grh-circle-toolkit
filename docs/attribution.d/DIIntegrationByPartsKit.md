# DIIntegrationByPartsKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIIntegrationByPartsKit.lean) · [示例](../../lean/Examples/DIIntegrationByPartsKitDemo.lean) · [许可证](../../LICENSE)

本模块证明 [Deshouillers–Iwaniec](https://eudml.org/doc/142975) 印刷页 256–257 的反复分部积分步，即 `DIProposition3OscillatoryKit` 留下的未证义务 `diIntegrationByPartsObligation`。

**所证结论。** 对任意 `p : ℕ`（义务形式上要求 `p ≥ 2`，但该假设未被使用，见下文）、`0 < θ < (2+√2)/2` 与 `η : ℝ → ℝ`，若 `η` 是 `C^∞` 且 `supp η ⊆ [diCutoffSupportLo, diCutoffSupportHi] = [1/2, 3]`，则存在只依赖 `p`、`θ`、`η` 的常数 `K ≥ 0`，使得对任意 `N > 0`、`c > 0`、`1/c ≤ |ω|`、`|B| ≤ 2θ(√2−1)√N/c` 有

> `‖∫ η(t/N) e(ωt + B√t) dt‖ ≤ K · N · (|ω| · N)^{-p}`

其中 `e(x) = exp(2πi x)`，积分取遍 `ℝ`，与论文约定一致。关键是 `K` 在 `N`、`ω`、`B`、`c` **之前**选取，这正是义务的量词顺序。

**证明路线。** 不需要在证明中**建立** `η` 在支集端点处的平坦性：平坦性本身是自动的（支集假设使 `η` 在 `[1/2, 3]` 之外恒为 0，而 `C^∞` 于是迫使 `η` 的各阶导数在两个端点都为 0），但下面的论证从不使用这一事实。

- **换元 `t = N s²`。** 相位变成 `Ψ(s) = ωNs² + B√N s`，其导数 `Ψ′(s) = 2ωN(s + μ)`（`μ = B/(2ω√N)`）对 `s` 是**仿射**的。于是 `ρ = 1/Ψ′ = (2ωN)⁻¹(s+μ)⁻¹`，其各阶导数有闭式 `ρ^{(m)}(s) = (2ωN)⁻¹ · (−1)^m m! ((s+μ)⁻¹)^{(m+1)}`（对应 Lean 中 `diIbpRho` 的定义），振幅变成 `2Ns η(s²)`，光滑。
- **区间加宽。** 像区间 `[√(1/2), √3]` 加宽到 `[√(1/2) − ε, √3 + ε]`，其中 `ε = δ/(2√2)`、`δ = 1 − (2−√2)θ > 0`。加宽后振幅在两个端点的**整个邻域**上恒为 0，所以每次分部积分的边界项自动消失，不需要调用「`η` 各阶导数在端点为 0」这一事实。
- **实值递推。** `g_{k+1} = −(g_k ρ)′` 保持实值，`ℂ` 只在最后进入，避开 `Complex.ofReal` 与 `iteratedDeriv` 的交互。
- **`ContDiffAt` 形式的分部积分步。** `ρ` 在 `s = −μ` 处有极点，**不是**全局光滑的，所以单步引理 `diIbp_step` 只假设 `g`、`ρ`、`Ψ` 在积分区间上逐点 `ContDiffAt`。
- **显式常数。** 递推常数取显式形式 `2A · T^p`，`A` 只依赖 `p`、`θ` 与 `η`（它是在加宽区间 `[diIbpLo θ, diIbpHi θ]` 上对 `s·η(s²)` 各阶导数取的上确界，故经由区间依赖 `θ`），`T = diIbpTotalConst (diIbpEps θ) p` 只依赖 `p` 与 `θ`。这正是让 `K` 能在 `N`、`ω`、`B`、`c` 之前选取的原因。
- **总装。** 整轴积分 → 支集在 `[N/2, 3N]` → 换元 `t = N s²` → 加宽到 `[diIbpLo θ, diIbpHi θ]` → `p` 次分部积分 → `norm_integral_le_of_norm_le_const`，并用 `(N|ω|)⁻¹^p = (|ω|N)^{-(p:ℝ)}` 收尾。

**光滑阶。** 义务给出的是 `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η`，即 `C^∞`，这正是本模块 `diIbpSmoothOrder` 所命名的阶，无需降级。这里不能写成裸的 `⊤`：在 `ContDiff` 中 `⊤ : WithTop ℕ∞` 是 `ω`（解析），而支集在 `[1/2, 3]` 内的解析函数恒为零，会使义务空真。

**阈值。** 义务中的阈值是 `θ < (2+√2)/2 ≈ 1.707`，来自整支集 `t ≥ N/2` 上极点分离的最坏情形 `1 − (2−√2)θ > 0`。它**不是**印刷页 229 Proposition 3 的 `θ < 2`；上游 `DIProposition3OscillatoryKit` 已说明能否例如在 `t = N` 处拆分积分来恢复印刷的 `θ < 2` 仍未解决，本模块也不声称恢复它。

**未被使用的假设。** 义务的 `2 ≤ p` 与 `|η t| ≤ 1` 两个假设在本证明中都没有被使用。实际用到的只有 `0 < N`、`0 < c`、`1/c ≤ |ω|`、`|B|` 的界、支集假设与 `η` 的 `C^∞` 光滑性。

**不在本模块范围内的内容。** 本模块只 discharge `diIntegrationByPartsObligation` 这一个义务。它**不证明** (1.25)、(1.26)、(1.27)，也不证明印刷页 257 的零频行 `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)`；`DIProposition3OscillatoryKit` 已说明其 `diUnitGroupRamanujanGcdObligation` 不蕴含该零频行。上游另有模块处理 (1.26) 与 (1.27) 的部分情形，本模块不消费也不重复它们。上游也没有任何模块消费本模块的结论。

**许可证。** 本模块以 Apache-2.0 释出，见仓库根 [LICENSE](../../LICENSE)。

**生成模型与工具。** 生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
