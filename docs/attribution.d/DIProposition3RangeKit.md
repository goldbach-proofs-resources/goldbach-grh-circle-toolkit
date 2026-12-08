# DIProposition3RangeKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3RangeKit.lean) · [示例](../../lean/Examples/DIProposition3RangeKitDemo.lean) · [许可证](../../LICENSE)

本模块补 [Deshouillers–Iwaniec](https://eudml.org/doc/142975) Proposition 3 的估计 (1.27) 中由 (1.26) 覆盖的那一半区间（印刷页 256）。

**范围说明。** 本模块形式化的是印刷页 256 的这句话所对应的结论，端点约定见下：

> Now we proceed to prove (1.27) for c ≦ N^{1−ε}, the remaining range N^{1−ε} < c ≦ N being covered by (1.26).

即在互补区间 `N^{1−ε} ≤ c < N` 上，由上游已证的印刷 (1.26) 估计 `|B_a(θ,c,N)| ≪ (c + N + √(θcN)) ‖b_N‖₂²`（`DICuspKloostermanKit.exists_norm_cuspProposition3BPaper_le`，绝对常数）推出印刷 (1.27) 的界 `|B_a(θ,c,N)| ≪_ε θ^{−1/2} c^{1/2} N^{1/2+ε} ‖b_N‖₂²`。

**区间端点。** 印刷页 229 的 Proposition 3 写明 the last inequality holding provided `θ < 2` and `c < N`，故本模块采用严格上端点 `c < N`，这正是 (1.27) 的印刷假设；印刷页 256 的分区间句子在该端点处写作 `c ≦ N`。下端点本模块取 `N^{1−ε} ≤ c`，略强于印刷的 `N^{1−ε} < c`。

**隐含常数是绝对常数。** `estimate127RangeConstant` 不依赖 `ε`、尖点参数、`N`、`θ`、`b`，因此对印刷的 `≪_ε` 读法是容许的，且更强。`1 ≤ N` 不是额外假设：`P.modulusC ≥ 1` 由 `modulusC_pos`，故 `c < N` 已推出 `N > 1`。本模块也不需要 `1 ≤ c` 假设，因此陈述略强于 `DIProposition3OscillatoryKit.proposition3Estimate127` 的对应一半。

**不在本模块范围内的内容。** 本模块不把 `cuspProposition3BPaper` 与几何和 `Σ^Γ` 认同，也不在所述区间之外证明 (1.27)。`c ≦ N^{1−ε}` 那一半由 `DIProposition3OscillatoryKit` 处理，该模块仍带三个未证义务（`diPoissonSummationObligation`、`diIntegrationByPartsObligation` 与印刷页 257 的零频行 `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)`），且其已形式化路线不覆盖 `θ ∈ [(2+√2)/2, 2)`。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
