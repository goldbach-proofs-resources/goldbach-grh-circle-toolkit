# DIProposition3DualIntegralKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIProposition3DualIntegralKit.lean) · [示例](../../lean/Examples/DIProposition3DualIntegralKitDemo.lean) · [许可证](../../LICENSE)

本模块给出 Deshouillers–Iwaniec 印刷 p.257 在频率 `u = A` 处的两条估计，此时相位的线性部分抵消，`f̂(A) = ∫ η(t/N) e(B√t) dt`：

- `diDual_whole_line_bound`：设 `0 < a`、`a ≤ diCutoffSupportHi`、`η` 为 `diIbpSmoothOrder` 光滑且支撑在 `[a, diCutoffSupportHi]` 内，则存在 `K ≥ 0`（只依赖 `a` 与 `η`），对一切 `0 < N` 与 `B ≠ 0` 有 `‖∫ t : ℝ, η(t/N) · e(B√t)‖ ≤ K · |B|⁻¹ · √N`，即印刷的 `f̂(A) ≪ |B|⁻¹ N^{1/2}`。
- `diDual_trivial_bound`：同一光滑与支撑假设下（不需要 `0 < a`），存在 `K ≥ 0`（只依赖 `a` 与 `η`），对一切 `0 < N` 与任意 `B`（含 `B = 0`）有 `‖∫‖ ≤ K · N`，即印刷同行的 “besides the trivial estimate `f̂(A) ≪ N`”。印刷 p.257 没有说明这一分支用在哪里；把它读作对角线 `m₁ = m₂` 的情形是本模块的推断。
- `diDual_inv_freq_le`：`0 < N`、`0 < c`、`0 < θ`、`B = 2(√m₁ − √m₂)θ / c`、`0 < mᵢ ≤ 2N`、`m₁ ≠ m₂` 时 `|B|⁻¹ √N ≤ √2 · c · N / (θ |m₁ − m₂|)`，即印刷的 `≪ cN/(θ|m₁−m₂|)`。
- `exists_paperEta_dualIntegral`：与印刷 p.256 约束相容的截断函数 `exists_paperAdmissibleEta` 满足上述两条的假设，故两条估计非空；它是上游 `exists_paperEta_integrationByParts` 在本模块两条估计上的对应物。

路线是换元 `t = N s²`（上游 `diIbp_change_of_variables`），此后相位 `B √N · s` 为线性，一次分部积分（上游 `diIbp_step`）的逆导数 `(B √N)⁻¹` 是常数；积分区间 `[diDualLo a, diDualHi]` 严格大于 `η` 的支撑，故两端边界项消失。

**范围说明。** 本模块不证明 (1.27)：对 `u` 的求和、Poisson 步、Cauchy–Schwarz 在 `δ₁`、`δ₂` 上的展开、印刷零频行 `|S_aa(0,m₁−m₂;c)| ≦ (m₁−m₂,c)` 与最终组装都不在其中。

本模块证明的是印刷 p.257 那两行所陈述的估计。相对印刷 p.256 的非印刷内容有三处：

1. 把二进块 `N < m, n ≦ 2N` 弱化为 `0 < mᵢ ≤ 2N`；
2. 把常数 `√2` 显式写出（被印刷的 `≪` 吸收）；
3. 把两条估计陈述为对参数化截断函数类成立（`0 < a ≤ diCutoffSupportHi`、任意 `diIbpSmoothOrder` 光滑的 `η` 且 `supp η ⊆ [a, diCutoffSupportHi]`），并对一切 `0 < N` 与 `B ≠ 0`（trivial 支对任意 `B`）全称量化。印刷 p.256 只给出 `η` 在 `(1,2]` 上为 1、在 `(1/2,3)` 外为 0、且为 `C^∞` 这三条约束，既没有参数 `a`，也没有对 `N`、`B` 的全称量化。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。已由独立子代理做三轮只读复核，三轮都不运行 Lean。

- 第一轮针对修订前快照（SHA-256 `771D08B6…`，640 行）：未发现文本可见的编译阻断，指出 1 处未确认风险（`positivity` 可能不消耗 `hM₀0`、`hM₁0`，在 `-DwarningAsError` 下会成为未使用变量错误），已改为显式项。
- 第二轮针对本 PR 的四个文件，结论 PARTIAL（主要因为该复核不运行 Lean）：模块、示例与 catalog 分片在文本复核与可运行的确定性门禁下无误；指出 2 处 MAJOR、3 处 MINOR、2 处 NIT，均已修正——其中包括归属卡片里一处关于印刷页的错误断言（已对照 p.256 扫描核实并改写），以及「本文件不含」清单与本模块主定理相矛盾的措辞。
- 第三轮针对第二轮修订后的四个文件，结论 PARTIAL：确认第二轮的 6 项修法全部到位、未引入新的错误断言、定理陈述与证明零改动；指出 2 处 MINOR（范围声明漏了参数化这一处、MINOR 5 的修法漏了第 4 处节标题）与 5 处 NIT，均已在本版中修正。

仓库门禁 G3 的单元测试 `tests/test_delivery_pipeline.py` 另发现本模块 docstring 含 ASCII 双引号（`to_delivery_fragment` 的静态守卫禁止 toolkit 模块出现 ASCII 双引号、`«`、`»` 以及与标识符粘连的 `%`），已改为反引号引用；该测试现通过。

当前提交字节（SHA-256 `AC5B8D61E06409E086B4A5AFB83D1F7CBF5BA8103084E1D8F611C91308004D4A`，663 行）已通过编译（0 错误 0 告警）、内核公理审计（33 个常量全部在白名单内）与 `leanchecker` 重放（exit 0）。人工复核尚未进行，待上游审阅。
