# DIZeroFrequencyPrintRefuteKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIZeroFrequencyPrintRefuteKit.lean) · [示例](../../lean/Examples/DIZeroFrequencyPrintRefuteKitDemo.lean) · [许可证](../../LICENSE)

本模块给出 Deshouillers–Iwaniec p.257 印刷零频行的机器核查反例。

**印刷行与读法。** 印刷 p.257 在 `u = A` 的情形写 `|Σ_{δ₁} e((m₁−m₂)δ₁/c)| = |S_aa(0, m₁−m₂; c)| ≦ (m₁−m₂, c)`。该页同时使用 `≦` 与 `≪`：`≦` 用在带显式常数的系数一不等式上（同一页的 `|B|/2√t ≦ (√2−1)θc⁻¹ ≦ 2(√2−1)c⁻¹`），`≪` 用在带隐含常数的估计上（同一页的 `f̂(A) = ∫η(t/N)e(B√t)dt ≪ |B|⁻¹N^{1/2}`）。零频行写的是 `≦`，因此是系数一断言。

**见证。** `q = 49`、`w = 7`、`u = 1`、`γ = 7`，即 `Γ₀(49)` 的尖点 `a = 1/7`。印刷 p.241 的 (2.12)（`α = au + bw`、`β = b`、`γ = ((c/w)u − a)u + du − bw`、`δ = du − bw`）作用于矩阵 `M = (1 0; 49 1) ∈ Γ₀(49)`，代入 `a = 1`、`b = 0`、`c = 49`、`d = 1`、`u = 1`、`w = 7` 得 `α = 1`、`β = 0`、`γ = 7`、`δ = 1`；这组值满足 `αδ − βγw = u²` 与 (2.6)–(2.11)（`(δ,w) = 1`；`(δ−γ, γuq/w) = (−6, 49) = 1 = u`；`(δ−γ)δ = −6 ≡ 1 (mod 7)`；`α + γ = 8 ≡ 0 (mod 1)`；`(α+γ)(δ−γ) = −48 ≡ 1 (mod 49)`；`αδ = 1 ≡ 1 (mod 49)`）。Kloosterman 模为 `c_K = γq/(w,q/w) = 49`（印刷行把它写作 `c`，而 (2.12) 用同一个字母指矩阵左下元素），(2.15) 的可容许集是 49 以下满足 `δ ≡ ±1 (mod 7)` 的 14 个类。以上代入与核对是对印刷页的读法，本模块不形式化。

**主定理。**

- `seven_lt_norm_cuspKloostermanSum_witness`：对任意选择子 `A`，`(7 : ℝ) < ‖cuspKloostermanSum witnessParams A 0 7‖`；
- `exists_printed_zero_frequency_bound_false`：存在满足 `P.gcdWQ ∣ P.γ` 的 `P`、`A`、`n`，使 `((n.gcd P.modulusC : ℕ) : ℝ) < ‖cuspKloostermanSum P A 0 n‖`；
- `not_forall_norm_cuspKloostermanSum_zero_le_gcd`：系数一读法在不带范围限制的全称形式下为假。

支撑引理：`witnessParams_deltaSet` 给出可容许集等于 14 个类的显式 `Finset`；`witnessParams_sum_re` 给出零频和的实部为 `14·cos(2π/7)`；`seven_lt_fourteen_cos` 用 `Real.strictAntiOn_cos` 与 `Real.cos_pi_div_three` 给出 `7 < 14·cos(2π/7)`；`witnessParams_gcdWQ_dvd_gamma` 给出 `7 ∣ 7`。

**范围说明。** 本模块不证印刷行，也不声称与印刷行一致。`cuspKloostermanSum P A 0 n` 与印刷 `S_aa(0,n;c)` 的等同是 (2.14) 在 `m = 0` 的读法加上上游 `DIZeroFrequency.norm_cuspKloostermanSum_zero`（去掉模 1 的前因子），该等同是对印刷页的读法，本模块不形式化它。本模块形式化的范围条件只有必要条件 `P.gcdWQ ∣ P.γ`（即 `c ≡ 0 (mod q)`）；印刷行的其余范围条件在本见证上成立，但同样是对印刷页的读法，未形式化：p.256 证明 (1.27) 的范围是 `c ≦ N^{1−ε}`、求和为 `N < m, n ≦ 2N`，故取整数 `N` 满足 `49 ≦ N^{1−ε}`（此时 `N ≥ 49`）并取 `m₁ = N + 8`、`m₂ = N + 1`（都在 `(N, 2N]` 内，`m₁ − m₂ = 7`）即可；p.257 的零频行用于 `m₁ ≠ m₂`。`not_forall_norm_cuspKloostermanSum_zero_le_gcd` 的全称形式对 `P` 不加任何范围假设，比印刷行的全称形式更强。本模块不证修正因子 `2 ^ P.gcdWQ.primeFactors.card` 最优，也不形式化比值在所有尖点上无界；本模块也不判断带该因子的修正界是否足以恢复 (1.27) 的最终估计。

上游 `DIZeroFrequencyKit.norm_cuspKloostermanSum_zero_le` 已证修正界 `‖cuspKloostermanSum P A 0 n‖ ≤ 2 ^ P.gcdWQ.primeFactors.card * (n.gcd P.modulusC)`；在本见证上 `P.gcdWQ = 7`，修正界读作 `14`。本模块不重复该定理。

**原文校对。** 本轮读扫描页核对：p.257 同页并用 `≦`（系数一，如 `|B|/2√t ≦ (√2−1)θc⁻¹ ≦ 2(√2−1)c⁻¹`）与 `≪`（隐含常数，如 `f̂(A) = ∫η(t/N)e(B√t)dt ≪ |B|⁻¹N^{1/2}`），零频行印的是 `|Σ_{δ₁} e((m₁−m₂)δ₁/c)| = |S_aa(0, m₁−m₂; c)| ≦ (m₁−m₂, c)`；p.241 的 Lemma 2.4、(2.6)–(2.11) 与 (2.12) 已读图核对，代入结果见上；p.242 的 (2.15) 已读图核对，三条为 `(δ₁, γq/w) = 1`、`(γ + uδ₁, w) = 1`、`δ₁(γ + uδ₁) ≡ u mod (w, q/w)`，第三条无上划线，与上游 `deltaAdmissible` 逐条对应；p.256 已读图核对 `c ≦ N^{1−ε}` 与 `Σ_{N<m,n≦2N}`。另由独立只读子代理对照扫描页逐条核对：上游 `deltaSet` 与印刷 (2.15) 的解集一致；`cuspKloostermanSum P A 0 n` 与印刷 `S_aa(0,n;c)` 的识别按 (2.14) 在 `m = 0` 读成立（前因子模 1）；失败的是估计本身。上游 `DIZeroFrequencyKit` 的 docstring 仍写该识别尚需对照印刷页审计，本模块不修改上游文件，该审计结论只记录在本卡片；识别本身是读法，不是形式化结论。

**实测核查。** 在全新暂存目录按拓扑序编译 24 模块导入闭包与本模块、示例，共 26 个模块、595.4 s，本模块与示例均 0 错误 0 告警。两个 `.lean` 文件的静态守卫实测 `CR = 0`、ASCII 双引号 0、U+00AB/U+00BB 计数 0、与标识符粘连的 `%` 0、非空。公理审计：编译模块的 27 个常量全部通过纯内核 `collectAxioms`（`trustLevel := 0`），公理只有 `propext`、`Classical.choice`、`Quot.sound`；`leanchecker -v` 重放 exit 0。符号复验：源文件公开声明 19 条与 catalog `symbols` 19 条双向一致（两个差集都为空）；编译模块共 27 个常量，其余 8 个按辅助常量规则归类为编译器自动生成。仓库单元测试、`main_guard`、`check_links`、`check_tool_catalog` 与本地完整门禁在最终字节上的结果记录在 PR 正文。

当前工作树字节：模块 SHA-256 `6E37C138BF5C2C9B7C0D458676F54F9ED4892994E2010F5E1126649755C29CCA`、11891 字节、240 行；示例 SHA-256 `C62B3D5F00A8741F673189D5EF649829A3FCF516C9EAE9F3D568790AF9F71C78`、1506 字节、36 行；catalog 分片 SHA-256 `82446DB62BB420E43AD56BA9774FBA77446A4CA461D29908065F3B98E0484167`、2883 字节、36 行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。

**复核记录。** 已由独立只读子代理做一轮复核；该轮不运行 Lean、不运行仓库脚本、不修改被复核文件。结论 PASS，无 MAJOR；3 条 MINOR 与 4 条 NIT 均已在本版修正。

- MINOR 1：模块 docstring、示例 docstring 与 catalog 摘要把形式化条件 `P.gcdWQ ∣ P.γ` 等同于印刷行的完整范围。已改为「必要条件」措辞，并补上见证满足 (2.6)–(2.11) 与 p.256 范围条件的读法。
- MINOR 2：`not_forall_norm_cuspKloostermanSum_zero_le_gcd` 对 `P` 不加范围假设，比印刷行的全称形式更强。模块 docstring 与本卡片已改为「不带范围限制的全称形式」。
- MINOR 3：本卡片原先写「模块常量 27 个，catalog `symbols` 19 条，双向差集为空」，把编译环境常量数与源文件声明数混用。已改为按源文件声明数与 catalog 双向比对，并单列 27 个编译常量。
- NIT：本卡片把工作树字节称作「当前提交字节」；本卡片在报告 `.lean` 文件 U+00AB/U+00BB 为 0 的同一句里自身含这两个字符；模块 docstring 用「realized by」易把矩阵 `M` 误读为缩放矩阵；模块 docstring 里 `c` 同时指矩阵元素与 Kloosterman 模。四处均已改写，后者改用 `c_K`。

该轮复核明确未核实：两个 `.lean` 文件的可编译性、公理审计与 `leanchecker` 结果、仓库单元测试与门禁数字（这些由作者本地实测），以及 p.259 及以后的印刷页。
