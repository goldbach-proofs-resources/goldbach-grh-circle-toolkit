# DIGaussianFirstMomentKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIGaussianFirstMomentKit.lean) · [示例](../../lean/Examples/DIGaussianFirstMomentKitDemo.lean) · [许可证](../../LICENSE)

本模块形式化印刷 p.260 在推导 (5.6) 与 (5.7) 时引用的高斯一阶矩恒等式：`∫_{-∞}^{∞} t e^{-(t/K)²} sin(2tξ) dt = √π K³ ξ e^{-(ξK)²}`。印刷 p.260 在该式之前写「Moreover we have (see [G-R], p. 214)」，因此这是 Deshouillers–Iwaniec 引用的外部公式，不是他们证明的命题；本模块也不声称证明它，只把它与它所属的一般高斯一阶矩一起形式化。Gradshteyn–Ryzhik p. 214 原书作者未查阅，`[G-R]` 的出处是 Deshouillers–Iwaniec 自己的引用。

**背景。** 印刷 p.260 在给出 `K_{2it}(y) = ∫_0^∞ e^{-y ch ξ} cos(2tξ) dξ = (y/2t) ∫_0^∞ e^{-y ch ξ} sh ξ sin(2tξ) dξ`（原文注 the latter following by partial integration）之后写「Moreover we have (see [G-R], p. 214)」，随后是本模块形式化的那一行；紧接着是 `Hence` 与 (5.6) `Φ(x) = √π i K³ ∫_0^∞ e^{-(ξK)²} ξ th ξ sin(x ch ξ) dξ`、`On integrating by parts we obtain another formula` 与 (5.7) `x Φ(x) = √π i K³ ∫_0^∞ e^{-(ξK)²} (1 − ξ th ξ − 2ξ²K²) cos(x ch ξ) dξ/ch ξ`，以及「When treated trivially (5.6) yields Φ(x) ≪ 1 while (5.7) yields Φ(x) ≪ x^{-1}K². Therefore it is optimal to use (5.6) if c > K^{-2}N and (5.7) if c ≦ K^{-2}N.」

上游情况（作者在本轮基线 `c52a285` 上实测）：`lean/GoldbachCircleToolkit/` 共 243 个模块，其中出现 `Real.sin`（按词边界计，不含 `Real.sinh`）的有 15 个文件；`Real.sin` 落在某个 `∫` 之后 400 字符窗口内的只有 6 个声明、共 12 次出现，全部在 `ChebyshevPositiveScalarKit.lean`（1 个声明）与 `FejerSpectralEnvelopeKit.lean`（5 个声明），且都是区间积分 `∫ t in a..b, …`，`Real.sin` 出现在等式右端或分母里（例如 `ChebyshevPositiveScalarKit.lean:238` 的 `∫ t in a..b, Real.cos (c * t) = (Real.sin (c * b) - Real.sin (c * a)) / c`，以及 `FejerSpectralEnvelopeKit.lean:307` 的 `4 / Real.sin d`），没有一处是 `ℝ` 上含 `e^{-a x²} sin(ω x)` 的一阶矩；字面 `K ^ 3` 在该目录 0 命中。上游的零阶矩有三处公开形式：`DIHybridLargeSieveKit.integral_exp_neg_gaussian_mul_exp_I_frequency`（`:57`）、`DIHybridLargeSieveKit.norm_integral_exp_neg_gaussian_mul_exp_I_frequency`（`:67`，即 `:57` 的范数形式 `‖∫ x, e^{iωx} e^{-a x²}‖ = √(π/a) e^{-ω²/(4a)}`，该定理同时列在上游 catalog 分片的 `symbols` 里）与 `MontgomeryPairCorrelation.gaussian_fourier_scaled`（`MontgomeryCoreKit.lean:48`，`∫ t, e^{-(t/T)²} e^{iωt} dt = √π T e^{-(Tω/2)²}`），另有两个私有的相位高斯引理（`DIHybridLargeSieveKit.lean:219`、`:230`）。印刷 p.260 的高斯一阶矩在上游从未形式化，本模块补上它。

**主定理。**

- `integral_mul_exp_neg_mul_sq_mul_sin`：对 `0 < a` 与任意 `ω : ℝ`，`∫ x, x e^{-a x²} sin(ω x) = (ω / 2a) √(π/a) e^{-ω²/(4a)}`。证明先取 Mathlib `fourierIntegral_gaussian` 的实部得到零阶矩 `∫ x, e^{-a x²} cos(ω x) = √(π/a) e^{-ω²/(4a)}`（私有引理 `integral_exp_neg_mul_sq_mul_cos`，其中先把复幂 `(π/a)^(1/2 : ℂ)` 证成 `√(π/a)` 的强制再取实部），再对 `ω` 用 `hasDerivAt_integral_of_dominated_loc_of_deriv_le` 求导，控制函数 `|x| e^{-a x²}` 由 `integrable_mul_exp_neg_mul_sq` 给出，闭式导数用 `HasDerivAt.unique` 对齐；被积函数的可积性由私有引理 `integrable_exp_neg_mul_sq_mul_cos` 提供。
- `integral_mul_exp_neg_sq_div_mul_sin`：印刷行本身。对 `0 < K` 与任意 `ξ : ℝ`，`∫ t, t e^{-(t/K)²} sin(2tξ) = √π K³ ξ e^{-(ξK)²}`。由上一条取 `a = 1/K²`、`ω = 2ξ` 得到。

**与既有上游结论的关系。** 本模块只 `import Mathlib`，不 import `DIHybridLargeSieveKit`：零阶矩作为私有引理由 Mathlib 的 `fourierIntegral_gaussian` 取实部得到，不重复上游的公开引理。因此本模块在仓库内的导入闭包只有它自身一个模块（另加 `Mathlib`）；本次交付涉及的仓库内 Lean 模块共两个，即本模块与导入它的示例。

**范围说明。** 本模块不证 (5.5)、(5.6)、(5.7)，不涉及 `Φ(x) = ∫_{-∞}^{∞} t² e^{-(t/K)²} ∫_{-i}^{i} K_{2it}(xv) dv/v` 中的围道积分与虚数阶修正 Bessel 函数，也不涉及混合大筛的任何一步。

**不是印刷的读法。** 印刷行不带 `K` 的正性假设；`0 < K` 是本模块自己的假设，且不可省：`(t/K)²` 在印刷公式中于 `K = 0` 处无定义，而对 `K ≠ 0`，左端 `∫ t, t e^{-(t/K)²} sin(2tξ)` 关于 `K` 是偶函数、右端 `√π K³ ξ e^{-(ξK)²}` 关于 `K` 是奇函数；`0 ≤ K` 也是把 `√(π K²)` 变成 `√π K` 所必需的。

**原文校对。** 作者本轮直接读 GDZ 扫描页 `di-pages/band_p260_284_3.png` 核对了：该带开头的 `= (y/2t) ∫_0^∞ e^{-y ch ξ} sh ξ sin(2tξ) dξ`、`the latter following by partial integration. Moreover we have (see [G-R], p. 214)`、本模块形式化的那一行、`Hence`、(5.6)、`On integrating by parts we obtain another formula`、(5.7)，以及 `When treated trivially (5.6) yields Φ(x) ≪ 1 while (5.7) yields Φ(x) ≪ x^{-1}K². Therefore it is optimal to use (5.6) if c > K^{-2}N and (5.7) if c ≦ K^{-2}N.`。扫描页来自 GDZ，与此前扫描页来源不同；页码与图像序号的对应（canvas 序号 + 1 = 图像号）已在本轮之前用 p.256 与 p.257 两页页眉验证（图像 `00000280` 的页眉为 `256`，图像 `00000281` 的页眉为 `257`），p.260 对应图像 `00000284`。作者未读 p.260 以外的页，也未读 Gradshteyn–Ryzhik。

**实测核查。** 在全新暂存目录 `gauss-olean-4` 编译本模块与示例两个模块，28.3 s，0 错误 0 告警（`BUILD_DONE stage=all total=28.3s modules=2 nonclean=0`）。本模块首版在 `gauss-olean-1` 编译失败（10 个错误，含一条定理级 `whnf` 超时），修订后在 `gauss-olean-2` 剩 3 个错误，最终在 `gauss-olean-3` 通过（26.3 s）；`gauss-olean-4` 是在模块 docstring 与示例修订之后的最终字节上重编。该隔离编译用 `lean --json -R <lean 根> -o <olean>`，不带告警即错误的开关，但实测告警数为 0；本地门禁 G5 默认 `strict_warnings = True`，会把改动 Lean 文件的编译告警记为 problem。确定性门禁预检（`gauss_g4probe.py`，直接调用 `scripts/ci_pr_gate.py` 的 `run_gate1_static_security`、`run_gate2_lane_triage`、`run_gate4_math_quality_and_dedup`，`changes` 形状与 `diff_trees` 一致）：G1 PASS、G2 PASS、G4 PASS；G4 的 `substance_metrics` 为 `public_theorems = 2`、`unbounded_theorems = 2`、`local_definitions = 0`、`high_similarity_theorems = 0`，`near_duplicates = 0`；G4 另给出 1 条非阻断 `[RELATED_EXISTING:0.53]`，指向 `MontgomeryPairCorrelation.gaussian_fourier_scaled`。作者核实该上游定理是零阶矩（复值，被积函数为 `e^{-(t/T)²} e^{iωt}`），本模块的两条公开定理是一阶矩（被积函数含因子 `x` 与 `sin(ω x)`），二者不是同一条陈述。两个 `.lean` 文件的静态守卫实测（最终字节）：`CR = 0`、ASCII 双引号 0、U+00AB 与 U+00BB 计数 0、与标识符粘连的 `%` 0、非空、无 BOM；模块中 `import` 一词只出现在第 1 行；模块最长行 103 字符，超 100 字符的唯一 1 行是 docstring 表格行（本仓库既有模块的 docstring 表格行最长 407 字符，见 `DIWeilBranchKit.lean:51`）；模块共 4 个声明（2 个 `private theorem`、2 个公开 `theorem`）。catalog 分片的 `imports` 与源文件 import 顺序逐项相同（均为 `Mathlib`），`symbols` 2 条。公理审计（最终字节）：编译模块的 11 个常量全部通过纯内核 `collectAxioms`（`trustLevel := 0`，`loadExts := false`），公理只有 `propext`、`Classical.choice`、`Quot.sound`（`AUDIT exit=0`，83.05 s，`PURE_KERNEL_VERIFIED_CONSTS=11`）；`leanchecker -v` 重放 exit 0（43.39 s，输出 `replaying GoldbachCircleToolkit.DIGaussianFirstMomentKit`）。符号复验（最终字节）：catalog `symbols` 2 条全部出现在编译模块中（`SYMBOLS_NOT_IN_MODULE=0`）；编译模块共 11 个常量，其中 2 个是公开定理、2 个是私有引理（名称带 `_private.` 前缀）、其余 7 个是辅助常量。私有引理按本仓库惯例不列入 `symbols`（上游 `DIHybridLargeSieveKit` 的 catalog 分片同样不列其私有引理）；`symbols` 既不被 `scripts/check_tool_catalog.py` 校验，也不被 `scripts/ci_pr_gate.py` 校验。

当前工作树字节：模块 SHA-256 `C0F8A4FA07B1047B1B6B0DC74ED41B7C7F84F57AB3C0EA7EBC5C3CD432BD8867`、12303 字节、244 行；示例 SHA-256 `86FDE2D52192DCC2F7CB6BEB5F2CF61976716FFBEE9F4EE1B0AA4E16A4D41158`、1663 字节、38 行；catalog 分片 SHA-256 `D0E372A98CE4B66DB3FDB0C15819C4647930608EFF7C62107EB52E2E0CDC1C73`、1642 字节、19 行。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。

**复核记录。** 已由独立只读子代理做一轮复核；该轮不运行 Lean、不运行仓库脚本、不修改被复核文件。

- 结论 PARTIAL：无 MAJOR，2 条 MINOR、4 条 NIT。复核自行读了三张 p.260 扫描带与 p.256、p.257 两页页眉带，独立重测了三个文件的 SHA-256、字节数与行数（与本卡片完全一致），并独立复算了 `a = 1/K²`、`ω = 2ξ` 的实例化，得到 `√π K³ ξ e^{-(ξK)²}`。
- MINOR 1（已修订）：本卡片原写上游零阶矩「有两处公开形式」，遗漏了 `DIHybridLargeSieveKit.norm_integral_exp_neg_gaussian_mul_exp_I_frequency`（`:67`，公开，且列在上游 catalog 分片的 `symbols` 里）。作者复核该定理确为公开定理后，已改为「三处公开形式」并注明 `:67` 是 `:57` 的范数形式。
- MINOR 2（已由实测回答，代码未改）：复核指出模块 `:83` 的 `rw [hnorm]` 依赖 `rw` 自带的 `rfl` 能关闭自反的 `≤` 目标，而它在全仓找不到先例，因此无法在不运行 Lean 的前提下佐证。作者的回答是实测证据：上一版在 `rw [hnorm]` 之后写 `exact le_rfl`，编译报 `:80:4 No goals to be solved`，这直接证明 `rw [hnorm]` 已闭合该目标；删去 `exact le_rfl` 后 `gauss-olean-3` 与 `gauss-olean-4` 均为 0 错误 0 告警，纯内核审计与 `leanchecker` 重放亦通过。因此不改成 `simp` 收尾，代码保持不变。
- NIT 1（已修订）：`Real.sin` 落在积分窗口内的计数单位原未说明，已改为「6 个声明、共 12 次出现」，并补上 `FejerSpectralEnvelopeKit.lean:307` 的 `4 / Real.sin d` 作为分母里的例子。
- NIT 2（已修订）：原写本仓库表格行「可达 303」，实际最长为 407 字符（`DIWeilBranchKit.lean:51`），已改。
- NIT 3（已修订）：原写「导入闭包只有它自己与示例两个模块」措辞不精确，已改为「在仓库内的导入闭包只有它自身一个模块（另加 `Mathlib`）；本次交付涉及的仓库内 Lean 模块共两个」。
- NIT 4（不改，附说明）：复核指出模块 docstring `:43` 的表头 `| Lean declaration | paper |` 含整词 `Lean`，而 `scripts/to_delivery_fragment.py` 的说明提到上游 `local_check_proof` 关注 import 头之后的 `Lean` 等整词。作者核实已提交的 `DIProposition3OscillatoryKit.lean:52` 使用完全相同的表头，属既有惯例；本仓库自带的 `assert_guard_clean` 不查此项，`main_guard.py` 与 879 项单元测试在本树上均通过，故不改。
- 该轮明确未核实：可编译性、公理审计、`leanchecker` 重放、门禁数字、Mathlib 引理的确切签名（均由作者本地实测；复核另说明本机无 Mathlib 源码，故引理签名是以已提交上游的同形调用作间接佐证）、示例 `:29` 的 `simpa only [neg_one_mul, mul_one, div_one]` 是否一次闭合、远端 PR 状态（复核未调用 `gh`）。
