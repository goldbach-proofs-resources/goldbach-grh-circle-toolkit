# KuznetsovJPositiveAxisRZeroKit

[Lean 模块](../../lean/GoldbachCircleToolkit/KuznetsovJPositiveAxisRZeroKit.lean) · [示例](../../lean/Examples/KuznetsovJPositiveAxisRZeroKitDemo.lean) · [许可证](../../LICENSE)

本模块把 `KuznetsovJTransformRZeroKit` 已证的窗口极限与 `KuznetsovBesselTransformsKit` 的正半轴变换定义结合起来，对 (1.22) 的正半轴形式 `maassJPositiveAxisTransform` 证明谱参数 `r = 0` 处的可去值。`φ` 连续、`Function.support φ ⊆ Icc a b` 且 `0 < a` 时，

`Tendsto (fun r : ℝ ↦ if hr : r ≠ 0 then maassJPositiveAxisTransform r hr φ else 0) (𝓝[≠] (0 : ℝ)) (𝓝 (∫ x in Ioi (0 : ℝ), (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ)))`。

公开定理两条：`tendsto_maassJPositiveAxisTransform_zero_of_support_subset`（`:89`）给出上面的正半轴变换极限，`tendsto_maassJPositiveAxisTransform_zero`（`:121`）给出同一条极限在「`φ` 连续、`HasCompactSupport φ`、且 `∀ x ∈ tsupport φ, 0 < x`」这一假设下的版本。模块共 3 个声明：1 个私有辅助定理 `setIntegral_Ioi_eq_setIntegral_Icc`（`:63`）与 2 个公开定理。示例 `lean/Examples/KuznetsovJPositiveAxisRZeroKitDemo.lean` 共 7 个声明：1 个私有辅助定义 `tentTest`（`:22`）、4 个私有定理（`:25`、`:31`、`:49`、`:54`）与 2 个公开定理（`:64`、`:75`）；两条公开定理都取帐篷形测试函数 `tentTest a b x = ((max 0 (min (x - a) (b - x)) : ℝ) : ℂ)`，第二条走紧支撑形式。catalog 分片 `docs/catalog.d/KuznetsovJPositiveAxisRZeroKit.json` 的 `symbols` 只列两条公开定理的全限定名。

**式号来源。** 作者本轮亲自读了印刷页 228 的扫描图（本机 `verify-poisson/pdf/pdf10_x4.png`，页眉 `228`，右上 `J.-M. Deshouillers and H. Iwaniec`）：该页在 `where the Bessel transforms are defined by` 之后给出 (1.22) 的右端 `(π / sh π r) ∫₀^∞ ((J_{2ir}(x) − J_{−2ir}(x)) / (2 i)) φ(x) dx/x`，其积分区间是正半轴 `∫₀^∞`；同页 Theorem 1（Kuznetsov）的假设原文是 `φ a 𝒞³-class function with compact support in ]0, ∞)`。本模块第二条公开定理的假设（`φ` 连续、`HasCompactSupport φ`、`∀ x ∈ tsupport φ, 0 < x`）正是这条假设的紧支撑与正性部分；`𝒞³` 类的光滑性本模块用不到，模块只要求连续。本卡片只转录 (1.22) 的右端；左端是 `φ` 上加尖顶号（hat）在 `r` 处的值，本卡片不转录这个组合字符。上游 `KuznetsovBesselTransformsKit.lean:35` 的 docstring 把 `maassJKernel` 标为 (1.22)，`:56-61` 把 `maassJPositiveAxisTransform` 标为 (1.22) 的正半轴积分并说明它避开 `r = 0` 的可去值。本模块自身的 docstring 在 `:7-8` 说明 (1.22) 的积分区间是正半轴，全文不断言 (1.22) 所在的印刷页码（docstring `:7` 给出的是该论文的页码范围）。

**上游事实。** `KuznetsovBesselTransformsKit` 定义 `maassJKernel r φ x = ((Complex.besselJ (2 * Complex.I * r) (x : ℂ) - Complex.besselJ (-2 * Complex.I * r) (x : ℂ)) * (2 * Complex.I)⁻¹) * φ x * ((x⁻¹ : ℝ) : ℂ)`（`:36-39`）、`maassJTransform r _hr φ a b = (Real.pi / Real.sinh (Real.pi * r) : ℝ) • ∫ x in Icc a b, maassJKernel r φ x`（`:42-45`）与 `maassJPositiveAxisTransform r _hr φ = (Real.pi / Real.sinh (Real.pi * r) : ℝ) • ∫ x in Ioi 0, maassJKernel r φ x`（`:58-61`）。上游 `KuznetsovJTransformRZeroKit` 在 `:469` 证明窗口极限 `tendsto_maassJTransform_zero`（`0 < a`、`φ` 连续，滤子 `𝓝[≠] (0 : ℝ)`，极限为 `∫ x in Icc a b, (2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ)`），并在 `:57` 的范围说明中写明 `The positive-axis transform maassJPositiveAxisTransform is not extended here.`（原文 `maassJPositiveAxisTransform` 两侧带反引号）。本模块补上这一步。

**与既有归约定理的关系。** 基线的 `KuznetsovJGreen.lean:294-309` 已有公开定理 `maassJPositiveAxisTransform_eq_window`：`r ≠ 0`、`0 < a`、`Function.support φ ⊆ Icc a b` 时 `maassJPositiveAxisTransform r hr φ = maassJTransform r hr φ a b`，其证明用 `setIntegral_eq_integral_of_forall_compl_eq_zero`。本模块不依赖该模块（模块第 1 行的 import 列表不含它；docstring 在 `:23-26` 说明为何自证更一般形式），而是自己证明更一般的私有引理 `setIntegral_Ioi_eq_setIntegral_Icc`（`:63`）：同一条正半轴到窗口的化简还要用于极限被积函数 `(2 * deriv (fun ν : ℂ ↦ besselJ ν (x : ℂ)) 0) * φ x * ((x⁻¹ : ℝ) : ℂ)`，而 `maassJPositiveAxisTransform_eq_window` 不覆盖这个函数。

作者在基线 `cc49a79b153f0afe41aa2f24d9edcbb651ea1ecd`（`main` 的当前 tip，即上一分片 PR #558 的 squash 合入提交）的 `lean/` 全目录上逐文件子串计数实测（487 个 `.lean` 文件：GoldbachCircleToolkit 272、Examples 209、其他 6）：两条公开定理名、两条示例定理名、两个模块名以及两个私有名字 `setIntegral_Ioi_eq_setIntegral_Icc`、`tentTest` 共 8 个名字均 0 命中；`tendsto_maassJTransform_zero` 4 次 / 2 文件，`maassJPositiveAxisTransform` 14 次 / 4 文件，`maassJKernel` 40 次 / 6 文件，`maassJTransform` 51 次 / 10 文件，`tsupport` 55 次 / 5 文件，`HasCompactSupport` 41 次 / 9 文件，`setIntegral_congr_fun` 23 次 / 11 文件，`setIntegral_indicator` 4 次 / 2 文件，`exists_isMinOn` 4 次 / 3 文件，`exists_isMaxOn` 1 次 / 1 文件，`besselJ` 385 次 / 17 文件。基线上 `maassJPositiveAxisTransform` 的 14 次命中逐条看过（`KuznetsovBesselTransformsKit.lean` 的定义与偶性定理、`KuznetsovJGreen.lean` 与其示例的范数界与窗口等价定理、`KuznetsovJTransformRZeroKit.lean` 的范围说明），其中没有一条是 `r → 0` 的极限陈述。

**证明路线。** 第一步（私有引理 `setIntegral_Ioi_eq_setIntegral_Icc`，`:63`）证明：`0 < a` 且 `g` 在 `Icc a b` 外恒为零时 `∫ x in Ioi (0 : ℝ), g x = ∫ x in Icc a b, g x`。做法是先在 `Ioi 0` 上用 `setIntegral_congr_fun measurableSet_Ioi` 把正半轴积分换成 `(Icc a b).indicator g` 的正半轴积分（两者在 `Ioi 0` 上逐点相等：窗口内由 `Set.indicator_of_mem`，窗口外由 `Set.indicator_of_notMem` 与 `g x = 0`），再用 `setIntegral_indicator measurableSet_Icc` 换成 `Ioi (0 : ℝ) ∩ Icc a b` 上的积分，最后由 `0 < a` 得 `Ioi (0 : ℝ) ∩ Icc a b = Icc a b`。`setIntegral_congr_fun` 只需 `MeasurableSet s`、`setIntegral_indicator` 只需 `MeasurableSet t`，两者都不带可积性假设，所以本模块不需要先证正半轴被积函数可积。

第二步（`tendsto_maassJPositiveAxisTransform_zero_of_support_subset`，`:89`）先由 `hsupp` 与 `Function.mem_support` 得到 `hvan : ∀ x, x ∉ Icc a b → φ x = 0`，把第一步分别用于极限被积函数与 `maassJKernel r φ`（两者在窗口外都因 `φ x = 0` 而为零），于是极限目标与被积函数都从正半轴积分化为窗口积分；随后调用上游 `KuznetsovJTransformRZero.tendsto_maassJTransform_zero`（调用时显式给出 `a`、`b`），并用逐点形式的 `Tendsto.congr` 把窗口变换的 `dite` 表达式换成正半轴变换的 `dite` 表达式：`r = 0` 的分支由两次 `dite_eq_right` 化为 `0 = 0`，`r ≠ 0` 的分支由两次 `dite_eq_left`、`unfold` 与第一步的核积分等式闭合。

第三步（`tendsto_maassJPositiveAxisTransform_zero`，`:121`）对 `tsupport φ` 用 `Set.eq_empty_or_nonempty` 分两种情形。空的情形由 `tsupport_eq_empty_iff` 得 `φ = 0`；此时正半轴核积分由 `simp [maassJKernel]` 化为零、极限被积函数的正半轴积分由 `simp` 化为零，于是待证的是常值零函数到 `𝓝 0` 的极限，由 `tendsto_const_nhds` 给出。非空的情形用 `HasCompactSupport.isCompact` 与极值定理 `IsCompact.exists_isMinOn`、`IsCompact.exists_isMaxOn`（作用在恒等函数上）取 `a` 与 `b`，由 `isMinOn_iff`、`isMaxOn_iff` 与 `subset_tsupport` 得 `Function.support φ ⊆ Icc a b`，再由假设 `∀ x ∈ tsupport φ, 0 < x` 得 `0 < a`，于是归约到第二步。

**范围说明。** 本模块只延拓正半轴 Maass `J` 变换 `maassJPositiveAxisTransform`，不证 Kuznetsov 迹公式与任一条 Kuznetsov 恒等式，不涉及 `K` 变换，不涉及 Deshouillers–Iwaniec 的任何估计（包括 (1.25)、(1.26)、(1.27) 与 Proposition 3；这些式号与该命题的出处见上游 `docs/research/BESSEL_KUZNETSOV_DI.md:109-128`，不在本卡片引用的印刷页 228 上），也不涉及混合大筛的任何一步。支撑与 `0` 相交的测试函数未覆盖：模块 docstring 在 `:42-44` 说明此时极限被积函数在原点附近的行为类似 `2 * (log (x / 2) + γ) * φ(x) / x`，除非 `φ` 在原点消失，否则在原点不可积。两条公开定理都不要求窗口非空：第一条在 `b < a` 时 `Icc a b` 为空，由 `hsupp` 得 `φ = 0`，陈述平凡成立；第二条的非空分支里 `a`、`b` 由极值定理给出，自动有 `a ≤ b`，空窗口只出现在 `tsupport φ = ∅` 的分支（此时 `φ = 0`，两侧均为零）。本模块的连续性假设比印刷页 228 上 Theorem 1 的 `𝒞³` 类弱，模块不声称这种弱化在下游有任何用途。上游 `docs/research/BESSEL_KUZNETSOV_DI.md:45-46` 仍写「The removable value at `r=0` and either Kuznetsov identity remain unproved.」（原文 `r=0` 两侧带反引号，句子跨两行）；沿用上一分片的四文件做法，本轮不改该文档。上一分片（PR #558）已由维护者 squash 合入为 `cc49a79`；本分片合入之后，该句在 Maass `J` 变换的 `r = 0` 可去值这一项上已不再准确（窗口形式与正半轴形式都已证），两条 Kuznetsov 恒等式仍未证；这一处文档更新留待维护者处理。

## 验证

以下全部为作者在本机实跑，基线为 `cc49a79b153f0afe41aa2f24d9edcbb651ea1ecd`（`main` 的当前 tip，即上一分片 PR #558 的 squash 合入提交；本模块依赖其中的 `KuznetsovJTransformRZeroKit`），工作树为含本分片 4 个文件的 `upstream-jpos`（分支 `feat/maass-j-positive-axis-r-zero`，重基到该提交之上）。依赖闭包 8 个模块与上游两份文档（`docs/research/BESSEL_KUZNETSOV_DI.md`、`docs/attribution.d/BesselJOrder.md`）共 10 个文件在基线与工作树之间的 SHA-256 逐项相同（`ALL_IDENTICAL=True bases=2 files=10`）。

**隔离编译**（`python -B jpos_build.py jpos-deps-4 all`，一次性脚本，不在仓库内；每个模块执行 `lean --json -R <lean 根> -o <olean>`，staging 目录全新）。10 个模块按拓扑序：`BesselJAnalysisKit` 9.9 s、`ModifiedBesselKKit` 36.5 s、`BesselKDerivativesKit` 14.1 s、`BesselKOdeKit` 14.8 s、`BesselKImaginaryOrderKit` 15.9 s、`KuznetsovBesselTransformsKit` 13.3 s（1 条 info，来自上游模块）、`BesselJOrder` 14.2 s、`KuznetsovJTransformRZeroKit` 14.6 s、`KuznetsovJPositiveAxisRZeroKit` 13.0 s、`KuznetsovJPositiveAxisRZeroKitDemo` 31.6 s；全部 exit 0、0 错误 0 告警，`BUILD_DONE stage=all total=177.9s modules=10 nonclean=0`（逐项耗时为四舍五入后的秒数）。

**公理打印**（一次性脚本，不在仓库内；用 `lean --json` 打印 `#print` 的全部消息，含 info 级别；脚本文件名含有作者自写的静态守卫 `phi_static_guard.py` 的某个禁用词作为子串，该禁用词本身也不能写进本卡片，故脚本文件名不在此写出）。四条声明（两条公开定理与两条示例定理）的公理列表均为 `[propext, Classical.choice, Quot.sound]`，退出码 0。

**纯内核公理审计与 `leanchecker` 重放**（`python -B jpos_audit.py jpos-audit-3 jpos-deps-4`，一次性脚本，不在仓库内；前者用 `trustLevel := 0`、`loadExts := false` 收集常量与公理并与白名单比对，后者调用 `leanchecker -v`）。`AUDIT exit=0`（82.84 s）、`PURE_KERNEL_VERIFIED_CONSTS=13`：模块 6 个（3 个手写声明加 3 个辅助常量 `setIntegral_Ioi_eq_setIntegral_Icc._simp_1_1`、`setIntegral_Ioi_eq_setIntegral_Icc._simp_1_2`、`setIntegral_Ioi_eq_setIntegral_Icc._simp_1_3`）与示例 7 个（7 个手写声明，无辅助常量）；审计脚本逐个打印了这 13 个常量的全限定名。模块 `leanchecker -v` 重放 exit 0（44.41 s，输出 `replaying GoldbachCircleToolkit.KuznetsovJPositiveAxisRZeroKit`）；示例 `leanchecker -v` 重放 exit 0（39.77 s，输出 `replaying Examples.KuznetsovJPositiveAxisRZeroKitDemo`）。

**官方守卫正则扫描**（`python -B ksharp_guard_scan.py ksharp-guard-1/lean_guard.py <模块> <示例>`）。模块 7680 字节、示例 3985 字节，`FORBIDDEN_TOKEN_HITS: 0`、`CONTROL_CHARS: 0`、`INVISIBLE_CHARS: 0`，`OVERALL PASS`。

**静态守卫**（`python -B phi_static_guard.py <四个文件>`，exit 0）。四个文件 CR 字节 0、无 BOM、非空；U+00AB 与 U+00BB 均为 0；与标识符粘连的百分号 0；禁用词 0。模块、示例与本卡片的 ASCII 双引号 0（catalog 的 40 个是 JSON 语法必需）。模块最长行 94 字符、示例 92 字符（按字符计；按 UTF-8 字节计模块有 3 行超过 100 字节、最长 102 字节，示例 0 行；`.github/scripts/` 只有 `main_guard.py` 一个脚本，作者在其中检索行长相关模式命中 0，`scripts/ci_pr_gate.py` 同样命中 0）；模块与示例的 `import` 都只出现在第 1 行。

**四项仓库检查**（在本分片工作树；此时卡片与 catalog 分片都已存在）。

- `python -B .github/scripts/main_guard.py` → `main-guard scanned 1893 files (lean=552, py=169, json=454, workflows=2)`，`PASS: all static security and integrity checks succeeded.`；该脚本把工作树下除 `.git/` 外的全部文件计入 `files`，并对每个 `.py` 调用 `py_compile.compile`，会在工作树内写出被 `.gitignore` 忽略的 `.pyc`，因此重复运行时的文件总数会随 `.pyc` 的存在与否变化；本工作树的 `.git` 是链接工作树的普通文件，被计入总数。作者用一次性脚本按同一规则实测：本工作树共 1893 个文件，其中 169 个 `.pyc` 全部位于 15 个 `__pycache__` 目录内，排除 `.pyc` 后为 1724 个。
- `python -B scripts/check_links.py --root <工作树> --quiet` → `checked 2895 links in 536 files, broken 0`
- `python -B scripts/check_tool_catalog.py --root <工作树>` → `PASS: tool catalog is consistent (schema_version 1).`
- `python -B scripts/check_tier1_imports.py --root <工作树>` → `PASS: every Tier-1 module imports only Mathlib and GoldbachCircleToolkit.`

**未运行的检查。** `python verify.py --project <goldbach-proofs>/lean` 未运行：该脚本没有范围开关，会顺序重编本工作树的全部 484 个 Tier-1 纯 Mathlib 模块（`discover_ordered_modules` 在本工作树上实测：GoldbachCircleToolkit 273、Examples 210、`Examples` 1）。这个 484 与上文基线 `lean/` 全目录的 487 个 `.lean` 口径不同：487 测的是基线 `cc49a79` 本身、不含本分片的两个新文件；484 测的是含这两个新文件的工作树，并且 `discover_ordered_modules` 只收 `lean/GoldbachCircleToolkit/*.lean`、`lean/Examples/*.lean` 与 `lean/Examples.lean`（以模块名 `Examples` 追加），不含 `lean/TwistedPrimeSumGRH/` 的 5 个文件（工作树 `lean/` 共 489 个 `.lean`）。本卡片只列出实际跑过的检查：隔离编译、公理打印、纯内核公理审计、两处 `leanchecker` 重放、官方守卫正则扫描、静态守卫与四项仓库检查。完整门禁 `scripts/ci_pr_gate.py` 的裁决不在本卡片内，见本分片的 PR 正文。

## 字节绑定

| 文件 | 字节 | LF 行数 | SHA-256 |
| :--- | ---: | ---: | :--- |
| `lean/GoldbachCircleToolkit/KuznetsovJPositiveAxisRZeroKit.lean` | 7680 | 157 | `589C4345FA8D2DC6D4E2FCF74D92F03B9C6074F960AD6E6535969CB11CA5306F` |
| `lean/Examples/KuznetsovJPositiveAxisRZeroKitDemo.lean` | 3985 | 85 | `75A98464D74F9170B6E4DFA575CB8F9AEAF0A498C0674FFCF532D0619BFE0A65` |
| `docs/catalog.d/KuznetsovJPositiveAxisRZeroKit.json` | 2012 | 19 | `567EFE64950CDBDCA131EE5655FA48D3F6A10F148DA23339582FD9C6FB01E517` |

三个文件均为新增，CR 字节 0、无 BOM；模块与示例的 `import` 都只出现在第 1 行；catalog 的 `imports` 一条与源文件 import 顺序相同。本卡片不写自己的字节数与哈希。

本卡片定稿前经过三轮独立只读复核（子代理，禁跑 Lean、只读仓库文件）：第一轮审数学陈述、证明与全部行号引用并亲自读印刷页 228 的扫描图，第二轮独立重测卡片里的每个数字、字节绑定、守卫合规与 catalog 分片，第三轮确认前两轮提出的 6 处修正并复测全部数字。前两轮指出的 6 处（组合字符自述矛盾、页码断言措辞、`KuznetsovJGreen.lean` 的定理范围、不依赖该模块的出处、空窗口措辞、第二份上游文档未点名）已全部修正。第三轮另指出一处引文与扫描图不符：前两轮都判定 Theorem 1 假设的转录逐字符准确，第三轮指出印刷本右端是圆括号；作者亲自读取 6 倍放大图确认印刷为 `]0, ∞)`，已据此修正本卡片，该字符上前两轮的判断有误。三轮都没有运行编译、公理打印、纯内核公理审计、`leanchecker` 与完整门禁（受只读与禁跑约束），这些由作者本地实跑，不在其验证范围内。此后上一分片 PR #558 由维护者 squash 合入为 `cc49a79`，本分支重基到该提交，本卡片的基线数字在 `cc49a79` 上全部重测，整链编译、公理打印、纯内核公理审计与两处 `leanchecker` 重放也在重基后的树上重跑。生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
