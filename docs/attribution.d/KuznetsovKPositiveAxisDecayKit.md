# KuznetsovKPositiveAxisDecayKit

[Lean 模块](../../lean/GoldbachCircleToolkit/KuznetsovKPositiveAxisDecayKit.lean) · [示例](../../lean/Examples/KuznetsovKPositiveAxisDecayKitDemo.lean) · [许可证](../../LICENSE)

本模块补上上游 `KuznetsovKDecayKit` 明确声明未覆盖的部分：窗口估计不再要求 `3 * b ≤ 2 * |r|`，并给出正半轴变换 `maassKPositiveAxisTransform` 的谱估计。上游的核估计只适用于 `3 * x ≤ 2 * |r|`，因此整条正半轴被排除在外。本模块在 `x = 2 * |r| / 3` 处把正半轴分成两个区域，两个区域共用因子 `Real.exp (-|r| * Real.pi)`，由 (1.23) 的归一化 `Real.cosh (Real.pi * r)` 吸收。

当 `1 ≤ |r|`、`0 < a`、`φ` 连续且 `Function.support φ ⊆ Icc a b` 时，`‖maassKPositiveAxisTransform r φ‖ ≤ (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) + Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))) * ∫ x in Icc a b, ‖φ x‖ / x`；窗口形式 `maassKTransform r φ a b` 在只假设 `1 ≤ |r|`、`0 < a`、`φ` 连续时满足同一个不等式。

公开定理三条：`abs_imaginaryOrderValue_two_mul_le_of_two_thirds`（`:134`）给出 `2 * |r| / 3 ≤ x` 时核的界 `|K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))`；`norm_maassKTransform_le_of_one_le_abs`（`:362`）给出窗口估计；`norm_maassKPositiveAxisTransform_le`（`:418`）给出正半轴估计。模块共 11 个声明：8 个私有定理（`:97`、`:103`、`:108`、`:211`、`:270`、`:289`、`:312`、`:347`）与 3 个公开定理。示例 `lean/Examples/KuznetsovKPositiveAxisDecayKitDemo.lean` 共 7 个声明：1 个私有辅助定义 `kWindowTest`（`:23`）、3 个私有定理（`:26`、`:32`、`:45`）与 3 个公开定理（`:54`、`:65`、`:78`）。catalog 分片 `docs/catalog.d/KuznetsovKPositiveAxisDecayKit.json` 的 `symbols` 只列三条公开定理的全限定名。

**式号来源。** 本卡片不转录印刷页上的 (1.23) 原文，式号 (1.23) 取自上游模块的 docstring：`KuznetsovBesselTransformsKit.lean:8` 写 `equations (1.21)--(1.23)`，`:47` 把 `maassKTransform` 标为 (1.23) 的窗口形式，`:63-64` 把 `maassKPositiveAxisTransform` 标为 (1.23) 的正半轴积分；`KuznetsovKDecayKit.lean:8` 同样写 (1.23)。作者本轮没有读该论文的印刷页扫描图，因此本卡片与模块都不断言 (1.23) 所在的印刷页码；模块 docstring 在 `:9` 给出该论文的页码范围 `219--288`，那是从上游 docstring 转录的论文信息，不是作者对印刷页的核验。模块 docstring 同样写明式号取自上游 docstring、印刷页未读。

**上游事实。** `KuznetsovBesselTransformsKit` 定义 `besselKKernel r φ x = (BesselK.imaginaryOrderValue (2 * r) x : ℂ) * φ x * ((x⁻¹ : ℝ) : ℂ)`（`:28-29`）、`maassKTransform r φ a b = (4 / Real.pi * Real.cosh (Real.pi * r) : ℝ) • ∫ x in Icc a b, besselKKernel r φ x`（`:48-50`）与 `maassKPositiveAxisTransform r φ = (4 / Real.pi * Real.cosh (Real.pi * r) : ℝ) • ∫ x in Ioi 0, besselKKernel r φ x`（`:65-67`），并在 `:204` 给出紧窗口上的可积性 `besselKKernel_integrableOn`、在 `:258` 给出紧支撑下的整条实轴可积性 `besselKKernel_integrable_of_compact_support`。上游 `KuznetsovKDecayKit` 在 `:91` 给出窗口估计 `norm_maassKTransform_le_of_three_mul`，其假设是 `0 < a`、`3 * b ≤ 2 * |r|` 与 `Continuous φ`；其 docstring 在 `:32-40` 写明该模块不证正半轴变换。上游 `BesselKImaginaryOrderSharpDecayKit` 在 `:889` 给出 `3 * x ≤ 2 * |r|` 时的尖锐界 `abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half`（`Real.exp (-|r| * Real.pi) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))`）。上游 `BesselKImaginaryOrderDecayKit` 在 `:457` 给出对一切 `0 < x` 成立的轮廓平移界 `abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zero`（`|K_{iτ}(x)| ≤ Real.exp (-|τ| * a) * BesselK.value 0 (x * Real.cos a)`，`0 < a < Real.pi / 2`）。上游 `ModifiedBesselKKit` 在 `:543` 给出对任意 `ν : ℝ` 成立的、对第二个参数的反对单调性 `value_antitone_in_x_of_pos`（`0 < x`、`x ≤ y` 时 `value ν y ≤ value ν x`，本模块在 `ν = 0` 处使用），在 `:450` 给出 `value_le_scaled_gaussian_tail`（`BesselK.value ν x ≤ Real.exp (-x + ν ^ 2 / x) * (Real.sqrt (Real.pi / (x / 4)) / 2)`）。本模块把后三条与尖锐界拼起来，得到覆盖整条正半轴的逐点核界。

**与上游模块的关系。** 本模块第 1、2、3 行的 import 是 `GoldbachCircleToolkit.BesselKImaginaryOrderDecayKit`、`GoldbachCircleToolkit.BesselKImaginaryOrderSharpDecayKit` 与 `GoldbachCircleToolkit.KuznetsovBesselTransformsKit`；不 import `KuznetsovKDecayKit`，原因是它的 `cosh_mul_exp_neg_abs`（`:54`）是 `private`，无法跨模块调用。本模块在自己的命名空间内重证了这个恒等式（`:312`），并新增私有引理 `prefactor_mul_exp`（`:347`）。本模块还在自己的命名空间内重证了 `setIntegral_Ioi_eq_setIntegral_Icc`（`:289`），上游 `KuznetsovJPositiveAxisRZeroKit.lean:63` 的同名引理是 `private` 且属于另一个命名空间。代价是约四十行重复，换来不改动 main 上已有文件、没有合并冲突风险。

**基线命中计数。** 作者在基线 `3e707a9e847646d7ea26c3d7ef25216d231dfdf3`（`main` 的当前 tip，即 PR #560 的 squash 合入提交）的 `lean/` 全目录上逐文件子串计数实测（491 个 `.lean` 文件）。本分片新增 18 个声明（模块 11 个、示例 7 个），逐个测过：模块的 11 个声明名里，9 个在基线上 0 命中（3 个公开定理名 `abs_imaginaryOrderValue_two_mul_le_of_two_thirds`、`norm_maassKTransform_le_of_one_le_abs`、`norm_maassKPositiveAxisTransform_le`，以及私有引理名 `one_div_abs_le_one`、`one_div_abs_pos`、`half_inv_le_sin`、`norm_besselKKernel_le`、`integrable_norm_div_of_compact_support`、`prefactor_mul_exp`），2 个与上游私有声明重名：`setIntegral_Ioi_eq_setIntegral_Icc` 在基线上 3 次 / 1 文件命中，逐个查过，全部出自 `lean/GoldbachCircleToolkit/KuznetsovJPositiveAxisRZeroKit.lean`（`:63` 声明、`:103` 与 `:112` 调用）；`cosh_mul_exp_neg_abs` 在基线上 2 次 / 1 文件命中，全部出自 `lean/GoldbachCircleToolkit/KuznetsovKDecayKit.lean`（`:54` 声明、`:108` 调用）。示例的 7 个声明名在基线上全部 0 命中（`kWindowTest`、`continuous_kWindowTest`、`kWindowTest_eq_zero_of_not_mem`、`support_kWindowTest`、`norm_maassKTransform_le_windowDemo`、`norm_maassKTransform_le_one_windowDemo`、`norm_maassKPositiveAxisTransform_le_windowDemo`）。两个模块名 `KuznetsovKPositiveAxisDecayKit`、`KuznetsovKPositiveAxisDecayKitDemo` 与命名空间名 `KuznetsovKPositiveAxisDecay` 在基线上同样 0 命中。基线上已有的相关名字：`imaginaryOrderValue` 96 次 / 9 文件，`besselKKernel` 23 次 / 3 文件，`maassKTransform` 15 次 / 3 文件，`maassKPositiveAxisTransform` 5 次 / 1 文件，`value_antitone_in_x_of_pos` 1 次 / 1 文件，`value_le_scaled_gaussian_tail` 2 次 / 1 文件，`abs_imaginaryOrderValue_le_exp_neg_abs_mul_value_zero` 3 次 / 2 文件，`abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half` 4 次 / 3 文件，`besselKKernel_integrable_of_compact_support` 2 次 / 2 文件，`besselKKernel_integrableOn` 3 次 / 2 文件，`norm_maassKTransform_le_of_three_mul` 3 次 / 2 文件，`BesselKImaginaryOrderSharpDecayKit` 5 次 / 3 文件，`BesselKImaginaryOrderDecayKit` 2 次 / 1 文件。本模块的窗口定理名特意取 `norm_maassKTransform_le_of_one_le_abs` 而不是 `norm_maassKTransform_le`，因为后者是上游 `norm_maassKTransform_le_of_three_mul` 的子串，会让命中计数变得含糊。

**证明路线。** 第一步（`one_div_abs_le_one`，`:97`；`one_div_abs_pos`，`:103`）由 `1 ≤ |r|` 得到 `0 < 1 / |r| ≤ 1`。

第二步（`half_inv_le_sin`，`:108`）证明 `1 / (2 * |r|) ≤ Real.sin (1 / |r|)`。做法是用 Mathlib 的 `Real.mul_le_sin`（`0 ≤ x`、`x ≤ Real.pi / 2` 时 `2 / Real.pi * x ≤ Real.sin x`）与 `Real.pi_le_four` 得到 `1 / 2 ≤ 2 / Real.pi`，再与 `1 / |r| ≥ 0` 相乘。

第三步（`abs_imaginaryOrderValue_two_mul_le_of_two_thirds`，`:134`）取轮廓平移量 `a = Real.pi / 2 - 1 / |r|`，由第一步得到 `0 < a < Real.pi / 2`，于是上游的轮廓平移界适用；`-(2 * |r|) * a = -|r| * Real.pi + 2` 给出阶因子 `Real.exp (-|r| * Real.pi + 2)`；`Real.cos a = Real.sin (1 / |r|)` 由 `Real.cos_pi_div_two_sub` 得到；由 `2 * |r| / 3 ≤ x` 与第二步得到 `1 / 3 ≤ x * Real.sin (1 / |r|)`；上游的反对单调性给出 `BesselK.value 0 (x * Real.sin (1 / |r|)) ≤ BesselK.value 0 (1 / 3)`；上游的 `value_le_scaled_gaussian_tail` 在 `1 / 3` 处给出 `Real.exp (-(1 / 3)) * Real.sqrt (3 * Real.pi)`（其中 `Real.sqrt (Real.pi / ((1 / 3) / 4)) = 2 * Real.sqrt (3 * Real.pi)`）。三项相乘并用 `Real.exp_add` 整理，得到 `|K_{2ir}(x)| ≤ Real.exp (-|r| * Real.pi) * (Real.exp (5 / 3) * Real.sqrt (3 * Real.pi))`。

第四步（`norm_besselKKernel_le`，`:211`）把核的范数写成 `|imaginaryOrderValue (2 * r) x| * ‖φ x‖ / x`，再按 `3 * x ≤ 2 * |r|` 是否成立分两种情形：成立时用上游的尖锐界，不成立时用第三步的界；两种情形都落在同一个和式 `24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|) + Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)` 之下，于是对一切 `0 < x` 有一个统一的逐点界。

第五步（`integrable_norm_div_of_compact_support`，`:270`）证明 `‖φ x‖ / x` 在整条实轴上可积：窗口内用 `Icc a b` 上的连续性（`a > 0` 保证 `x ≠ 0`），窗口外由 `φ x = 0` 恒为零。

第六步（`setIntegral_Ioi_eq_setIntegral_Icc`，`:289`）证明正半轴上的集合积分等于紧窗口上的集合积分，做法是 `setIntegral_congr_fun`、`setIntegral_indicator` 与 `Ioi 0 ∩ Icc a b = Icc a b`。

第七步（`cosh_mul_exp_neg_abs`，`:312`；`prefactor_mul_exp`，`:347`）证明 `(4 / Real.pi * Real.cosh (Real.pi * r)) * Real.exp (-|r| * Real.pi) = 2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi))`。

第八步（`norm_maassKTransform_le_of_one_le_abs`，`:362`）用 `norm_integral_le_integral_norm`（本版 Mathlib 的这个引理不需要可积性假设）控制积分的范数，用 `integral_mono_ae` 与第四步的逐点界控制被积函数的范数积分，再用第七步吸收归一化因子。

第九步（`norm_maassKPositiveAxisTransform_le`，`:418`）与第八步相同，但积分域是 `Ioi 0`：核在正半轴上的可积性由上游 `besselKKernel_integrable_of_compact_support` 给出，控制函数的可积性由第五步给出，最后用第六步把右端的正半轴积分换成窗口积分。

**范围说明。** 本模块只处理 (1.23) 的 `K` 变换，不涉及 `J` 变换，不证 Kuznetsov 迹公式与任一条 Kuznetsov 恒等式，不涉及 Deshouillers–Iwaniec 的任何估计（包括 (1.25)、(1.26)、(1.27) 与 Proposition 3），也不涉及混合大筛的任何一步。`1 ≤ |r|` 的假设没有去掉：两个区域在 `x = 2 * |r| / 3` 处相接，而大参数区域所用的平移量 `1 / |r|` 只在这个范围内 admissible（`0 < a < Real.pi / 2` 与 `1 / (2 * |r|) ≤ Real.sin (1 / |r|)` 都用到 `1 / |r| ≤ 1`）。常数 `24`、`15` 与 `Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)` 不声称最优。窗口估计比上游 `norm_maassKTransform_le_of_three_mul` 多出 `Real.exp (5 / 3) * Real.sqrt (3 * Real.pi)` 一项，因此在 `3 * b ≤ 2 * |r|` 的范围内它更弱；换来的是不再要求 `b` 与 `r` 的关系，并覆盖整条正半轴。正半轴估计要求支撑含于 `Icc a b` 且 `0 < a`，支撑碰到原点的测试函数未覆盖。上游 `docs/research/BESSEL_KUZNETSOV_DI.md` 全文没有提到 `KuznetsovKDecayKit`（作者在基线上检索该字符串，命中 0），也没有关于 `K` 变换谱估计的句子，因此本分片不会使该文档出现失真陈述；沿用前几个分片的四文件做法，本轮不改该文档。

## 验证

以下全部为作者在本机实跑，基线为 `3e707a9e847646d7ea26c3d7ef25216d231dfdf3`（`main` 的当前 tip，即 PR #560 的 squash 合入提交），工作树为 `upstream-kaxis`（分支 `feat/maass-k-positive-axis-decay`，基于该提交；含该基线的全部文件与本分片新增的 4 个文件）。依赖闭包 9 个模块与上游四份文档（`docs/research/BESSEL_KUZNETSOV_DI.md`、`docs/attribution.d/BesselKImaginaryOrderDecayKit.md`、`docs/attribution.d/BesselKImaginaryOrderSharpDecayKit.md`、`docs/attribution.d/KuznetsovKDecayKit.md`）共 13 个文件在基线与工作树之间的 SHA-256 逐项相同（`ALL_IDENTICAL=True bases=2 files=13`）。

**隔离编译**（`python -B kaxis_build.py kaxis-all-4 all`，一次性脚本，不在仓库内；每个模块执行 `lean --json -R <lean 根> -o <olean>`，staging 目录全新）。11 个模块按拓扑序：`BesselJAnalysisKit` 11.3 s、`ModifiedBesselKKit` 21.0 s、`BesselKDerivativesKit` 12.8 s、`BesselKImaginaryOrderDecayKit` 14.0 s、`BesselKOdeKit` 18.2 s、`BesselKImaginaryOrderKit` 14.4 s、`KuznetsovBesselTransformsKit` 11.9 s（1 条 info，来自上游模块）、`OscillatoryIntegralSmoothingKit` 19.6 s、`BesselKImaginaryOrderSharpDecayKit` 14.7 s、`KuznetsovKPositiveAxisDecayKit` 13.1 s、`KuznetsovKPositiveAxisDecayKitDemo` 12.1 s；全部 exit 0、0 错误 0 告警，`BUILD_DONE stage=all total=163.2s modules=11 nonclean=0`（逐项耗时为四舍五入后的秒数，其和为 163.1 s，与 total 相差 0.1 s）。

**公理打印**（`python -B jorigin_printdeps.py kaxis-all-4 kaxis-decl-1/PrintDeps.lean`，一次性脚本，不在仓库内；用 `lean --json` 打印 `#print` 的全部消息，含 info 级别）。六条声明（三条公开定理与三条示例定理）的公理列表均为 `[propext, Classical.choice, Quot.sound]`，`PRINTDONE rc=0`。

**纯内核公理审计与 `leanchecker` 重放**（`python -B kaxis_audit.py kaxis-audit-5 kaxis-all-4`，一次性脚本，不在仓库内；前者用 `trustLevel := 0`、`loadExts := false` 收集常量与公理并与白名单比对，后者调用 `leanchecker -v`）。`AUDIT exit=0`（84.23 s）、`PURE_KERNEL_VERIFIED_CONSTS=23`。模块与示例的拆分由 `python -B kaxis_constlist.py kaxis-audit-6 kaxis-all-4` 逐个打印全限定名得到（`CONSTLIST exit=0 44.81s`，模块 `consts=14`、示例 `consts=9`、`TOTAL 23`）：模块 14 个（11 个手写声明加 3 个辅助常量 `setIntegral_Ioi_eq_setIntegral_Icc._simp_1_1`、`_simp_1_2`、`_simp_1_3`）与示例 9 个（7 个手写声明加 2 个辅助常量 `kWindowTest.eq_1`、`kWindowTest._proof_1`）。模块 `leanchecker -v` 重放 exit 0（37.37 s，输出 `replaying GoldbachCircleToolkit.KuznetsovKPositiveAxisDecayKit`）；示例 `leanchecker -v` 重放 exit 0（37.07 s，输出 `replaying Examples.KuznetsovKPositiveAxisDecayKitDemo`）。

**官方守卫正则扫描**（`python -B ksharp_guard_scan.py ksharp-guard-1/lean_guard.py <模块> <示例>`）。模块 23686 字节、示例 4178 字节，`FORBIDDEN_TOKEN_HITS: 0`、`CONTROL_CHARS: 0`、`INVISIBLE_CHARS: 0`，`OVERALL PASS`。本模块不使用 `set_option`。

**静态守卫**（`python -B phi_static_guard.py <四个文件>`，exit 0）。四个文件 CR 字节 0、无 BOM、非空；U+00AB 与 U+00BB 均为 0；与标识符粘连的百分号 0；禁用词 0。模块、示例与本卡片的 ASCII 双引号 0（catalog 的 46 个是 JSON 语法必需）。模块最长行 99 字符、示例 94 字符（按字符计）。模块的 `import` 只出现在第 1、2、3 行，示例的只出现在第 1 行。

**四项仓库检查**（在本分片工作树；此时卡片与 catalog 分片都已存在）。

- `python -B .github/scripts/main_guard.py` → `main-guard scanned 1901 files (lean=556, py=169, json=456, workflows=2)`，`PASS: all static security and integrity checks succeeded.`；该脚本把工作树下除 `.git/` 目录内的文件之外的全部文件计入 `files`（本工作树的 `.git` 是链接工作树的普通文件，被计入总数），并对每个 `.py` 调用 `py_compile.compile`，会在工作树内写出被 `.gitignore` 忽略的 `.pyc`，因此重复运行时的文件总数会随 `.pyc` 的存在与否变化。重基后的工作树在本轮首次运行前已有 169 个 `.pyc`（此前的检查运行写出，全部位于 15 个 `__pycache__` 目录内，`__pycache__` 之外 0 个）；作者用一次性脚本按与 `main_guard` 相同的规则实测：运行前 1901 个文件、运行后仍为 1901 个文件，排除 `.pyc` 后为 1732 个；按扩展名计 `.lean` 556、`.md` 538、`.json` 456、`.py` 169、`.pyc` 169、无扩展名 6（`.git`、`.gitattributes`、`.github/CODEOWNERS`、`.github/ci-lean-env/lean-toolchain`、`.gitignore`、`LICENSE`）、`.yml` 3、`.mjs` 2、`.cpp` 1、`.toml` 1，十项合计 1901。在最终字节上复跑本脚本时输出同一行 `main-guard scanned 1901 files (lean=556, py=169, json=456, workflows=2)` 与 `PASS: all static security and integrity checks succeeded.`，exit 0。
- `python -B scripts/check_links.py --root <工作树> --quiet` → `checked 2901 links in 538 files, broken 0`
- `python -B scripts/check_tool_catalog.py --root <工作树>` → `PASS: tool catalog is consistent (schema_version 1).`
- `python -B scripts/check_tier1_imports.py --root <工作树>` → `PASS: every Tier-1 module imports only Mathlib and GoldbachCircleToolkit.`

**未运行的检查。** `python verify.py --project <goldbach-proofs>/lean` 未运行：该脚本没有范围开关，会顺序重编本工作树的全部 488 个模块（`discover_ordered_modules` 在本工作树上实测：GoldbachCircleToolkit 275、Examples 213；基线 `3e707a9e` 上为 486 个：GoldbachCircleToolkit 274、Examples 212）。其中 Tier-1 指 `lean/GoldbachCircleToolkit/` 下的 275 个模块，`scripts/check_tier1_imports.py` 已确认它们只 import Mathlib 与 GoldbachCircleToolkit；`lean/Examples/` 下的模块不在该脚本的 Tier-1 范围内。本工作树 `lean/` 下共 493 个 `.lean` 文件，基线 `3e707a9e` 的 `lean/` 下共 491 个；这个 491 与 493 的口径不同于上文的 486 与 488：486 与 488 是 `discover_ordered_modules` 的结果，只收 `lean/GoldbachCircleToolkit/*.lean`、`lean/Examples/*.lean` 与 `lean/Examples.lean`（以模块名 `Examples` 追加），不含 `lean/TwistedPrimeSumGRH/` 的 5 个文件。本卡片只列出实际跑过的检查：隔离编译、公理打印、纯内核公理审计、常量清单、两处 `leanchecker` 重放、官方守卫正则扫描、静态守卫与四项仓库检查。完整门禁 `scripts/ci_pr_gate.py` 的裁决不在本卡片内，见本分片的 PR 正文。

## 字节绑定

| 文件 | 字节 | LF 行数 | SHA-256 |
| :--- | ---: | ---: | :--- |
| `lean/GoldbachCircleToolkit/KuznetsovKPositiveAxisDecayKit.lean` | 23686 | 484 | `8E403AFDB1716DCA5E738330469C721BD14B53CFA35AC15A1C3EE22A2855031F` |
| `lean/Examples/KuznetsovKPositiveAxisDecayKitDemo.lean` | 4178 | 87 | `248C045D4FB4007E07F205CEE41D4928692AF4220060C38AB068E2BD6A9E3B55` |
| `docs/catalog.d/KuznetsovKPositiveAxisDecayKit.json` | 2498 | 22 | `BDB834B3058E4C36A325427009E9FDC0C3B0099583A6FFCE3277C03E5AC9E9E9` |

三个文件均为新增，CR 字节 0、无 BOM；模块的 `import` 只出现在第 1、2、3 行，示例的只出现在第 1 行；catalog 的 `imports` 三条与源文件 import 顺序相同。本卡片不写自己的字节数与哈希。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
