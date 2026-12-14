# KuznetsovKDecayKit

[Lean 模块](../../lean/GoldbachCircleToolkit/KuznetsovKDecayKit.lean) · [示例](../../lean/Examples/KuznetsovKDecayKitDemo.lean) · [许可证](../../LICENSE)

本模块把 `BesselKImaginaryOrderSharpDecayKit` 的核界与 `KuznetsovBesselTransformsKit` 的变换定义结合起来，对该文件定义的窗口化连续谱 K 变换 `maassKTransform` 证明一个显式的谱参数衰减界：对 `0 < a` 与 `3 * b ≤ 2 * |r|`，

`‖maassKTransform r φ a b‖ ≤ (2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) * (24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|))) * ∫ x in Icc a b, ‖φ x‖ / x`。

公开定理是 `norm_maassKTransform_le_of_three_mul`（`:91`）。模块共 2 个声明：1 个私有定理 `cosh_mul_exp_neg_abs`（`:54`）与 1 个公开定理。示例 `lean/Examples/KuznetsovKDecayKitDemo.lean` 把公开定理具体化为一条 `…Demo` 定理。catalog 分片 `docs/catalog.d/KuznetsovKDecayKit.json` 的 `symbols` 只列这一条公开定理的全限定名。

**式号来源。** 作者读过 p.228 的扫描图（本机 `verify-poisson/pdf/pdf10_x4.png`，页眉 `228`）：该页在 `where the Bessel transforms are defined by` 之后依次给出 (1.21) `∫₀^∞ J_l(y) φ(y) dy/y`、(1.22) `(π / sh π r) ∫₀^∞ ((J_{2ir}(x) − J_{−2ir}(x)) / (2 i)) φ(x) dx/x`、(1.23) `(4 / π) ch π r ∫₀^∞ K_{2ir}(x) φ(x) dx/x`（`ch` 与 `sh` 即 `cosh` 与 `sinh`），三个左端分别是带波浪号、尖帽与抑扬符的 φ 在 `l` 与 `r` 处的值。上游 `KuznetsovBesselTransformsKit.lean:47` 与 `:63-64` 把 `maassKTransform` 与 `maassKPositiveAxisTransform` 标为 (1.23)，与扫描图一致：前置因子 `4 / π · cosh (π r)` 与测度 `dx / x` 逐项相同，差别只在积分区间（上游另有窗口形式 `Icc a b`，印刷式的积分区间是正半轴）。本模块证的是窗口形式。

**上游事实。** `KuznetsovBesselTransformsKit` 定义 `besselKKernel r φ x = (BesselK.imaginaryOrderValue (2 * r) x : ℂ) * φ x * ((x⁻¹ : ℝ) : ℂ)`（`:28-29`）与 `maassKTransform r φ a b = (4 / Real.pi * Real.cosh (Real.pi * r) : ℝ) • ∫ x in Icc a b, besselKKernel r φ x`（`:48-50`），并证明核与变换关于谱参数是偶的（`besselKKernel_neg` `:121`、`maassKTransform_neg` `:129`、`maassKPositiveAxisTransform_neg` `:136`）以及核在正紧窗口上的可积性（`besselKKernel_integrableOn` `:204`、`besselKKernel_integrable_of_compact_support` `:258`）。上游 `docs/research/BESSEL_KUZNETSOV_DI.md:39-46` 记录该文件只定义了三个变换并证明了整轴可积性与正紧窗口上的局部可积性，并写明 `The removable value at r=0 and either Kuznetsov identity remain unproved`；同一文件 `:46-65` 记录已证的是 J 侧变换的谱参数衰减（`KuznetsovJDecayKit` 与 `KuznetsovJDecayAllRKit`），K 侧变换估计未列。本模块依赖的 `BesselKImaginaryOrderSharpDecayKit` 已在 `main`（PR #536，squash 提交 `df0e4ad`）。作者在 `c532595a4c4ae9d4e9d861f3fce5d474b80c60b2` 的 `lean/` 全目录上用 `git grep` 实测：`KuznetsovKDecayKit`、`norm_maassKTransform`、`cosh_mul_exp_neg_abs`、`KuznetsovKDecayKitDemo` 四个名字均 0 命中；`maassKTransform`、`maassKPositiveAxisTransform` 与 `besselKKernel` 只出现在 `KuznetsovBesselTransformsKit.lean`（定义、偶性与两条可积性引理）与 `lean/Examples/BesselKuznetsovDIDemo.lean`（只调用两条可积性引理），`norm_maassK` 与 `maassKTransform_le` 一类界名 0 命中，即本模块给出的是仓库中第一个 K 侧变换的界。上一基线 `2181301e4b3c30450e15d5a26d50f966ed8f4cb9` 上的同名实测结果相同。

**为什么需要尖锐核界。** `maassKTransform` 的前置因子是 `4 / π · cosh (π r)`，而 `BesselKImaginaryOrderSharpDecayKit` 的 `τ = 2 * r` 形式给出的核界带因子 `Real.exp (-|r| * Real.pi)`。私有引理 `cosh_mul_exp_neg_abs`（`:54`）证明

`Real.cosh (Real.pi * r) * Real.exp (-|r| * Real.pi) = (1 + Real.exp (-2 * |r| * Real.pi)) / 2`，

两者相乘后指数因子恰好抵消，只剩 `|r| ^ (-1/2)` 与 `|r| ^ (-1)` 的多项式衰减。上一分片 `BesselKImaginaryOrderDecayKit`（PR #531）的 `Real.exp (-τ * a) * value 0 (x * Real.cos a)` 形式给不出这一点：它要求 `0 < a < π/2`，而与 `cosh (π r)` 相乘要有净衰减需要 `2 a > π`。

**证明路线。** 记 `C = 4 / Real.pi * Real.cosh (Real.pi * r)`、`P = 24 / Real.sqrt (2 * |r|) + 15 / (2 * |r|)`、`K = 2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi)) * P`。把 `maassKTransform` 展开后用 `integral_smul` 与 `integral_const_mul` 把常数搬进积分，得到 `‖∫ x in Icc a b, C • besselKKernel r φ x‖ ≤ ∫ x in Icc a b, K * (‖φ x‖ / x)`，这一步用 `norm_integral_le_of_norm_le`，其可积性前提由 `‖φ x‖ / x` 在 `Icc a b` 上连续（`0 < a` 保证分母不为零）给出。逐点把 `besselKKernel` 展开为 `(imaginaryOrderValue (2 * r) x : ℂ) * φ x * ((x⁻¹ : ℝ) : ℂ)`，用 `norm_smul`、`Complex.norm_real` 与 `Real.norm_of_nonneg` 得到 `‖C • besselKKernel r φ x‖ = C * |imaginaryOrderValue (2 * r) x| * ‖φ x‖ / x`；由 `x ≤ b` 与 `3 * b ≤ 2 * |r|` 推出 `3 * x ≤ 2 * |r|`，于是可调用 `BesselKSharp.abs_imaginaryOrderValue_two_mul_le_exp_neg_abs_pi_half`（`BesselKImaginaryOrderSharpDecayKit.lean:889`，由同文件 `:873` 的 `|τ|` 形式取 `τ = 2 * r` 得到）得 `|imaginaryOrderValue (2 * r) x| ≤ Real.exp (-|r| * Real.pi) * P`；最后用 `cosh_mul_exp_neg_abs` 把 `C * Real.exp (-|r| * Real.pi)` 化成 `2 / Real.pi * (1 + Real.exp (-2 * |r| * Real.pi))`。

**范围说明。** 本模块不证 Kuznetsov 迹公式，不证 `r = 0` 处的可去值，不证任一条 Kuznetsov 恒等式，不涉及 Deshouillers–Iwaniec 的任何估计（包括 (1.25)、(1.26)、(1.27) 与 Proposition 3），也不涉及混合大筛的任何一步。窗口是正紧区间，不与 `0` 相交；`maassKPositiveAxisTransform` 未覆盖。常数 `24` 与 `15` 不是最优的。条件 `3 * b ≤ 2 * |r|` 对固定窗口 `[a, b]` 只在 `|r| ≥ 3 * b / 2` 时成立；`r = 0` 时该条件迫使 `b ≤ 0 < a`，窗口为空，两边都为零。本模块不声称这个界是任何具体应用所需要的精确形式。

**数值旁证**（`python -B kkdecay_numeric.py`，纯 Python + mpmath `dps = 50`，不依赖 Lean）。对 `r ∈ {1.5, 2, 3, 5, 8, 12, 20, 40, -1.5, -3, -8, -20}`（12 个值，其中 4 个为负）、窗口比例 `b / (2|r|/3) ∈ {0.05, 0.2, 0.4, 0.6, 0.8, 1}`、`a / b ∈ {0.1, 0.5, 0.9}`、四个实测试函数 `1`、`x`、`sin x`、`x ^ 2`，共 12 × 6 × 3 × 4 = 864 个点，严格违反 0 个；最大比值 `lhs / rhs = 0.0828944636357`（`r = 5.0`、`a = 0.15`、`b = 1/6`、`φ = 1`；脚本对全部 864 行取最大）。恒等式 `cosh (π r) exp (-|r| π) = (1 + exp (-2 |r| π)) / 2` 在 8 个抽查点 `r ∈ {0.5, 1, 2, 5, 13, -0.5, -2, -7}` 上的最大数值误差为 `1.33638e-51`。该旁证只核对陈述的方向与非空性，不是证明。

## 验证

以下全部为作者在本机实跑，基线为 `c532595a4c4ae9d4e9d861f3fce5d474b80c60b2`（作者写本节时 `main` 的 tip），工作树为含本分片 4 个文件的 `upstream-kkdecay`。同一批检查在上一工作基线 `7a76e84838d4a6e83953c81f4c3b44a8a38d438a`（`feat/bessel-k-sharp-decay` 分支上的合并提交，不是 `c532595` 的祖先）上也跑过并全部通过；两个基线的依赖闭包逐文件字节相同（`git diff --name-status 7a76e848 c532595 -- lean docs` 只给出 24 个 `A`，即 PR #535、#537、#511 的新增文件）。

**隔离编译**（`python -B kkdecay_build.py kkdecay-olean-2 all`，一次性脚本，不在仓库内；每个模块执行 `lean --json -R <lean 根> -o <olean>`）。10 个模块按拓扑序：`BesselJAnalysisKit` 22.6 s、`ModifiedBesselKKit` 59.9 s、`BesselKDerivativesKit` 13.2 s、`BesselKOdeKit` 17.9 s、`BesselKImaginaryOrderKit` 19.0 s、`KuznetsovBesselTransformsKit` 16.6 s（1 条 info，来自上游模块）、`OscillatoryIntegralSmoothingKit` 28.5 s、`BesselKImaginaryOrderSharpDecayKit` 20.5 s、`KuznetsovKDecayKit` 15.2 s、`KuznetsovKDecayKitDemo` 12.4 s；全部 exit 0、0 错误 0 告警，`BUILD_DONE stage=all total=225.9s modules=10 nonclean=0`（逐项耗时为四舍五入后的秒数，逐项之和为 225.8 s）。本轮机器内存紧张，同一模块的耗时明显高于上一轮。

**纯内核公理审计与 `leanchecker` 重放**（`python -B kkdecay_audit.py kkdecay-audit-2 kkdecay-olean-2` 与 `python -B kkdecay_leanchecker_demo.py kkdecay-olean-2`，一次性脚本，不在仓库内；前者用 `trustLevel := 0`、`loadExts := false` 收集常量与公理，后者调用 `leanchecker -v`）。`AUDIT exit=0`（66.08 s）、`PURE_KERNEL_VERIFIED_CONSTS=2`；两个常量是 `_private.GoldbachCircleToolkit.KuznetsovKDecayKit.0.GoldbachCircleToolkit.KuznetsovBesselTransforms.cosh_mul_exp_neg_abs` 与 `GoldbachCircleToolkit.KuznetsovBesselTransforms.norm_maassKTransform_le_of_three_mul`；公开定理的公理列表为 `[propext, Classical.choice, Quot.sound]`。模块 `leanchecker -v` 重放 exit 0（36.25 s，输出 `replaying GoldbachCircleToolkit.KuznetsovKDecayKit`）；示例 `leanchecker -v` 重放 exit 0（36.07 s，输出 `replaying Examples.KuznetsovKDecayKitDemo`）。

**交付片段与上游 `local_check_proof`**（`python -B scripts/to_delivery_fragment.py --module KuznetsovKDecayKit --out kkdecay-fragment-2`）。`[OK]   KuznetsovKDecayKit.lean (147 lines)`、`Summary: 1/1 passed`、退出码 0，片段 7154 字节；用取回的官方 `goldbach_cli/lean_guard.py` 对片段调用 `local_check_proof`（`imports` 取空）→ `LOCAL_CHECK_PROOF: ACCEPTED`、`OVERALL PASS`。对模块原文与示例原文直接调用同一函数会被拒，因为该守卫针对去掉本地 import 的交付片段。

**官方守卫正则扫描**（`python -B ksharp_guard_scan.py ksharp-guard-1/lean_guard.py <模块> <示例>`）。模块 7261 字节、示例 1432 字节，`FORBIDDEN_TOKEN_HITS: 0`、`CONTROL_CHARS: 0`、`INVISIBLE_CHARS: 0`，`OVERALL PASS`。

**静态守卫**（`python -B phi_static_guard.py <四个文件>`，exit 0）。四个文件 CR 字节 0、无 BOM、非空；U+00AB 与 U+00BB 均为 0；与标识符粘连的百分号 0；禁用词 0。模块与示例的 ASCII 双引号 0（catalog 的 40 个是 JSON 语法必需）。模块最长行 93、示例 85。模块 `import` 只出现在第 1、2 行，示例只在第 1 行。

**四项仓库检查**（在本分片工作树）。

- `python -B .github/scripts/main_guard.py` → `main-guard scanned 1843 files (lean=528, py=169, json=442, workflows=2)`，`PASS: all static security and integrity checks succeeded.`
- `python -B scripts/check_links.py --root <工作树> --quiet` → `checked 2862 links in 522 files, broken 0`
- `python -B scripts/check_tool_catalog.py --root <工作树>` → `PASS: tool catalog is consistent (schema_version 1).`
- `python -B scripts/check_tier1_imports.py --root <工作树>` → `PASS: every Tier-1 module imports only Mathlib and GoldbachCircleToolkit.`

**未运行的检查。** `python verify.py --project <goldbach-proofs>/lean` 未运行：该脚本没有范围开关，会顺序重编约 425 个 Tier-1 文件。与它等价的核查已由上面的隔离编译、纯内核公理审计、两处 `leanchecker` 重放与交付片段加官方 `local_check_proof` 覆盖。门禁裁决不在本卡片内，见本分片的 PR 正文。

## 字节绑定

| 文件 | 字节 | LF 行数 | SHA-256 |
| :--- | ---: | ---: | :--- |
| `lean/GoldbachCircleToolkit/KuznetsovKDecayKit.lean` | 7261 | 148 | `CD64D90017070CE9A89BC3AAABE03D9C522D93932FD1C64C085C03A9A99BCC49` |
| `lean/Examples/KuznetsovKDecayKitDemo.lean` | 1432 | 30 | `7357213912FF70978BDD247256EE3E88D5E056F0303E6E494206550B82370DEF` |
| `docs/catalog.d/KuznetsovKDecayKit.json` | 2551 | 19 | `A5BE92E8A4EEE6B93B716AD3DC9AAFF148AE32887E5DF5AE9556ED9DFB985797` |

三个文件均为新增，CR 字节 0、无 BOM；模块 `import` 只出现在第 1、2 行，示例只在第 1 行；catalog 的 `imports` 两条与源文件 import 顺序逐项相同。本卡片不写自己的字节数与哈希。
