# KuznetsovJDecayAllRKit

[Lean 模块](../../lean/GoldbachCircleToolkit/KuznetsovJDecayAllRKit.lean) · [示例](../../lean/Examples/KuznetsovJDecayAllRKitDemo.lean) · [许可证](../../LICENSE)

本模块把上游 `KuznetsovJDecayKit` 两条 Maass `J` 衰减估计的谱参数假设从 `1 ≤ r` 放宽到全部 `0 < r`：

- `norm_besselJ_maass_difference_div_sinh_le_all_r`：`0 < r`、`0 < x` 时 `‖J_{2ir}(x) − J_{−2ir}(x)‖ / (2 sinh(πr)) ≤ e^{(x/2)²} · √(cosh(πr) / (πr · sinh(πr)))`，即上游 `BesselJ.norm_besselJ_maass_difference_div_sinh_le` 去掉 `1 ≤ r` 并把因子换成精确因子后的形式；
- `norm_maassJTransform_le_spectral_all_r`：`0 < r`、`r ≠ 0`、`0 < a`、`φ` 连续时 `‖maassJTransform r hr0 φ a b‖ ≤ (π · e^{(b/2)²} · √(cosh(πr) / (πr · sinh(πr))) / a) · ∫ x in Icc a b, ‖φ x‖`，即上游 `KuznetsovBesselTransforms.norm_maassJTransform_le_div_sqrt_spectral` 去掉 `1 ≤ r` 并把因子换成精确因子后的形式。

因子上本模块保留精确的 `√(cosh(πr)/(πr·sinh(πr)))`，上游陈述的是简化后的 `√(2/(πr))`。在 `1 ≤ r` 上两者满足 `cosh(πr)/(πr·sinh(πr)) ≤ 2/(πr)`（上游正是用 `1 ≤ s`、`s = πr` 时的 `cosh s ≤ 2 sinh s` 得到这个不等式），所以本模块的界在 `1 ≤ r` 上更强，并蕴含上游的界。`r ≠ 0` 这一项只为满足 `maassJTransform` 的定义签名（其证明参数在定义体中未被使用），不构成额外假设。

模块内另有一条 private 引理 `norm_besselJ_two_mul_imaginary_div_sinh_le_all_r`。上游 `KuznetsovJDecayKit` 有一条假设与结论都相同的 private 引理，但它是 private，无法跨模块使用，因此在本模块中以不同名字重证。

**范围说明。** 本模块不处理含 `0` 的窗口（Maass 核 `maassJKernel` 带因子 `x⁻¹`），不证 `r = 0` 处的可去值，不证任何 Kuznetsov 恒等式，也不证任何迹公式；对 K 变换不给任何估计。本模块不陈述 Deshouillers–Iwaniec 印刷页上的任何具体估计，只放宽上游既有形式化结论的假设。本 PR 同时在 `docs/research/BESSEL_KUZNETSOV_DI.md` 的 Kuznetsov 边界一节补了一段，说明这两条估计现已覆盖全部 `0 < r`，含 `0` 的窗口仍未覆盖。

仓库门禁 G4 的 JEV 近重复检查会把 `norm_besselJ_maass_difference_div_sinh_le_all_r` 判为与上游 `BesselJ.norm_besselJ_maass_difference_div_sinh_le` 相似（本机按 `scripts/ci_pr_gate.py` 的同一套扫描、规范化与 IDF，在基线 `73499f1` 上实测为 0.9176，阻断阈值 0.90）；该定理的 docstring 点名了上游定理，故记为警告而非阻断。另一条公开定理与上游 `KuznetsovBesselTransforms.norm_maassJTransform_le_div_sqrt_spectral` 的相似度实测为 0.8909。两条都不到 0.92，不触发 `REDUNDANT_MODULE_CLONE`。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。

已由独立子代理做三轮只读复核，三轮都不运行 Lean、不运行仓库脚本、不写文件。

- 第一轮针对修订前的模块、示例与 catalog 分片：三个文件的字节事实与本机实测一致；两个 Lean 文件的静态守卫干净；private 引理与上游 private 引理逐行相同（仅名字不同），第二条公开定理的证明体是上游对应证明体把 `1 ≤ r` 换成 `0 < r`、因子换成精确因子后的形式；模块对上游的其余断言逐条核对为真；示例的两条定理恰好是模块定理在 `r = 1/2` 处的实例，没有加强或削弱。结论 APPROVE WITH FIXES：1 处 MAJOR（模块 docstring 与 catalog 摘要把两个因子的强弱说反，把上游的 `√(2/(πr))` 称作更尖形式）、1 处 MINOR（`docs/research/BESSEL_KUZNETSOV_DI.md` 在本 PR 合并后会过时）、2 处 NIT。MAJOR 已改写为「本模块的界在 `1 ≤ r` 上更强并蕴含上游的界」；MINOR 已在本 PR 中补段。
- 第二轮针对修订后的模块 docstring、catalog 摘要、本卡片与 `docs/research/BESSEL_KUZNETSOV_DI.md` 的新增段落：确认强弱比较已改对，四处文本中没有残留的矛盾；新增的每条断言与上游源码相符；本卡片对第一轮发现的记录与实际一致；修订后三个文件的字节事实与本机实测一致；静态守卫仍然干净。结论 APPROVE WITH FIXES：1 处 MINOR（本卡片把「三条字节事实」归给第一轮复核，而末尾列出的字节事实是修订后才重新实测的）与 1 处 NIT（`KuznetsovJDecayKit.norm_besselJ_maass_difference_div_sinh_le` 只是门禁 G4 豁免接受的形式之一，可解析的全限定名同样被接受）。两处都已在本版改写。
- 第三轮针对本卡片：确认两轮记录与实际一致、第二轮的两处修法已到位、卡片没有把任何 Lean 运行或仓库脚本运行归给任何一轮、卡片中可核对的事实断言全部成立。结论 APPROVE WITH FIXES，4 处 NIT，均只涉及措辞精度：数值核对那一句写在第一轮条目内，易被读成第一轮所做；「第二轮不运行 Lean」不足以解释 JEV 实测值不由它复核，真正的原因是它也不运行仓库脚本；两条定理条目只说「去掉 `1 ≤ r`」而漏了因子也换掉；卡片把 docstring 里的名字缩写成了 `norm_…`，而 docstring 里写的是全名。四处都已在本版改写。

保留的两条 NIT：docstring 里的 `KuznetsovJDecayKit.norm_besselJ_maass_difference_div_sinh_le` 与 `KuznetsovJDecayKit.norm_maassJTransform_le_div_sqrt_spectral` 不是可解析的 Lean 名（门禁 G4 的豁免接受这一形式）；private 引理与上游重复（在上游该引理为 private 时无法避免）。

上述 MAJOR 改写由作者在修订后做数值核对确认：`r = 1` 时精确因子为 0.56524、简化因子为 0.79788，比值趋于 `1/√2`。

当前提交字节已通过本机核查，下列字节事实是上述修订完成后重新实测的结果：模块（SHA-256 `CD430882D9C7D6CEB826F18A00295D4A461046CF31DABE21B153C241C1601A81`，8237 字节 / 170 行）编译 0 错误 0 告警，纯内核公理审计 3 个常量全部落在 `[propext, Classical.choice, Quot.sound]` 内，`leanchecker` 重放 exit 0；示例（SHA-256 `4714446043392CA1D7799A7F05D3B11FD60DE27FFB7791F6F9E864334F4D8383`，1847 字节 / 40 行）编译 0 错误 0 告警；catalog 分片（SHA-256 `A30DFEE0E1DC1BBCA367836D754A565B93E05A96F5BBFE54059D6587A6EB0E85`，1302 字节 / 19 行）的两个 `symbols` 都是模块的公开编译常量，模块的三个编译常量中唯一不在 `symbols` 里的是那条 private 引理。
