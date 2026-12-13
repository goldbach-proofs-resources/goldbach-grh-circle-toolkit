# DIZeroFrequencyKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIZeroFrequencyKit.lean) · [示例](../../lean/Examples/DIZeroFrequencyKitDemo.lean) · [许可证](../../LICENSE)

本模块给出零频尖点 Kloosterman 和的算术脚手架与修正界。对 `P : CuspParameters` 与 `A : AlphaSelector P`，主定理 `norm_cuspKloostermanSum_zero_le` 证明

`‖cuspKloostermanSum P A 0 n‖ ≤ 2 ^ P.gcdWQ.primeFactors.card * ((n.gcd P.modulusC : ℕ) : ℝ)`，

即零频 Kloosterman 和的模被 `2^ω(gcd(w,q/w)) · gcd(n,c)` 控制，其中 `c` 是 `P.modulusC`。证明路线是 p-局部可容许集 `pAdmSet`、模 `p^j` 到 `p^k` 的提升识别、带因子 2 的局部界（奇素数与 `p = 2` 分开处理），最后对 `c` 的素因子做 CRT 组装（`prod_localFactor`、`admRange`、`deltaSet_eq_admRange`）。

**范围说明。** 这是本仓库自行给出的修正界，不是 Deshouillers–Iwaniec p.257 的印刷行；本模块不证明印刷那一行，也不声称与它一致。本模块不含 `sorry`、`admit`、自定义 `axiom`，也未使用 `native_decide`。

**复核状态。** 生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。独立子代理复核结论为 PASS_WITH_FINDINGS，无 BLOCKER，2 条 MAJOR 与 7 条 MINOR 已逐条处置或登记；该次复核覆盖的是修订前分片。其后两处只改注释、行数中性的修订（净增 18 字节，行数不变，去注释后的代码逐字节相同）已另行送独立子代理窄范围复核，结论 PASS_WITH_FINDINGS（0 BLOCKER / 0 MAJOR / 1 MINOR）。该 MINOR 为信息性：模块 docstring 中「blueprint steps 7--11」的交叉引用与本模块自身约定一致，但未穷尽（step 6 与 step 6b 亦为局部界小节），按本模块不新增 docstring 行的约定未改。该次窄范围复核未运行任何 Lean 工具链命令。人工复核尚未进行。
