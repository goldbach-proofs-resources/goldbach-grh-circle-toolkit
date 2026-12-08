# DIWeilBranchKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) · [示例](../../lean/Examples/DIWeilBranchKitDemo.lean) · [许可证](../../LICENSE)

本模块补 [Deshouillers–Iwaniec (2.18)](https://eudml.org/doc/142975)（印刷页 243，PDF 第 25 页）局部 Weil 界中缺失的分支。记 `d = p^k ∣ P.modulusC = lcm(modulusOne, modulusTwo)`，`modulusOne = γ·(q/w)`，`modulusTwo = γ'·w`，`gcdWQ = gcd(w, q/w)`。

**范围说明。** 本模块只证明下列内容：

* 分支 1（`p^k ∣ modulusOne` 且 `p ∤ w`）与分支 2（`p^k ∣ modulusTwo` 且 `p ∤ modulusOne`）在 `k = 1` 且 `p ≤ 7` 时的局部 prime-power Weil 界；
* 分支 3（`p^k ∣ m` 且 `p^k ∣ n`，即最大公共频率因子）在**任意**模数 `d` 下的界 `φ(d) ≤ d·τ(d)`。

本模块**不**证明 DI (2.18)，也**不**证明 (1.25) 边界。`p ≥ 11`、`k ≥ 2` 以及混合分支（`p ∣ w` 且 `p^k ∤ gcdWQ`）仍未解决。素数模数下的经典 Weil 界 `‖S(m,n;p)‖ ≤ 2√p` 只在 `p ≤ 7` 时由仓库已有的 Kloosterman 1926 四次矩界 `‖S(m,n;p)‖⁴ ≤ 2p³` 推出（`2p³ ≤ 16p² ⟺ p ≤ 8`），`p ≥ 11` 仍未解决。

本模块直接使用上游 `DICuspKloosterman.cuspWeilMajorant`（PR #380），不再局部重声明该公式。各分支定理的陈述因此与 `norm_cuspKloostermanSum_le_of_primePowerWeilBounds` 的 `hprime` 形状在 `k = 1`（`p ^ 1 = p`）处逐字一致。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
