# DIWeilBranchKit

[Lean 模块](../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) · [示例](../../lean/Examples/DIWeilBranchKitDemo.lean) · [许可证](../../LICENSE)

本模块补 [Deshouillers–Iwaniec (2.18)](https://eudml.org/doc/142975)（印刷页 243，PDF 第 25 页）局部 Weil 界中缺失的分支。记 `d = p^k ∣ P.modulusC = lcm(modulusOne, modulusTwo)`，`modulusOne = γ·(q/w)`，`modulusTwo = γ'·w`，`gcdWQ = gcd(w, q/w)`。

**范围说明。** 本模块只证明下列内容：

* 分支 1（`p^k ∣ modulusOne` 且 `p ∤ w`）与分支 2（`p^k ∣ modulusTwo` 且 `p ∤ modulusOne`）在 `k = 1` 且 `p ≤ 7` 时的局部 prime-power Weil 界；
* 分支 3（`p^k ∣ m` 且 `p^k ∣ n`，即最大公共频率因子）在**任意**模数 `d` 下的界 `φ(d) ≤ d·τ(d)`。

本模块**不**证明 DI (2.18)，也**不**证明 (1.25) 边界。`p ≥ 11`、`k ≥ 2`、混合分支（`p ∣ w` 且 `p^k ∤ gcdWQ`）以及素数模数下的经典 Weil 界 `‖S(m,n;p)‖ ≤ 2√p` 仍未解决。素数模数基例由仓库已有的 Kloosterman 1926 四次矩界 `‖S(m,n;p)‖⁴ ≤ 2p³` 在 `p ≤ 7` 时推出。

模块局部重声明了 `cuspWeilMajorantLocal`，其定义与上游 `DICuspKloosterman.cuspWeilMajorant`（PR #380）逐字相同。原因是编译所用的 `.olean` 集合停留在 `dab3ba9`（PR #371），`cuspWeilMajorant` 不可导入（已通过编译验证，而非仅凭阅读源码）。待 `.olean` 集合重建到 PR #380 之后，应删除该局部定义并改用 `cuspWeilMajorant`，各定理陈述无需改动即可接入 `norm_cuspKloostermanSum_le_of_primePowerWeilBounds`。

生成工具为 MiniMax Code（MCode），模型为 MiniMax-M4。人工复核尚未进行，待上游审阅。
