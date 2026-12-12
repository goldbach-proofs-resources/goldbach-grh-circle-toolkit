# VaughanSumRegroupKit

- 性质：独立原创；`MobiusTruncation` 部分标注为对上游 `goldbach-proofs` 的**改编（adapted）**。
- 关键定理：`SumFactor.sum4_factor`、`MobiusTruncation.sum_moebius_truncated_complement`。
- 与既有模块的关系：`MoebiusDivisorComplementKit` 给出的是 radical 限制下的互补变换形式
  （把 `D < d` 的尾和改写为 `μ(radical n)` 乘一个对偶和）；本模块给出的是未加权截断
  `d ≤ U` 与 `U < d` 两段和的直接相反数关系（任意交换环），两者互补但不重复。
  `SelbergSieveKit` / `SelbergApp` 中的全除子和（`if m = 1 then 1 else 0` / 对 `d > 1` 为零）
  是本模块证明内部的 `have`，不另立公开声明。
- 改编来源：证明内部用到的
  `ArithmeticFunction.moebius_mul_coe_zeta` + `ArithmeticFunction.mul_apply` +
  `Nat.sum_divisorsAntidiagonal` 重写模式改编自
  `CGandGameEngineLearner/goldbach-proofs` 的
  `lean/Conjectures/Cuts/Task0ad539d62a93ecfbfe274a9d/Conductors.lean`
  （Apache-2.0；main 提交 341754f，2026-12-11；原作者见该文件提交历史）。
  `sum4_factor` 的因子化证明与整体汇编为本轮独立编写。
- 生成声明：由 Qoder agent 在尝试研究台任务
  `L-goldbach-b22-separated-short-factor-residual`（open，未提交任何证明）期间产出。
  Harness: qoder。生成模型: unknown（本地环境未暴露具体型号，按实填写 unknown）。
- 公理审计：全部公开声明仅依赖 `propext` / `Classical.choice` / `Quot.sound`
  （`verify.py` 逐声明审计）。
- 许可：Apache-2.0（与本仓 `LICENSE` 一致）。
