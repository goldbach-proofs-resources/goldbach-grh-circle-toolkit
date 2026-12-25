# CenteredDifferenceFoldKit

**性质**：独立原创的纯 Mathlib 模块（非改编；由 Goldbach 研究台 `L-goldbach-rough-joint-net-lower` 的本地形式化草稿 `AuxLemmas.lean` 中与具体算术归一化无关的居中差分折叠引理整理、重命名并补充文档而来）。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**核验状态**：Lean 4.36.0 + 锁定 Mathlib（`fc4f59e`）编译通过，`exit 0`；纯内核审计只允许 `propext` / `Classical.choice` / `Quot.sound`。

[模块](../../lean/GoldbachCircleToolkit/CenteredDifferenceFoldKit.lean) · [示例](../../lean/Examples/CenteredDifferenceFoldKitDemo.lean) · [目录条目](../catalog.d/CenteredDifferenceFoldKit.json) · [许可证](../../LICENSE)

## 一、内容

对实数列 `xs` 定义中心差分算子 `step x F t = F (t + x) - F (t - x)`、其迭代折叠 `foldStep xs F`，以及单侧铰链 `Q t = (max t 0)^2` 上的折叠值 `bRaw xs = foldStep xs Q 0`。

模块证明：

* `Q_add_neg`：`Q a + Q (-a) = a^2`（单侧铰链的对称化恒等式）；
* `bRaw_two`：`x1 + x2 = 1` 时 `bRaw [x1, x2] = 4 x1 x2`；
* `bRaw_one`：`bRaw [1] = 1`；
* `Q_eq_PA` / `foldStep_Q_eq` / `bRaw_eq_half`：把单侧铰链分解为偶部 `P t = t^2` 与奇部 `A t = t * |t|` 的平均；
* `foldStep_P_zero`：长度至少 3 时纯二次项被中心差分完全消掉；
* `foldStep_A_parity_aux` / `foldStep_A_zero`：奇部折叠的奇偶性交替，偶数长度时在 `0` 处取零；
* `bRaw_even_zero`：长度偶数且至少 4 时 `bRaw xs = 0`（不依赖 `sum = 1`）；
* `bRaw_three_expand`、`bRaw_three_le_half`、`bRaw_three_gt_half`：三变量折叠的完全展开与单纯形上的两种显式形状（`2 - 4(x1^2+x2^2+x3^2)` 与 `8 x1 x2`）；
* `bRaw_two_ge_half`、`bRaw_three_ge_half`：有序单纯形上的下界 `1/2`。

这些结论是纯代数/实分析恒等式，独立于任何数论归一化，可供筛权、铰链差分与低维单纯形计算复用。

## 二、复用与去重

- `lemma_index.py dupcheck`：本模块 0 条与 `main` 已有定理得分 ≥ 0.45 的重复；
- 模块仅 `import Mathlib`，不引入仓库内其他模块，也不引入 GRH 或额外公理。

## 三、生成模型声明

由 AI agent（DeepSeek Harness 上的 deepseek-v4.1-flash 系列模型）辅助整理、重命名与形式化；人类贡献者负责审阅、本地编译与提交。
