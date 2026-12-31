# CenteredDifferenceFoldKit

**性质**：本模块整理自贡献者本人（GitHub: `qcx2024`）在研究 Goldbach 任务 `L-goldbach-rough-joint-net-lower` 时的本地形式化草稿 `AuxLemmas.lean`：原草稿中的 `bRaw` 折叠、`bRaw_even_zero`、`bRaw_two` 及奇偶分解引理由该贡献者本人（借助 AI 工具）编写并本地编译验证，属于贡献者本人的工作成果，并非改编第三方代码或他人引理；本模块从中抽取与具体算术归一化无关的纯居中差分恒等式，重新命名并补充通用文档。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**核验状态**：Lean 4.36.0 + 锁定 Mathlib（`fc4f59e`）编译通过，`exit 0`；纯内核审计只允许 `propext` / `Classical.choice` / `Quot.sound`。

[模块](../../lean/GoldbachCircleToolkit/CenteredDifferenceFoldKit.lean) · [示例](../../lean/Examples/CenteredDifferenceFoldKitDemo.lean) · [目录条目](../catalog.d/CenteredDifferenceFoldKit.json) · [许可证](../../LICENSE)

## 一、内容

对实数列 `xs` 定义中心差分算子 `centeredStep x F t = F (t + x) - F (t - x)`、其迭代折叠 `foldStep xs F`，以及单侧铰链 `hinge t = (max t 0)^2` 上的折叠值 `bRaw xs = foldStep xs hinge 0`。

模块证明：

* `hinge_add_neg`：`hinge_add_neg a`（文档别名 `hinge`）：`hinge a + hinge (-a) = a^2`（单侧铰链的对称化恒等式）；
* `bRaw_two`：对任意实数 `x1, x2`，`bRaw [x1, x2] = 4 x1 x2`；
* `bRaw_one`：`bRaw [1] = 1`；
* `hinge_eq_pureSq_add_signedSq` / `foldStep_hinge_eq` / `bRaw_eq_half`：把单侧铰链分解为偶部 `pureSq t = t^2` 与奇部 `signedSq t = t * |t|` 的平均；
* `foldStep_pureSq_zero`：长度至少 3 时纯二次项被中心差分完全消掉；
* `foldStep_signedSq_parity_aux` / `foldStep_signedSq_zero`：奇部折叠的奇偶性交替（使用 Mathlib 的 `Function.Odd` / `Function.Even`），偶数长度时在 `0` 处由 `Function.Odd.map_zero` 取零；
* `bRaw_even_zero`：长度偶数且至少 4 时 `bRaw xs = 0`（不依赖 `sum = 1`）；
* `bRaw_three_expand`、`bRaw_three_le_half`、`bRaw_three_gt_half`：三变量折叠的完全展开与单纯形上的两种显式形状（`2 - 4(x1^2+x2^2+x3^2)` 与 `8 x1 x2`）；
* `bRaw_two_ge_half`、`bRaw_three_ge_half`：有序单纯形上的下界 `1/2`。

这些结论是纯代数/实分析恒等式，独立于任何数论归一化，可供筛权、铰链差分与低维单纯形计算复用。

## 二、复用与去重

- `lemma_index.py dupcheck`：本模块 0 条与 `main` 已有定理得分 ≥ 0.45 的重复；
- 模块仅 `import Mathlib`，不引入仓库内其他模块，也不引入 GRH 或额外公理。

## 三、生成模型声明

由 AI agent（DeepSeek Harness 上的 deepseek-v4.1-flash 系列模型）辅助整理、重命名与形式化；人类贡献者负责审阅、本地编译与提交。
