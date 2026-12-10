# Goldbach 仓库跨猜想增量审查：a463e952 阶段报告

日期：2026-12-10（Asia/Shanghai）

本报告接续[08392168 阶段报告](./2026-12-10-goldbach-cross-conjecture-followup-083921.md)，审查 `CGandGameEngineLearner/goldbach-proofs` 从 `08392168f420cf88f9412d7c19bd0c7c828a5151` 到 `a463e952cff21605eeea8d1c4ffaa816952df9fb` 的增量。固定上游 `main` 快照为后者；快照时间为 2026-12-10 07:27 UTC。GitHub compare 列出 222 个新增文件，其中 29 个为顶层 Lean 入口（含 Goldbach、Erdős 与 Cuts 目录）。221 个源码文件已下载并与 Git blob SHA 校验；只有 Catalan 支持目录的 `RothTheorem.lean` 未能取得，故不声称 222 个文件全部逐一阅读。词法扫描的 221 个可读文件中未发现 `sorry`、`admit`、本地 `axiom`、`unsafe` 或 `native_decide` 字样。此扫描不等于 Lean 编译或传递公理闭包认证。

## 审查标准

“与著名猜想有关”必须指出精确命题与蕴含方向；“Goldbach 路线已获推进”还要求能追到实际被 Goldbach 终端消费、且对终端结论有实质作用的调用链。只存在于 Goldbach 命名空间、共享筛法术语或独立模块中的结果，不算已接入 Goldbach 证明。已知文献结果的形式化也不自动构成新发现。

## 与著名猜想或经典问题直接相关的新增结果

### Tao 2016：对数平均二点 Chowla——本轮最明确的跨猜想部分结果

入口 [`Tao2016LogAveragedTwoPointChowla.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Tao2016LogAveragedTwoPointChowla.lean) 的终端对任意正整数斜率 `a₁,a₂` 和非成比例的仿射形式（`a₁b₂ ≠ a₂b₁`），断言

`|Σ_{1≤n≤x} λ(a₁n+b₁) λ(a₂n+b₂) / n| ≤ ε log x`

对充分大的 `x` 成立。文件以 `(-1)^(primeFactorsList.length)` 写 Liouville 符号，因此这是归一化后对数平均的两点 Chowla 消去。它确实是通常 Chowla 猜想的一个明确平均版本，而且是 Tao 2016 的经典无条件结果形式化；它**不是**固定移位的普通无权 Chowla，也不是素数样本 `λ(p+2)` 的平均，更不是反射和 `λ(n)λ(N−n)`。源码入口调用本目录的 `tao2016_main`，没有在顶层写入 GRH/RH 前提；但这次只做了源码读取，没有验证依赖闭包、编译或文献优先权。

增量导入扫描没有发现其他新增顶层入口导入此定理。故可称其为 Chowla 猜想方向的真实组成型结果，但目前没有证据表明它已被 Goldbach 主终端消费或转化成 Goldbach 结论。

### Erdős P1100：一个值得单列的开放问题候选

新增 [`P1100.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Erdos/P1100.lean) 定义平方自由整数 `n` 的相邻因子中互素对的数量 `tauPerp n`，并令 `g(k)` 为恰有 `k` 个不同素因子的平方自由整数上该数量的上确界。其入口断言存在 `r > (1+√5)/2`，使充分大的 `k` 满足 `r^k < g(k)`。这不是 Goldbach 命题，而是对 Erdős 题目 P1100 指数增长率的直接下界主张；该文件称证明由有限进位/组合构造组装，源码只导入 Mathlib。由于本次没有取得题目原始文本做独立对照，也没有编译/检查完整内核证明，当前应记为“可能有实质进展、待独立复核”，不能仅据入库文件宣告已解决 P1100。没有发现它被 Goldbach 入口调用。

### Adleman–Heath-Brown：费马大定理第一情形的经典无限素数结果

[`AdlemanHeathBrown1985FltFirstCaseInfinitelyManyPrimes.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/AdlemanHeathBrown1985FltFirstCaseInfinitelyManyPrimes.lean) 断言任意大的范围内存在奇素数 `p`，使 `p ∤ xyz` 时 `x^p+y^p ≠ z^p`。这是费马大定理第一情形的经典“对无穷多个指数成立”部分结果，不是费马大定理整体的新证明；入口复用 Germain/Wendt 型论证，并导入 Kc 素数因子工具。消费者扫描没有发现 Goldbach 终端调用它。

### 时间久已知的著名结果形式化

- [`Tijdeman1976CatalanEquationFinitelyManySolutions.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Tijdeman1976CatalanEquationFinitelyManySolutions.lean) 给出指数至少为 2 的正整数幂差等于 1 的解集有限。这是 Catalan 方程方向的经典有限性结论；该入口本身没有证明经典唯一解刻画，且本轮缺少一个关键支持文件，不能据此宣称全链已核验。
- [`Mahler1933SUnitEquationFiniteness.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Mahler1933SUnitEquationFiniteness.lean) 对固定有限素数集 `S`，断言 `a+b=c` 且 `abc` 的所有素因子属于 `S` 的互素正整数解有限，是 S-unit 方程经典定理形式。
- [`SkolemMahlerLech1953LinearRecurrenceZeroSet.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/SkolemMahlerLech1953LinearRecurrenceZeroSet.lean) 给出整数线性递推零点集为有限集与一个最终周期集之并，是 Skolem–Mahler–Lech 定理的经典形式。
- [`Khinchin1924MetricDiophantineApproximation.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Khinchin1924MetricDiophantineApproximation.lean) 给出逼近函数和发散条件下几乎所有实数有无穷多有理逼近的度量定理，是 Khintchine 定理形式化。
- [`HalesJewett1963CombinatorialLines.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/HalesJewett1963CombinatorialLines.lean)、Chevalley–Warning、Alon 组合零点定理、Kneser、Erdős–Heilbronn、Beck、Guth–Katz、Rudnev–Stevens 等入口分别陈述经典组合、加法、几何或 sum-product 结果。它们具有独立数学价值，但仅凭形式化或模块位置不能称为新的猜想突破。Guth–Katz 入口的证明适配器沿 Borsuk–Ulam 路线构造 Erdős distinct distances 下界；本轮没有独立复核其底层几何闭包。
- [`Selberg1942PositiveProportionZerosCriticalLine.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Selberg1942PositiveProportionZerosCriticalLine.lean) 与 [`Levinson1974OneThirdZetaZerosCriticalLine.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Levinson1974OneThirdZetaZerosCriticalLine.lean) 均通过 Conrey 1989 的 2/5 结果推出更弱的经典零点比例下界；它们不是 RH 的证明。

## Goldbach/孪生素数路线中的相关工具与候选

- [`AlpogeLiuChenTwinLocalSelbergDenominatorFloor.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/AlpogeLiuChenTwinLocalSelbergDenominatorFloor.lean) 给出孪生素数筛局部 Selberg 分母的下界 `(log D)^2/10`。这是筛法组件，不是孪生素数无穷性；增量内没有发现调用它的顶层新定理。
- [`Fouvry1984ShiftedPrimeLargestPrimeFactorTwoThirds.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Fouvry1984ShiftedPrimeLargestPrimeFactorTwoThirds.lean) 声称有正比例量级的素数 `p≤X` 使 `p−1` 有大于 `p^θ` 的素因子，其中 `θ>2/3`。这是与原根/Artin 型问题共享的 shifted-prime 因子分布输入，但不是 Artin 猜想结果；实现显式消费 `grh_primes_ap` 和 `prop118_shift_proof`，应标为 GRH 条件化路线，不写成无条件突破。
- [`Green2024SarkozyShiftedPrimesPowerSaving.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/Green2024SarkozyShiftedPrimesPowerSaving.lean) 给出避开所有素数减一差值的集合幂次节省上界 `|A|≤C N^(1−c)`，是 Sárközy 型差集问题的实质性密度结论。其入口由 `GreenPrimeAssembly.shifted_prime` 收口；本轮没有完成底层假设闭包、构造审计或文献比对，因此先记为“强候选，待独立认证”。它控制的是差集集合，不直接给孪生素数或 Goldbach 表示，且没有新增 Goldbach 终端消费它。
- [`PrimeProductRectangleEnergy.lean`](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/a463e952cff21605eeea8d1c4ffaa816952df9fb/lean/Conjectures/Goldbach/PrimeProductRectangleEnergy.lean) 对两个分离素数区间中各含 `M` 个素数的集合，给出乘积集的加法能量上界。它是本批里值得优先跟踪的 Goldbach 侧分析候选，但单独不蕴含二元 Goldbach；无新增顶层消费者，依赖证明链尚未独立审计。
- Knapowski–Turán 模 4 素数偏差模块声称两种偏差都无限次出现，这是经典 Chebyshev 偏差结论，不是孪生素数或 Goldbach 命题。

## 阶段判断

1. 本增量最明确的新“交叉猜想”关系是 Tao 的对数平均二点 Chowla 结果；其数学结论确为 Chowla 猜想的平均版本，但它是经典已知结果的形式化，且没有进入 Goldbach 主证明调用链。
2. Erdős P1100 与 Green 2024 Sárközy 型差集上界是值得优先核对的可能新贡献；目前缺少独立源码全链、定理环境与文献新颖性认证，不宜宣传为已确认成果。
3. Adleman–Heath-Brown 对 FLT 第一情形的无限素数结果、Mahler、Tijdeman、Skolem–Mahler–Lech、Khintchine、Hales–Jewett、素数偏差、几何与加法结果主要属于经典已知结果形式化。它们和 Goldbach 仓库同处一处不代表 Goldbach 已获推进。
4. 新增导入扫描未显示上述新增入口彼此被 Goldbach 终端消费。与 Goldbach 主链直接相关的筛分母及 Fouvry shifted-prime 输入，分别只是组件与 GRH 条件工具；PrimeProductRectangleEnergy 是可继续验证的路线候选，尚无终端蕴含。
5. 因而截至 `a463e952`，没有根据这些新增内容宣布强/弱 Goldbach、孪生素数、通常 Chowla 或 RH 获得新证明的依据。报告确认的是命题边界和源码结构，不是上游全仓 Lean 内核/传递公理审核，也不是优先权审查。

## 覆盖与限制

固定 compare 增量 222 个文件，顶层 Lean 入口 29 个；221/222 文件通过 Git blob 哈希核验，缺少 `Tijdeman.../RothTheorem.lean`。已逐项读取本报告涉及的顶层终端陈述和直接证明收口，并对可读增量做 import 与禁用词词法扫描；未完成全量逐行证明审阅、Lean/Lake 构建、`#print axioms` 递归闭包或文献优先权核查。自动消费者扫描只涵盖这个增量，不代表对所有历史模块的全仓证明图做了重新构建。
