# Attribution Shard: `QuantitativeLogDerivPartialFractionKit`

- **来源与模型声明**: 本分片包含 `lean/GoldbachCircleToolkit/QuantitativeLogDerivPartialFractionKit.lean`
  （281 行）、其示例文件 `lean/Examples/QuantitativeLogDerivPartialFractionKitDemo.lean`、目录条目
  `docs/catalog.d/QuantitativeLogDerivPartialFractionKit.json`，以及本声明。模块以 Apache-2.0 发布，
  依赖 Mathlib 与本仓两个模块（`lean/GoldbachCircleToolkit/QuantitativeLogDerivPartialFractionKit.lean:3-5`
  的 `import Mathlib`、`import GoldbachCircleToolkit.DivisorMultiplicityFactorKit`、
  `import GoldbachCircleToolkit.ZeroFreeLogDerivBoundKit`），没有其它工程依赖。
  生成模型：deepseek-v4.1-flash（编排：DeepSeek Harness；执行：子 agent）。
  独立作者署名 @Dr-HeartBeat；提交者对内容负责。验证范围为本地两次独立编译、逐条
  `#print axioms` 审计（标准公理 `[propext, Classical.choice, Quot.sound]`）与仓库本地门。
- **与 Kit A 的关系**: 本 kit 消费 Kit A 的 `norm_logDeriv_le_of_zeroFree`
  （`lean/GoldbachCircleToolkit/ZeroFreeLogDerivBoundKit.lean:117`），调用点在
  `lean/GoldbachCircleToolkit/QuantitativeLogDerivPartialFractionKit.lean:225`：本 kit 把因子分解给出的
  余因子 `g`、它的无零点性与它的上界 `M` 交给 Kit A，取回
  `‖logDeriv g z‖ ≤ 2736 * Real.log (M / ‖g 0‖)`。Kit A 的 `exists_log_on_closedBall`
  （`ZeroFreeLogDerivBoundKit.lean:62`，紧集加厚 `Metric.thickening` 后取解析对数）因此不被重证；
  本 kit 也不再使用 Kit A 的数值封装 `norm_logDeriv_le_of_zeroFree_log_bound`
  （`ZeroFreeLogDerivBoundKit.lean:157`），而是在
  `QuantitativeLogDerivPartialFractionKit.lean:200-219` 自行把 `Real.log (M / ‖g 0‖)` 压到
  `29 * Real.log B`，这样 `2736` 与 `29` 两个因子在本文件里都可见。除了这条定理，本 kit 只从
  邻居模块取用 `exists_divisorPoly_factor` 与 `jensen_diskDivisor_bound`，不复制它们的证明。
- **与 `AnalyticDiskDivisorLogDerivKit.lean` 的最近邻差异**: 逐条对照
  `lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean`：
  (1) 定性版 `logDeriv_partial_fraction_disk`（同文件 `:353`）只断言存在解析余项
  `h`，系数是 `(1 : ℂ)`、假设每个零点单重（`hderiv_ne`），没有任何数值界；本 kit 的
  `logDeriv_partial_fraction_unit_quantitative`
  （`lean/GoldbachCircleToolkit/QuantitativeLogDerivPartialFractionKit.lean:62`）给出显式常数
  `79344 * Real.log B`、系数是重数 `(analyticOrderNatAt f ρ : ℂ)`，并且零点集是
  `{ρ ∈ closedBall 0 (22/25) | f ρ = 0}` 的精确刻画而不是假设。
  (2) 同文件 `:321` 的 `logDeriv_mul_exists_analytic_remainder` 把余项写成抽象的
  `logDeriv g`，但 `g` 的无零点性不在它的结论里；本 kit 由因子分解加上 `f 0 = 1` 自行推出
  `g` 在 `closedBall 0 (22/25)` 上无零点（`QuantitativeLogDerivPartialFractionKit.lean:87-97`），
  这是把 `logDeriv_exp_disk_bound` 接到 `g` 上的前提。
  (3) 同文件 `:520` 的 `logDeriv_exp_disk_bound` 需要一个已知的对数 `L` 与 `‖g‖ ≤ M`，
  本 kit 不重证它，而是在 `QuantitativeLogDerivPartialFractionKit.lean:225` 处经 Kit A 的
  `norm_logDeriv_le_of_zeroFree` 间接使用同一个 Borel–Carathéodory 系数
  `4 * (R + r) / (R - r) ^ 2`（`AnalyticDiskDivisorLogDerivKit.lean:470`）。
  (4) 同文件 `:229` 的 `jensen_diskDivisor_bound` 只给总重数与 `Real.log (M / ‖f c‖)` 的关系，
  不涉及 `g` 的球面界；本 kit 在 `QuantitativeLogDerivPartialFractionKit.lean:107` 调用它，
  再用三角不等式把 `‖g‖` 在 `sphere 0 (24/25)` 上界成 `B * (25 / 2) ^ S`，这是本 kit 新写的代数段。
  (5) 同文件 `:27` 的 `divisorPoly` 被直接复用（`QuantitativeLogDerivPartialFractionKit.lean:107`
  与 `:246`），本 kit 没有重新定义零点多项式。
  (6) 适用域不同：`AnalyticDiskDivisorLogDerivKit.lean` 的定理对任意圆心与半径成立但不含常数，
  本 kit 固定在单位圆盘、半径 `22/25`、`24/25`、`83/100` 三档并给出可比较的数值。
- **常数对比**: 上游手证族的常数是 `130200`（施工图
  `J:\goldbach\notes\work\lf-partial-frac-plan.md:42` 的 `representative_statement` 逐字如此），
  本 kit 的主定理取 `79344`，即上游常数被压紧到 `79344 / 130200 = 0.60940`，等价地
  `130200 / 79344 = 1.64097…`，约 `1.641×`。比值这样得到：上游写作
  `130200 = 4200 × 31`，本 kit 写作 `79344 = 2736 × 29`；`4200 / 2736 = 1.53509`（`2736` 是
  半径 `22/25` 与 `83/100` 处 Borel–Carathéodory 系数
  `4 * (22/25 + 83/100) / (22/25 - 83/100) ^ 2` 的精确值，而 `4200` 是同一系数在更靠外的
  半径 `87/100` 附近的保守取整），`31 / 29 = 1.06897`，两者相乘 `1.53509 × 1.06897 = 1.64097`。
  指数 `29` 的来源是 `Real.log 11 ≤ 28 * Real.log (12 / 11)`（等价于 `11 ^ 29 ≤ 12 ^ 28`），
  它把 `M / ‖g 0‖ ≤ B * 11 ^ S` 与 Jensen 的 `S * Real.log (12 / 11) ≤ Real.log B` 合起来，
  多出一个 `Real.log B`，于是 `2736 * (28 + 1) = 79344`。真实极值是
  `Real.log 12 / Real.log (12 / 11) = 28.5584108…`，本 kit 取整数 `29`，因此 `1.641×` 中的
  `31/29` 部分还留有 `0.44` 的整数余量；这一取舍是有意的，见“已知代价”。
  上游同形常数另有 `logDeriv_partial_fraction_unit`
  （`QuantitativeLogDerivPartialFractionKit.lean:264`）以 `130200` 重新陈述同一结论，
  便于与手证族逐字对齐，它不携带新的数学内容。
- **已知代价**: (a) 假设 `2 ≤ B`（`QuantitativeLogDerivPartialFractionKit.lean:65`）是上游原有
  假设，可弱化到 `1 < B`，但 `B < 1` 与 `f 0 = 1` 加最大模原理矛盾，所以它不是隐藏条件；
  (b) 零点只取闭圆盘 `22/25` 内的那些，余因子 `g` 的无零点性也只在这个闭圆盘上成立，
  不能加强为在 `ball 0 1` 上无零点——反例 `f z = (9/10 - z) / (9/10)` 的零点在 `0.9`，
  落在 `(22/25, 1)` 内，此时 `Z = ∅` 而 `g = f` 在单位球内有零点；
  (c) 结论半径 `83/100` 不能放大：反例 `f z = (8801/10000 - z) / (8801/10000)` 在
  `z = 8801/10000 - 10⁻⁶` 处 `‖logDeriv f z‖ ≈ 10⁶`，远超 `79344 * Real.log 3 ≈ 8.7 * 10^4`，
  因此 `22/25` 与 `83/100` 之间必须留固定间隙（此处 `1/20`）；
  (d) `29` 不是最优实数指数，最优值是 `28.5584…`，保留整数是为了让 `Real.log 11` 的比较
  化为 `11 ^ 29 ≤ 12 ^ 28` 这样的整数幂命题，常量因此比理论下界 `2736 × 28.5584 = 78135.8`
  大 `1.5%`；
  (e) 结论逐点成立但只在 `f z ≠ 0` 处有意义，`z` 落在零点集上时 `logDeriv f` 无定义；
  (f) 本 kit 依赖 Kit A，因此继承了 Kit A 对 `Metric.thickening` 几何与解析对数存在性的
  全部假设链条，单独使用本 kit 无法绕开 Kit A。
- **可复用声明**: `logDeriv_partial_fraction_unit_quantitative`
  （`QuantitativeLogDerivPartialFractionKit.lean:62`）是主接口：消费端只需给出 `f` 在闭单位圆盘
  解析、`f 0 = 1`、`B ≥ 2` 与球面 `24/25` 上的界，就能拿到一个具体的有限零点集 `Z`、总重数界
  与逐点的部分分式余项界，不需要自行构造 `Z` 或验证零点集的有限性。
  `logDeriv_partial_fraction_unit`（同文件 `:264`）是同一结论在常数 `130200` 下的形式，
  用于与手证族逐字对照；两个声明都不含 Goldbach 命题，也不依赖任何平台任务。
