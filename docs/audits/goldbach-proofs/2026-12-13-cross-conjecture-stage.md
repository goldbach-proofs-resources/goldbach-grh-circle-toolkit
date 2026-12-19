# 2026-12-12–13 跨猜想阶段审计

**结论先行。** 截至来源仓库 `CGandGameEngineLearner/goldbach-proofs` 的冻结提交 [`5879caf506b1a95698e529f04325f698f4855b5e`](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5879caf506b1a95698e529f04325f698f4855b5e)（PR #10613，2026-12-13 19:32:52 上海时间），窗口内确有直接以著名猜想为端点的形式化主张：GRH、Dedekind ζ 的扩展黎曼猜想、Schanuel、四指数，以及 π 与奇数 ζ 值代数独立；另有向日葵猜想和 Erdős–Ulam #212 的形式化主张。来源仓库相应 PR 的合并/CI 记录显示其工作流接受了这些端点；本次没有独立重放 Goldbach 仓库的 Lean 移植。“来源仓库工作流接受”“同源上游源码接受独立形式核验”“论文已获数学界确认”是三种不同证据，不能合并成一个结论。

本报告追踪端点量词和导入依赖，检查各成果之间的逻辑关系，并对照可找到的论文/独立核验记录。用户已更正 GRN 为 GRH；按本次任务范围，GRH、Corrádi–Kátai、ABC 本身均不作新成果重复计数，三者的派生结论仍记录。这是本报告的计数约定，不表示本轮独立确认了这些猜想。时间均为 Asia/Shanghai。

## 分类总览

| 日期与来源 PR | 端点及逻辑内容 | 与著名猜想的关系 | 来源归属和审计判断 |
|---|---|---|---|
| 12-12 17:46，[#10165](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10165) | 对所有充分大的 N，反射 Liouville 和 Möbius 二点相关分别为 o(N) | Corrádi–Kátai 型全目标相关结论；源证明链调用 Dirichlet GRH 端点 | 无显式 GRH 参数，但依赖被导入且被声称无条件证明的 `New.grh`。不能描述成“端点以 GRH 为假设”，也不能把该依赖藏掉。不是固定平移的 Chowla 猜想。 |
| 12-13 02:24，[#10341](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10341) | 原始 Dirichlet L 函数的临界带零点在 Re(s)=1/2 | GRH 本身（通常以 primitive 字符表述） | 端点量词显式要求 `χ.IsPrimitive`；`Main` 转出 `LFunction_eq_zero_re`，其深层依赖为 `New.grh`。本仓库移植未在本轮独立重放。 |
| 12-13 04:10，[#10373](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10373) | 数域 Dedekind ζ 延拓的临界带零点在临界线 | Extended Riemann Hypothesis (ERH) | 声称的 ERH 形式化端点，证明调用上游 `critical_line_of_comparison` 及其已提供的引理；端点未把这些引理列为定理前提。本轮未重编译 Goldbach 移植。 |
| 12-13 04:48，[#10385](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10385) | `{π, ζ(3), ζ(5), …}` 在 Qbar 上代数独立 | 一个强的超越数论猜想性断言 | 改编自 OpenAI/math `0a7d702…`；端点是其 Hoffman/MZV 证明项。不要仅因与 Schanuel 同属一个研究包就写成 Schanuel 的推论。 |
| 12-13 04:59，[#10389](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10389) | 两组各自 Q 线性无关时，四个 `exp(xᵢyⱼ)` 中至少一个超越 | 四指数猜想 | 本仓库实际证明项从更强的 B12（代数数对数族的代数独立）推出；数学上 Schanuel 也蕴含四指数，但那不是本端点展示的依赖路线。 |
| 12-13 06:27，[#10426](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10426) | 任意有限 Q 线性无关复数族 z 满足 `n ≤ trdeg_Q Q(zᵢ, exp zᵢ)` | Schanuel 猜想本身 | 直接调用 OpenAI/math `Schanuel.Conjecture.holds`，不是只有 B18/B19 等价式。论文与公开 MIT 页面覆盖的是 OpenAI 上游 SHA；Goldbach 4.36 移植未在本轮独立重放。 |
| 12-13 10:05，[#10480](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10480) | 不存在稠密平面点集使任意两点距离均为有理数 | Erdős–Ulam 问题 #212 的否定 | ABC/Witt/高度估计路线上的下游形式化主张。其端点没有显式 ABC 或统一 Bombieri–Lang 前提；`uniformFormsBound` 是由三个 Lean theorem 声明组装的项，不是 `axiom` 或开放参数。本轮未重放 Lean，也未审计完整数学正确性和公理闭包。 |
| 12-13 13:34，[#10520](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10520) | 对每个固定花瓣数 r≥3，存在常数 Cᵣ，使 k 元集合族大小超过 Cᵣᵏ 即含 r-sunflower | Erdős 向日葵猜想的指数界 | 端点改编自 OpenAI/math 的 `erdosRadoSunflower`；属于上游证明移植/表述转换。它证明猜想要求的指数形式，不应把未在端点陈述的最优常数当作结果。 |
| 12-13 03:33–04:32，[#10359](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10359)、[#10360](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10360)、[#10380](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10380) | 例外三元组有限、Darmon–Granville 广义 Fermat 有限性、radical/Frey 高度界 | ABC 派生结论 | 记录为 ABC 的推论/形式化应用。 |
| 12-13 17:25，[#10560](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10560) | 同一经典 ABC 结论的另一 theorem 入口 | ABC 本身 | 与 ABC 本体一样不作为新成果，也不与 #10359/#10360 重复计数。 |
| 12-13 19:22，[#10610](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/10610) | `Effective.Line.Nonvanishing → Effective.Criterion → Effective.LogRadicalBound` | 有效 ABC 的条件归约 | 明确有前提的归约，不是无条件有效 ABC 定理。 |

## 依赖关系与非平凡推论

```text
`New.grh`（Dirichlet GRH 的无前提证明项）
  ├─→ GRH 表述端点 #10341
  └─→ #10165 反射 λ/μ 相关 o(N) 端点

OpenAI/math 的 Schanuel 证明项 ─→ Schanuel 端点 #10426
B12（对数代数独立断言） ──────→ 四指数端点 #10389
  数学蕴含为 Schanuel ⇒ B12 ⇒ 四指数；此处源码直接调用 B12

ABC/Witt/高度界工具谱系 ─→ #10480 Erdős–Ulam #212 形式化否定主张
ABC + 指定零点非消失/判据 ─→ #10610 有效 ABC 对数 radical 界

OpenAI/math 向日葵定理 ─→ #10520 阈值函数形式转换
```

Corrádi–Kátai 端点还给出可手算验证、未新增 Lean 声明的派生结论。令 `C(N)=Σ₁≤n<N λ(n)λ(N−n)`、`L(N)=Σ₁≤n<N λ(n)`。对 a,b∈{−1,+1}，反射对的符号计数满足恒等式

`Q_ab(N) = ((N−1) + (a+b)L(N) + ab C(N))/4`.

因此 CK 端点 `C(N)=o(N)` 单独推出同号/异号反射对各为 `N/2+o(N)`；再加经典素数定理给出的 `L(N)=o(N)`，四个有序符号对各为 `N/4+o(N)`。这是关于 `(n,N−n)` 的变动反射对；它不推出固定非零 h 的 `Σₙ≤X λ(n)λ(n+h)=o(X)`，也不把 λ 符号转成素数 Goldbach 表示。μ 有零值，单凭相关和消失不能推出四个非零符号格各占四分之一。

还有标准猜想蕴含关系 `ERH for all number fields → Dirichlet GRH`。primitive character 对应的 Dirichlet L 函数是其 cyclotomic field Dedekind ζ 的 Artin 分解因子；在临界带，L 零点因而给出 Dedekind ζ 零点。ERH 把这些零点限制到临界线。imprimitive character 的 L 函数与其 primitive 部分只差有限 Euler 因子；在 Re(s)>0 这些因子不为零，所以同一结论延伸到通常 GRH 表述。此为经典推论说明，不是本仓库此次新增或形式化的结论。

Schanuel 对对数情形给出 B12：若 `z₁,…,zₙ` 在 Q 上线性无关且 `exp(zᵢ)` 全是代数数，则指数值不会增加超越次数，所以 Schanuel 给出 `trdeg_Q Q(z₁,…,zₙ)≥n`，即对数族代数独立；换底到 Qbar 保持此性质。B12 又推出四指数：假设四个指数全代数，令 `a=x₁y₁,b=x₁y₂,c=x₂y₁,d=x₂y₂`，则 a,b 在 Q 上线性无关且 `ad−bc=0`。若其张成空间维数为 2，写 `c=Aa+Bb,d=Ca+Db`（系数有理），B12 使 `Ca²+(D−A)ab−Bb²=0` 成为零多项式，迫使 `B=C=0,D=A`，于是 `x₂/x₁=A∈Q`，矛盾。若维数为 3，先补 a,b 为基：c 若在其张成中，则 d 是第三基元且 `ad−bc` 非零；否则 c 是第三基元，写 `d=Aa+Bb+Cc`，行列式多项式的 bc 系数为 −1，仍非零。维数为 4 时行列式本身非零。因此各情形均与 B12 的代数独立矛盾。四指数是这个对数断言的下游，不能与 Schanuel 简单累计为独立突破。这是数学蕴含说明，未在本轮新增 Lean 定理。源码的 Schanuel `Part119Proof` 则通过 `Conjecture.of_noCounterexample` 同时使用 `Exponential.LogAI.assembled` 与 `NoCounterexample.holds`；这体现共享工具，不能解读成 B12 单独蕴含 Schanuel。

π 与奇数 ζ 值的另一条关系来自周期猜想：[上游论文 Proposition 5.1、Corollary 5.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex#L1126-L1193) 声称从动机 MZV 到数值 MZV 的周期映射单射；这是 **Grothendieck 周期猜想在混合 Tate/MZV 周期范围的特例主张**，不是完整周期猜想。论文借用伴生稿 [Theorem 7.3 “Period orbit bound”](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L3210-L3223) 的轨道界导出该桥梁，再把 Brown 的动机层代数独立传递到数值层。这支持把端点放在周期/MZV 路线审查，不能仅因同属研究包就归为 Schanuel 推论。本轮核对了原文调用链，未独立验证伴生稿的轨道界；也未将旁边的 Hoffman 基或 Zagier 维数主张自动算成本端点已经覆盖。

ABC 派生端点中，#10360 的广义 Fermat 结论对固定非零系数及满足 `1/p+1/q+1/r<1` 的指数给出原始非零整数解有限；证明显式使用 B01。#10380 的两个对数高度界分别取 B01 的 ε=1 和 ε=7/8。#10560 是 B01 的重复入口，不是独立新成果。#10480 则应更谨慎地称为 ABC/Witt/高度估计依赖谱系中的下游形式化主张：`uniformFormsBound` 本身没有把经典 ABC 命题列作显式 Lean 参数。本轮没有证明经典 B01 单独蕴含 #212；“ABC-line”在这里仅描述源模块/依赖谱系。

## 来源论文与独立形式核验

- OpenAI/math 将其研究包称为混合验证阶段的研究数据；其中 Schanuel、ABC、GRH/ERH 等论文/挑战文件共同使用固定 revision `0a7d702ba75db81ba09de7600adeefcd637588c1`。MIT 的公开审计页分别报告了这个**上游 revision**的检查。Schanuel 页显示相关挑战项通过已列检查；ABC 页将 ClassicalABC 与 EffectiveABC 列为通过，并明确将“形式文件是否等于论文数学主张”留作另一问题。ERH 页面还报告它的 GRH、RH、ERH 挑战项均通过列明的检查。它们是独立支持上游 OpenAI 源码的证据，不是对 Goldbach 仓库重写/适配闭包的复跑，也不是学术界接受论文结论的声明。
- GRH/Dirichlet L 证明链另有一条 Alpöge/Sernau 上游谱系。Goldbach 冻结树中的 `lean/Migrated/lsernau/grh-lean/grh_show_term/README.md` 将 `New` 项目说明为 Levent Alpöge 证明的较短可读改写（由 Claude 编写），并记录 Goldbach 副本使用 Lean 4.36.0 和 Mathlib `fc4f59e…`。MIT 核验 lsernau/grh-lean `72fead10` 的 Lean 4.35 可读版；Waterloo 分别核验 Alpöge 原始档案和 Sernau compact 版。Waterloo 的 compact 版核查不能等同于对 Goldbach 当前 readable 4.36 副本的核验。它们支持对应上游归档；Goldbach 副本没有被这些页面复跑。
- 相关上游文献：OpenAI/math 的 [Schanuel’s conjecture](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026)、[ABC preprint](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026)，以及 [An exponential bound for sunflowers](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/An-exponential-bound-for-sunflowers-November-24-2026)。当前未找到对 Goldbach 仓库向日葵适配端点的同等独立重放记录。
- Corrádi–Kátai 相关文献 [Hexagon 2612.01196v1](https://hexagonmath.org/pdf/2612.01196v1) 将结果陈述为 under GRH。Goldbach 端点签名没有 GRH 参数，是因为其 proof path 直接调用本仓库依赖中的 `New.grh`；这改变 Lean 依赖图的表面形式，不消除数学证明责任。
- [Hexagon 2612.00825v3](https://hexagonmath.org/pdf/2612.00825v3) 讨论另一路 Erdős–Ulam 进展时使用统一 Bombieri–Lang 类输入；不要把该论文假设挪到 #10480 的本地定理签名。#10480 的本地链经 ABC/Witt 适配工具推进，且源码明确称不需要统一 Bombieri–Lang。
- MIT 审计页：[OpenAI/math ABC](https://math.mit.edu/~drew/abc/)；[Schanuel](https://math.mit.edu/~drew/schanuel/)；[OpenAI/math ERH](https://math.mit.edu/~drew/erh/)；[Sernau shorter-GRH readable proof](https://math.mit.edu/~drew/shortgrh/)。Waterloo 分别发布 [Alpöge original](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) 和 [Sernau compact proof](https://mrubinst.github.io/grh-lean-compact-check/) 的核验。上述是不同上游输入；本报告不把任一个结果说成 Goldbach PR 移植的重放。

## 验证范围与限制

- 来源冻结点为 #10613 的 merge SHA `5879caf506b1a95698e529f04325f698f4855b5e`。审计对象是该点前、上海时间 12 月 12–13 日落入日期窗的候选端点；不推断其他分支或未合并改动。#10610 与 #10613 的其他新增工具/引理被扫过标题、文件及候选端点，没有被误列为截图中的新猜想解决。
- 本轮取得的 merge-train/CI 记录只说明仓库相应 PR 按其工作流被接受；没有对以上 Goldbach Lean 闭包执行独立 `lake build`、逐定理 `#print axioms` 或数学证明复核。因此除 #212 边界模块的静态扫描外，不能把本报告写成独立内核验证。
- #212 对 `Part181Bounds` 根的静态扫描覆盖 202 个项目 Lean 源文件、138,857 行（不含 Mathlib）；在该范围内未找到 `sorry`、`admit`、`axiom`、`sorryAx`、`unsafe` 或 `native_decide`。七个接口/组装文件已人工查看；仍未构建 Lean，也未审计 Mathlib 导入闭包。详见证据 JSON 和独立边界笔记。
- GRH、Corrádi–Kátai、ABC 本体按本任务约定不作为新发现重复计数。派生结论仍保留，并指出每个结论的实际 proof dependency；上游独立形式核验与 Goldbach 移植检查分别标注。

## 可复核的固定位置

- 日期窗口、SHA、端点陈述、PR 和导入链：[`2026-12-13-cross-conjecture-stage-evidence.json`](2026-12-13-cross-conjecture-stage-evidence.json)。
- 细粒度来源笔记：`outputs` 工作材料未随本 PR 发布；#212 `uniformFormsBound` 边界审计的关键引用为来源仓库 `AlpogeResearchHeightExceptionCount/Part181Bounds.lean:31–33`、`Part008UniformBound.lean:128–145`、`Part066UniformBoundOfObstruction.lean:220–222` 和 Erdős–Ulam endpoint `:450–451`。
- 上一阶段的背景核查见 [`2026-12-12-cross-conjecture-stage.md`](2026-12-12-cross-conjecture-stage.md) 和 [`ABC attribution`](../../attribution.d/2026-12-12-cross-conjecture-stage.md)；本报告的 Corrádi–Kátai 端点证据与推论单独列在上面的表格、推导及证据 JSON 中。
