# CubicQuarticLowerBoundKit

## 上游需求与来源

- **需求**：圆法 / GRH 工具层的调用方常常拿不到加法参数 `a` 的直接估计，只能拿到一条
  「对**所有**尺度 `δ ∈ (0, 1]` 都成立」的权重下界
  `1 ≤ (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E`。这条假设的特殊之处在于 `δ` 同时出现在
  负幂（`2 * D / δ` 的三次方）与正幂（`a + D * δ` 的四次方）里：前者在 `δ → 0` 时爆炸，
  后者在 `δ` 变大时增长，于是权重关于 `δ` 有**内部最小值**，而「对所有 `δ` 成立」正好把
  这个最小值压到 `1` 以上，从而反过来给出 `a` 的**正下界**。接口只需要
  `1 / (256 * D ^ 6 * E)`，而这条假设真正能推出的极值常数是 `27 / 2048`（大 `27 / 8` 倍），
  两个常数在模块里分别成定理，免得调用方误以为 `1 / 256` 是紧的。
- **来源**：独立推导。两条公开定理与三条 `private` 辅助引理全部由本台自行证明，未搬任何
  第三方源码；**只 `import Mathlib`**，零外部假设（不依赖 `Conjectures.*`）。
- **许可**：Apache-2.0（与本仓其余模块一致）。
- **生成模型**：deepseek-v4.1-flash（编排：DeepSeek Harness；执行：子 agent），2026-12-12。

## 接口

模块 `GoldbachCircleToolkit/CubicQuarticLowerBoundKit.lean`，
namespace `GoldbachCircleToolkit.CubicQuarticLowerBound`（= kit 名去掉 `Kit`）。

```lean
theorem three_four_one_lower_sharp {a D E : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E) :
    27 / (2048 * D ^ 6 * E) ≤ a

theorem three_four_one_lower {a D E : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D) (hE : 1 ≤ E)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E) :
    1 / (256 * D ^ 6 * E) ≤ a
```

- `three_four_one_lower` 是任务接口，`three_four_one_lower_sharp` 是它的紧化版本；
  后者由前者无法反推，两者都从同一条假设出发，后者一步 `div_le_div_iff₀` + `linarith`
  就给出前者（`1 / 256 ≤ 27 / 2048`）。
- 三条 `private` 引理只服务于证明，不进接口，也不进 catalog 的 `symbols`：

```lean
private lemma collapse_at_threshold {a D E : ℝ} (ha : a ≠ 0) (hD : D ≠ 0) :
    (2 * D / (3 * a / D)) ^ 3 * (a + D * (3 * a / D)) ^ 4 * E
      = (2048 / 27) * a * D ^ 6 * E

private lemma collapse_general {D E δ : ℝ} (hδ : δ ≠ 0) :
    (2 * D / δ) ^ 3 * (D * δ) ^ 4 * E = 8 * D ^ 7 * E * δ

private lemma collapse_at_zero (D E : ℝ) (hT : 8 * D ^ 7 * E + 1 ≠ 0) :
    (2 * D / (1 / (8 * D ^ 7 * E + 1))) ^ 3
        * (D * (1 / (8 * D ^ 7 * E + 1))) ^ 4 * E
      = 8 * D ^ 7 * E / (8 * D ^ 7 * E + 1)
```

Demo 模块 `Examples/CubicQuarticLowerBoundKitDemo.lean` 有 5 条命名 `theorem`
（namespace `GoldbachCircleToolkitExamples`，`open GoldbachCircleToolkit.CubicQuarticLowerBound`）：

| 定理 | 内容 |
|---|---|
| `cubicQuarticLowerUnitDemo` | `D = E = a = 1`，接口定理跑通（`2 / δ ≥ 1`、`1 + δ ≥ 1` 就够） |
| `cubicQuarticLowerScaledDemo` | `D = 2`、`E = 1`、`a = 1 / 2`，假设靠 `4 / δ ≥ 4` 与 `1 / 2 + 2δ ≥ 1 / 2` |
| `cubicQuarticLowerCriticalWeightDemo` | **边界实例**：`a = 27 / 2048`、`D = E = 1`、`δ = 3a/D = 81 / 2048` 时权重**恰为 `1`** |
| `cubicQuarticLowerCriticalScaleDemo` | 上述临界尺度可行：`0 < 81 / 2048 ≤ 1` |
| `cubicQuarticLowerBelowThresholdDemo` | 把 `a` 降低 `1 / 2048` 后同一尺度权重 `< 1`，故边界不可越过 |

## 证明路线

记 `f(δ) = (2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E`，全部论证围绕「`f` 在 `δ = 3a/D` 处取到
最小值 `(2048 / 27) * a * D ^ 6 * E`」这一事实（换元 `t = Dδ/a` 后 `f = 8D^6Ea · (1+t)^4 / t^3`，
在 `t = 3` 取最小）。

1. **正性**：`hD : 1 ≤ D`、`hE : 1 ≤ E` 给出 `0 < D`、`0 < E`（`lt_of_lt_of_le zero_lt_one`）。
2. **排除退化枝 `a = 0`**：取 `δ = 1 / (8 * D ^ 7 * E + 1)`，它满足 `0 < δ ≤ 1`（后者由
   `8 * D ^ 7 * E ≥ 0` 得 `1 ≤ 8 * D ^ 7 * E + 1`，再 `div_le_one`）。此时
   `f(δ) = 8 * D ^ 7 * E * δ`（`collapse_general`），而 `δ = 1 / (8 * D ^ 7 * E + 1)`
   把它化成 `8 * D ^ 7 * E / (8 * D ^ 7 * E + 1) < 1`（`collapse_at_zero` + `div_lt_one`），
   与 `h δ` 的 `1 ≤ f(δ)` 矛盾。于是 `0 < a`。
3. **小枝 `3 * a ≤ D`**：取临界尺度 `δ₀ = 3 * a / D`。由 `0 < a`、`0 < D` 得 `0 < δ₀`；
   由 `3 * a ≤ D` 与 `div_le_one` 得 `δ₀ ≤ 1`，所以 `h δ₀` 可用。再用
   `collapse_at_threshold` 把权重换成 `(2048 / 27) * a * D ^ 6 * E`，于是
   `1 ≤ (2048 / 27) * a * D ^ 6 * E`，即 `27 ≤ a * (2048 * D ^ 6 * E)`，最后
   `(div_le_iff₀ hden).mpr` 得到 `27 / (2048 * D ^ 6 * E) ≤ a`。
4. **大枝 `D < 3 * a`**：`a > D / 3 ≥ 1 / 3`。另一侧，`D ^ 6 * E ≥ 1`（`one_le_pow₀` 得
   `1 ≤ D ^ 6`，与 `1 ≤ E` 相乘），故 `27 / (2048 * D ^ 6 * E) ≤ 1 / 3`（`div_le_iff₀` 后
   `nlinarith`），于是 `a ≥ 27 / (2048 * D ^ 6 * E)` 由 `linarith` 收尾。
5. **落到接口常数**：`27 / (2048 * D ^ 6 * E) ≤ a` 与 `1 / (256 * D ^ 6 * E) ≤ 27 / (2048 * D ^ 6 * E)`
   （`div_le_div_iff₀`，交叉相乘后 `nlinarith`）合成 `1 / (256 * D ^ 6 * E) ≤ a`。

### 两个实现机关（都不是数学难点，但会卡人）

- **`field_simp` 的 `δ ≠ 0` 侧条件**：`collapse_at_threshold` 的分母同时出现 `δ` 与 `3 * a / D`，
  直接 `field_simp` 会把 `a ≠ 0`、`D ≠ 0` 生成成侧目标；这两条恰好就是引理的假设
  `(ha : a ≠ 0) (hD : D ≠ 0)`， discharger 用 `assumption` 取到它们，随后 `ring` 结束。
- **嵌套除法**：把同样的手法套到 `a = 0` 那一枝（`δ = 1 / (8 * D ^ 7 * E + 1)`，注意
  `2 * D / δ = 2 * D * (8 * D ^ 7 * E + 1)` 是**乘**而不是除）时，`field_simp` 会把
  `1 / (8 * D ^ 7 * E + 1)` 预处理成 `(...)⁻¹` 并留在幂里，`ring` 与 `ring_nf` 都不再收尾。
  解决办法是把「`a = 0` 时权重线性化」单独抽成 `collapse_general`（第二因子写成 `D * δ`
  而不是 `D * (1 / (...))`，于是没有嵌套除法，`field_simp` 一次就清干净），再用
  `zero_add` / `mul_one_div` 把它接到 `collapse_at_zero`。这一步是本模块唯一返工过的证明。

### 紧性

`f(3a/D) = (2048 / 27) * a * D ^ 6 * E`，故 `a = 27 / (2048 * D ^ 6 * E)` 时
`f(3a/D) = 1`，且此时 `3a/D = 81 / (2048 * D ^ 6 * E) ≤ 1`（因 `D ^ 6 * E ≥ 1`）——临界尺度
仍在假设允许的范围内。也就是说 `27 / 2048` 这个常数由**单点** `δ = 3a/D` 就已经压满，
再大就会被 `h` 否掉；demo 里 `cubicQuarticLowerCriticalWeightDemo` 把该点的等号形式化，
`cubicQuarticLowerBelowThresholdDemo` 则把 `a` 降 `1 / 2048` 后同一点跌破 `1` 也形式化。
相对地，接口用的 `1 / 256` 不是紧的（`27 / 2048 = 3.375 * (1 / 256)`），保留它只是为了对接
下游已经写死的常数。

## 验证证据

编译在**仓库真实布局**下进行：源文件就是本仓检出里的 `lean/GoldbachCircleToolkit/` 与
`lean/Examples/`，不是另搭的镜像根。

| 文件 | 行数 | 编译 | 耗时 | stdout | stderr | olean |
|---|---|---|---|---|---|---|
| `lean/GoldbachCircleToolkit/CubicQuarticLowerBoundKit.lean` | 136 | exit 0 | 89.2 s | 0 B | 0 B | 470680 B |
| `lean/Examples/CubicQuarticLowerBoundKitDemo.lean` | 97 | exit 0 | 109.8 s | 0 B | 0 B | 154872 B |

两次编译的 stdout / stderr 均为 0 字节，`EXIT=0`。demo 编译时 `LEAN_PATH` 已含刚产出的 kit
olean，因此它 import 的是仓库布局下这一次的产物。

编译配方（社区仓 `lean/` 无 lakefile，`lake env lean` 会报 `unknown module prefix`，故直接
调 `lean.exe` 并把 Mathlib 的 `LEAN_PATH` 拼进来；`-R` 指向本仓的 `lean/` 根）：

```powershell
$base = lake --dir <goldbach-work>/lean env powershell -c 'Write-Output $env:LEAN_PATH'
$root = <clone>/lean

$env:LEAN_PATH = "<kitbuild>;" + $base
lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 `
  -R $root -o <kitbuild>/GoldbachCircleToolkit/CubicQuarticLowerBoundKit.olean `
  $root/GoldbachCircleToolkit/CubicQuarticLowerBoundKit.lean

$env:LEAN_PATH = "<kitbuild>;" + $base
lean -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=131072 `
  -R $root -o <kitbuild>/Examples/CubicQuarticLowerBoundKitDemo.olean `
  $root/Examples/CubicQuarticLowerBoundKitDemo.lean
```

**公理审计**（临时文件 `AxiomAudit.lean`，`#print axioms`，不进分片；exit 0，stdout 原文）：

```
'GoldbachCircleToolkit.CubicQuarticLowerBound.three_four_one_lower_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GoldbachCircleToolkit.CubicQuarticLowerBound.three_four_one_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GoldbachCircleToolkitExamples.cubicQuarticLowerUnitDemo' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoldbachCircleToolkitExamples.cubicQuarticLowerScaledDemo' depends on axioms: [propext, Classical.choice, Quot.sound]
'GoldbachCircleToolkitExamples.cubicQuarticLowerCriticalWeightDemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GoldbachCircleToolkitExamples.cubicQuarticLowerCriticalScaleDemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'GoldbachCircleToolkitExamples.cubicQuarticLowerBelowThresholdDemo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

7 条声明（2 条公开 + 5 条 demo）全部只含 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。

**字节卫生**（对交付的 `.lean` 与 `.json` 逐字节检查）：BOM 全为 `False`；`CR` 计数 0（纯 LF）；
`TAB` 计数 0；两个 `.lean` 里双引号计数 0（注释里也没有）。禁词扫描
（`sorry` / `admit` / `axiom` / `opaque` / `native_decide` / `bv_decide` / `unsafe` / `partial` /
`set_option` / `attribute` / `«` / `»`）在两个 `.lean` 里命中数均为 0。

**catalog 与审计名逐字同序**：`symbols` 两条与审计输出的前两条逐元素 `-ceq` 全为 `True`
（顺序：`three_four_one_lower_sharp` → `three_four_one_lower`，即文件里的声明顺序）。

## Relation to nearest kits

同族检索在加本 kit 之前的干净 `origin/main` 检出（`99229b2`）上做：`grep -rn "three_four" lean/`
命中 0 行，`grep -rn "27 / 2048" lean/` 命中 0 行，`grep -rn "256 \* D" lean/` 也命中 0 行。
toolkit 内没有以 `(2 * D / δ) ^ 3 * (a + D * δ) ^ 4 * E` 这类立方—四次权重为对象的定量不等式，
也没有把「对**所有**尺度 `δ ≤ 1` 都成立的统一下界」反解成加法参数 `a` 下界的陈述，因此名字与
常数都不撞车。

最近的结构类似物是 `lean/GoldbachCircleToolkit/AnalyticDiskDivisorLogDerivKit.lean` 里的
`4 * (R + r) / (R - r) ^ 2` 那一类常数堆叠（见该文件的 `borel_caratheodory_deriv_disk` 与
`logDeriv_exp_disk_bound`，第 469–526 行）：它同样把一个几何放大因子 `(R + r) / (R - r) ^ 2`
乘到导数/对数导数上，得到的是**常数显式**的界。但对象不同——那边是复平面圆盘上的全纯函数，
`R`、`r` 是两个半径，结论是 `‖deriv h z‖`、`‖logDeriv g z‖` 的**上界**；这边是实变量
`a, D, E` 的代数权重关于单一尺度 `δ` 的最小值，结论是 `a` 的**下界**，且最小值被算成
`2048 / (27 * D ^ 6 * E)` 的倒数形式。两者只是在「先把常数堆叠清楚、再写进显式界」这一层面
相似，不能互相替代。

机制上另有一处相近：`lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean:783` 的
`triSmoothMellin_norm_le_min` 让同一个尺度 `δ` 同时以正、负幂次出现（`Real.exp (δ * |s.re|)`
与 `4 * Real.exp (δ * |s.re|) / (δ ^ 2 * ‖s‖ ^ 2)`），于是要在该尺度上做平衡。本 kit 的
`three_four_one_lower_sharp` 也是同一个 `δ` 在 `2 * D / δ` 的三次方与 `a + D * δ` 的四次方里
一正一负地出现。区别在结论方向与算子：那边取 `min` 给**上界**，这边求内部最小值给**下界**，
并且最小值是解析算出来的显式常数，不涉及 `min` 算子。
