# GammaStripLowerKit

## 归属与许可

- **许可**：Apache-2.0（与本仓其余模块一致）。
- **来源**：独立推导。五条定理全部由本台自行证明，未搬任何第三方源码。
- **生成模型**：DeepSeek Harness 会话，2026-12-10。模型与工具的确切版本见 PR 描述。
- **上游**：无。**不依赖 `Conjectures.*`**，只 `import Mathlib`（零外部假设）。

## 配套关系（本模块是下界，`GammaStripDecayKit` 是上界）

与 **`GammaStripDecayKit`** 是一对：

| 方向 | 模块 | 结论 |
|---|---|---|
| 上界 | `GoldbachCircleToolkit/GammaStripDecayKit.lean` | `‖Γ(σ+iy)‖² ≤ π(1+2π|y|) e^{-π|y|}`（`normSq_Gamma_strip_le`） |
| 下界 | **本模块** | 避开极点的紧竖条上 `∃ d > 0, d ≤ ‖Γ z‖`（`Gamma_norm_ge_on_compact`） |

围道平移两个方向都需要：上界管远处（让尾巴可积），下界管取留数的地方（保证被积函数不消失、
商式 `f/Γ` 的极点只来自 `f`）。两者拼起来才能说「`Γ` 在条带上被两个正常数夹住」。
两个模块**互相独立**：各自只 `import Mathlib`，谁都不依赖对方，也不依赖任何外部仓库的模块。
同时使用它们才得到「夹住」，但任一模块都能单独编译、单独核验。

## 模块内容

一个目标：把「紧集 + 连续 + 处处非零 ⇒ 正下界」这条极值论证**为 `Γ` 显式写出来**，
几何形状与极点信息都显式留在陈述里。

```lean
stripSet (a b R : ℝ) : Set ℂ                       -- {z : a ≤ Re z ≤ b, |Im z| ≤ R}

isCompact_stripSet (a b R : ℝ) :
  IsCompact (stripSet a b R)

mem_stripSet_iff (a b R : ℝ) (z : ℂ) :
  z ∈ stripSet a b R ↔ a ≤ z.re ∧ z.re ≤ b ∧ |z.im| ≤ R

Gamma_norm_ge_on_compact {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
  (h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n) :
  ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → d ≤ ‖Complex.Gamma z‖

Gamma_normSq_ge_on_compact {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R)
  (h_away : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → ∀ n : ℕ, z ≠ -n) :
  ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R →
    d ≤ Complex.normSq (Complex.Gamma z)

Gamma_norm_ge_on_pos_strip {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) :
  ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → d ≤ ‖Complex.Gamma z‖
```

**⇒ 动机**：Mathlib 有 `Complex.continuousAt_Gamma` 与 `Complex.Gamma_ne_zero`，
但**没有把「紧条带上 `Γ` 有正下界」写成一条可直接引用的定理**。凡是要在条带上做
`f/Γ`、对数导数、或把 `1/Γ` 的估计并进误差项的论证，都得先补这一步 —— 而补它的
唯一障碍是「把极点排除」这件事在陈述里说清楚，属于纯簿记。

### 证明路线（三条机制，一个链条）

1. **几何**（`isCompact_stripSet`）：`stripSet a b R` 是紧盒子 `Icc a b ×ˢ Icc (-R) R`
   在拓扑同构 `ℂ ≃ ℝ × ℝ`（`Complex.equivRealProdCLM.toHomeomorph`）下的原像，
   紧性沿 `isCompact_preimage` 拉回。
2. **判据**（`mem_stripSet_iff`）：盒子写法与绝对值写法 `a ≤ Re z ∧ Re z ≤ b ∧ |Im z| ≤ R`
   之间互相转换，后续所有引理都用这个形式读写成员关系。
3. **极值**（`Gamma_norm_ge_on_compact`）：`‖Γ ·‖` 在紧集上连续（连续性来自
   `Complex.continuousAt_Gamma`，`h_away` 把极点排除，于是条带内每点都连续），
   由 `IsCompact.exists_isMinOn` 取到最小值点 `z₀`；`Complex.Gamma_ne_zero` 给出
   `Γ z₀ ≠ 0`，故 `‖Γ z₀‖ > 0`，取 `d = ‖Γ z₀‖`。
4. **模平方**（`Gamma_normSq_ge_on_compact`）：把第 3 步的 `d` 平方，
   用 `Complex.sq_norm`（`‖Γ z‖² = Complex.normSq (Γ z)`）改写。
5. **右半平面特化**（`Gamma_norm_ge_on_pos_strip`）：`h_away` 由 `0 < a` 自动成立——
   若 `z = -n` 则 `-(n : ℝ) ≤ 0 < a ≤ z.re`，矛盾——于是把它从陈述里消掉。见下节。

## 证明规模与核验

| 文件 | 行数 | 备注 |
|---|---|---|
| `lean/GoldbachCircleToolkit/GammaStripLowerKit.lean` | 101 | 1 `def` + 5 `theorem`，0 `sorry` |
| `lean/Examples/GammaStripLowerKitDemo.lean` | 39 | 3 条端到端调用 |

- **公理**：`#print axioms` 实测 `[propext, Classical.choice, Quot.sound]`
  （`Gamma_norm_ge_on_compact`、`Gamma_norm_ge_on_pos_strip`、`Gamma_normSq_ge_on_compact` 各查一次）。
- **本地验证**：模块 `lake env lean` exit 0（36.8 s，0 警告，olean 203520 B）；Demo exit 0（35.6 s，零警告）。
  Lean 4.36.0，Mathlib 按 `lake-manifest.json` 锁定。
- **复现**（Demo 要 `import` 模块，必须先出 olean 再置 `LEAN_PATH`；**`-R` 必须指向工具包自己的
  `lean/` 根，指到 `goldbach-work/lean` 会报 `input file must be contained in root directory`**）：
  ```powershell
  $kit = "<toolkit>/lean"
  $env:LEAN_PATH = "<toolkit>/build"
  cd <goldbach-work>/lean
  lake env lean -o "<toolkit>/build/GoldbachCircleToolkit/GammaStripLowerKit.olean" -R $kit "$kit/GoldbachCircleToolkit/GammaStripLowerKit.lean"
  lake env lean -R $kit "$kit/Examples/GammaStripLowerKitDemo.lean"
  ```
- **静态守卫**：无 `sorry`、`admit`、`axiom`、`opaque`、`unsafe`、`partial`、`native_decide`、
  `bv_decide`、`attribute`、`set_option`、`macro`/`elab`/`syntax`；无双引号、无 `«»`、
  无紧贴字母数字的 `%`；正文里除首行外不出现 `import`。
- **撞名**：六条名字（`stripSet`、`isCompact_stripSet`、`mem_stripSet_iff`、`Gamma_norm_ge_on_compact`、
  `Gamma_normSq_ge_on_compact`、`Gamma_norm_ge_on_pos_strip`）在 `import Mathlib` 之后的根 namespace 下
  全部 `unknown identifier` ⇒ 与 Mathlib 无冲突，加 `namespace GoldbachCircleToolkit` 后不产生歧义（Demo 里
  `open GoldbachCircleToolkit` 直接解析成功）。

## 搬运说明（本模块与源文件的关系）

正文**逐字**来自本仓 `lean/Conjectures/GammaStrip/GammaStripLower.lean`（79 行），
本次做四处改动，前三处是纯包装：

1. 文件头的 `/-! … -/` 模块文档块换成 Apache-2.0 版权块注释；
2. `namespace GammaStripLower` → `namespace GoldbachCircleToolkit`（`end` 同步）；
3. `import` 只留 `import Mathlib`（源文件本来也只有这一行）；
4. 签名修订（非纯包装，见下段），并新增一条推论 `Gamma_norm_ge_on_pos_strip`。

`_mk.py` 内置断言：剥掉第 1–3 处改动后逐行 `==` 原文对应段（63 行全等，exit 0）。
第 4 处改动发生在那次断言之后，故该断言不再覆盖两条主定理的签名行。
行尾统一为 LF（源文件是 CRLF，行内文字不变），与工具包现有模块一致。

**与源文件相比，本模块删掉了两处从源文件继承的缺陷**：不可推断的 ghost implicit
`{c : ℝ}`（它在 `∃ d` 的陈述里不出现在任何依赖位置，Lean 无法从目标反推，调用方只能靠
`(c := 1)` 这类哑参数喂它；源文件那条 `linter.unusedVariables` 警告报的正是它）；以及过强的 `0 < a`（它排除左半平面的无极竖条，
而围道平移正需要那种——例如 `a = -1/2` 上 `Γ` 并无极点）。删掉后 `h_away` 成为唯一承重假设，
源文件那两条未引用变量警告（`ha`、`hc`）随之消失，现在编译是 **0 警告**。

## 右半平面特化：`Gamma_norm_ge_on_pos_strip`

给右半平面调用方的**零代价特化**：多要一个 `0 < a`，换掉 `h_away`。

```lean
Gamma_norm_ge_on_pos_strip {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 < R) :
  ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| ≤ R → d ≤ ‖Complex.Gamma z‖
```

- **为什么 `h_away` 自动成立**：`h_away` 要排的是极点 `-n`（`n : ℕ`）。若 `z = -n`，
  则 `z.re = -(n : ℝ) ≤ 0 < a`，与 `a ≤ z.re` 矛盾。这段推理就是证明的全部内容，
  其后再调 `Gamma_norm_ge_on_compact hab hR h_away` 即可。
- **什么时候用它**：条带整体落右半平面（`0 < a`）时。此时调用方只需证 `0 < a`、`a ≤ b`、
  `0 < R` 三个数值不等式（Demo 里是 `by norm_num`），**不必再写 `∀ n, z ≠ -n` 那三行**。
- **什么时候不能用它**：`a ≤ 0` 的条带——这时极点真的可能落在条带里，`h_away` 是承重假设，
  必须显式给（例如条带右端 `b < -N` 却要求 `Re` 到 `-N-1` 之外时不成立）。
  这正是 `0 < a` 被从 `Gamma_norm_ge_on_compact` 删掉、却保留在这条推论上的原因：
  **主定理不假设它**，只在这里才付这笔代价。

## 用法

```lean
import GoldbachCircleToolkit.GammaStripLowerKit

open GoldbachCircleToolkit
-- 一般情形：Gamma_norm_ge_on_compact (a := 1) (b := 2) (R := 3) (by norm_num) (by norm_num) h_away
-- 右半平面：Gamma_norm_ge_on_pos_strip (a := 1) (b := 2) (R := 3) (by norm_num) (by norm_num) (by norm_num)  -- 不给 h_away
-- 模平方形式：Gamma_normSq_ge_on_compact (a := 1) (b := 2) (R := 3) (by norm_num) (by norm_num) h_away
-- 条带成员判据：mem_stripSet_iff a b R z
```

`h_away` 的典型写法（条带完全落在右半平面时）：`intro z h1 _ _ n hz;`
`have : (1 : ℝ) ≤ (-(n : ℂ)).re := by rw [← hz]; exact h1`，再用 `Nat.cast_nonneg` 与
`linarith` 收尾。**条带整体在右半平面时不必手写它——`Gamma_norm_ge_on_pos_strip` 已把它消掉。**
