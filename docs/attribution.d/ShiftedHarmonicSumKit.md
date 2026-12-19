# ShiftedHarmonicSumKit

## 归属与许可

- **许可**：Apache-2.0（与本仓其余模块一致）。
- **来源**：独立推导。定理由本台自行证明，不搬任何第三方源码。
- **生成模型**：DeepSeek Harness 会话，2026-12-10。模型与工具的确切版本见 PR 描述。
- **上游**：无。**不依赖 `Conjectures.*`**，只用两条定向 `import`：
  `Mathlib.NumberTheory.Harmonic.Bounds`、`Mathlib.Algebra.Order.Round`。

## 模块内容

一个目标：对**任意**整数子集 `S`（不假设是区间、不假设连续），只要每个点的整数坐标离某个**实**频率 `y` 不超过 `K`，就把权重 `1/(1+|n−y|)` 的和一致压住；`y` 可以是半整数等非整数移位。

```lean
sum_shifted_inv_one_add_abs_le (S : Finset ℤ) {y : ℝ} {K : ℕ}
    (hS : ∀ n ∈ S, |(n : ℝ) - y| ≤ (K : ℝ)) :
    (∑ n ∈ S, 1 / (1 + |(n : ℝ) - y|)) ≤ 4 * (1 + Real.log ((K : ℝ) + 2))
```

乘积常数 **4** 与 `log(K+2)` 都是显式的，没有任何量级符号或 `O(·)`。

**⇒ 动机**：指数和与圆法论证里，主弧/次弧的误差经常要按「离频率最近的若干格点」估计权重和。
Mathlib 有 `harmonic_le_one_add_log`（对 `1..N` 的调和和），**但没有移位且定义在任意子集上的版本**：
`1/(1+|n−y|)` 的求和必须自己把 `|n−y|` 与整数的 `natAbs` 距离对上。

### 证明路线（四步）

1. **取整落点**：`c := ⌊y⌋`，令 `d n := (n−c).natAbs + 1`。先证 `|y−c| ≤ 1`（`Int.floor_le` + `Int.lt_floor_add_one`），
   于是 `d n ≤ 2 + |n−y|`——移位被吸收进常数 `2`，这就是外层的 `4` 与内层 `2` 的来源。
2. **逐点比较**：由 `1/(1+|n−y|) ≤ 2/(d n)`（`div_le_div_iff₀` + `linarith`）。
3. **折半**：把 `S` 分成 `n ≤ c` 与 `¬ n ≤ c` 两半。**每一半上 `d` 都是单射**（同一侧 `abs_of_nonpos`/`abs_of_nonneg` 把 `natAbs` 展成线性，`omega` 收尾），
   于是一个 `Finset.sum_image` 把和送到 `Icc 1 (K+2)` 上，用 `harmonic_le_one_add_log` 得 `2(1+log(K+2))`。
4. **合成**：`sum_filter_add_sum_filter_not` 把两半加回来，常数相加得 `4(1+log(K+2))`。

关键点是没有对 `S` 的形状做任何假设：`d` 的像落在 `Icc 1 (K+2)` 只用到距离界 `hS`，重数与形状无关 —— 重量按 `d` 的原像计一次，浮出的 `1/(1+|n−y|) ≤ 2/d n` 恰好把它压住。

## 证明规模与核验

| 文件 | 行数 | 备注 |
|---|---|---|
| `lean/GoldbachCircleToolkit/ShiftedHarmonicSumKit.lean` | 86 | 1 条公开定理，0 `sorry` |
| `lean/Examples/ShiftedHarmonicSumKitDemo.lean` | 44 | 泛化复用 + 具体非整数移位实例，0 `sorry` |

- **公理**：`#print axioms sum_shifted_inv_one_add_abs_le` 实测 `[propext, Classical.choice, Quot.sound]`（Demo 两条定理同样干净，见 `checks/_demo_import.lean`）。
- **本地验证**：模块 `lake env lean -o …` exit 0（19.3 s）；`#check` 探针 exit 0（17.2 s）；Demo exit 0（17.5 s）；`checks/_demo_import.lean` exit 0。Lean 4.36.0，Mathlib 按 `lake-manifest.json` 锁定。
- **复现**（Demo 要 import 模块，必须先把 olean 放进 `LEAN_PATH`；`lake env` 把已有 `LEAN_PATH` 接在末尾，不覆盖）：
  ```
  cd <goldbach-work>/lean
  lake env lean -R "<abs>/lean" -o "<abs>/build/GoldbachCircleToolkit/ShiftedHarmonicSumKit.olean" "<abs>/lean/GoldbachCircleToolkit/ShiftedHarmonicSumKit.lean"
  $env:LEAN_PATH = "<abs>/build"
  lake env lean "<abs>/lean/Examples/ShiftedHarmonicSumKitDemo.lean"
  ```
  裸编 Demo 会报 `unknown module prefix 'GoldbachCircleToolkit'`——`.lean` 源文件不在搜索路径上，必须有 olean。
- **静态守卫**：无 `sorry`/`admit`/`axiom`/`opaque`/`unsafe`/`partial`/`native_decide`/`bv_decide`/`attribute`/`set_option`；无双引号、无 `«»`。

## 搬运说明（本模块与源文件的关系）

正文 66 行**逐字**来自本仓 `Conjectures/VanDerCorput/ShiftedHarmonicSums.lean`，本次只做三处纯包装改动：

1. 文件头 `/-! # Shifted harmonic sums over integer frequencies -/`（3 行）换成归属块注释；
2. `namespace AnalyticNumberTheory.ExponentialSums` → `namespace GoldbachCircleToolkit`（末行 `end` 跟着改）；
3. **`import` 保持定向那两条不动**（换成 `import Mathlib` 会触发 `TIER1_FULL_MATHLIB` advisory）。

`_mk.py` 内置断言：把这三处反解回原文后逐行 `==` 源文件，且整文件往返重建 `==` 交付文件（exit 0，`OK verbatim body lines: 66`）。
行尾统一为 LF（源文件是 CRLF，行内文字不变），与 toolkit 仓现有模块一致。

## 撞名检查

- **Mathlib 内零命中**：在 `.lake/packages/mathlib/Mathlib` 全树 grep `sum_shifted_inv_one_add_abs_le`，0 条 ⇒ 短名不撞任何 Mathlib 声明，`open GoldbachCircleToolkit` 后短名直接可用（Demo 第 24 行），无需前缀消歧。
- **本仓内唯一别的出现**是消费者 `Conjectures/VanDerCorput/ReciprocalBProcess.lean:96`，它调用的是**原** `AnalyticNumberTheory.ExponentialSums.sum_shifted_inv_one_add_abs_le`（源文件未改动）。两者全名不同、可同时导入，互不遮蔽。

## 用法

```lean
import GoldbachCircleToolkit.ShiftedHarmonicSumKit

open GoldbachCircleToolkit

-- 距离界在手 ⇒ 直接得界（K 为 ℕ，界是 4 * (1 + Real.log (K + 2))）
example (S : Finset ℤ) (y : ℝ) (K : ℕ) (hS : ∀ n ∈ S, |(n : ℝ) - y| ≤ (K : ℝ)) :
    (∑ n ∈ S, 1 / (1 + |(n : ℝ) - y|)) ≤ 4 * (1 + Real.log ((K : ℝ) + 2)) :=
  sum_shifted_inv_one_add_abs_le S hS
```

典型用法：把「落在主弧窗口里的格点权重和」先换成这个界的实例，再与主项相乘；由于常数显式，误差项可以原样带进后续 `linarith`。
