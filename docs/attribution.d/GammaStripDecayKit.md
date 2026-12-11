# GammaStripDecayKit

## 归属与许可

- **许可**：Apache-2.0（与本仓其余模块一致）。
- **来源**：独立推导。七条定理都由本台自行证明，不搬任何第三方源码。
- **生成模型**：DeepSeek Harness 会话，2026-12-10。模型与工具的确切版本见 PR 描述。
- **上游**：无。**不依赖 `Conjectures.*`**，只 `import Mathlib`。

## 模块内容

一个目标：把 `|Γ(σ + i y)|` 在竖条 `1/2 ≤ σ ≤ 1` 上**对 `y` 一致**地压住，同时把 `σ` 的依赖**留着显式**。

```lean
GammaSeq_normSq_eq        (σ y : ℝ) (hσ : 0 < σ) (n : ℕ) :
  ‖Complex.GammaSeq (σ + y*I) n‖ ^ 2
    = (Real.GammaSeq σ n) ^ 2 * ∏ j ∈ Finset.range (n + 1), ((σ + j) ^ 2 / ((σ + j) ^ 2 + y ^ 2))

normSq_Gamma_strip_eq     (σ y : ℝ) (hσ : 0 < σ) :
  ‖Complex.Gamma (σ + y*I)‖ ^ 2 = Real.Gamma σ ^ 2 * ∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2))

normSq_Gamma_strip_le_gamma (σ y : ℝ) (hσ : 0 < σ) :
  ‖Complex.Gamma (σ + y*I)‖ ^ 2 ≤ Real.Gamma σ ^ 2

tprod_stripFactor_one     (y : ℝ) (hy : y ≠ 0) :
  ∏' n : ℕ, ((1 + n) ^ 2 / ((1 + n) ^ 2 + y ^ 2)) = Real.pi * |y| / Real.sinh (Real.pi * |y|)

sq_Gamma_le_pi            (σ : ℝ) (h1 : 1/2 ≤ σ) (h2 : σ ≤ 1) : Real.Gamma σ ^ 2 ≤ Real.pi

tprod_stripFactor_mono    (σ y : ℝ) (h1 : 1/2 ≤ σ) (h2 : σ ≤ 1) :
  ∏' n : ℕ, ((σ + n) ^ 2 / ((σ + n) ^ 2 + y ^ 2))
    ≤ ∏' n : ℕ, ((1 + n) ^ 2 / ((1 + n) ^ 2 + y ^ 2))

normSq_Gamma_strip_le     (σ y : ℝ) (h1 : 1/2 ≤ σ) (h2 : σ ≤ 1) :
  ‖Complex.Gamma (σ + y*I)‖ ^ 2 ≤ Real.pi * (1 + 2 * Real.pi * |y|) * Real.exp (-(Real.pi * |y|))
```

**⇒ 动机**：Mathlib 有 Weierstrass 乘积与反射公式，但**没有把竖条衰减写成乘积形式**可直接引用的定理。
凡是既要 `|Γ(σ+it)|` 在 `t` 上一致、又要 `σ` 依赖显式（换序、积分、误差项估计）的论证，都得先补这一步。

### 证明路线（五步链条）

1. **有限层**（`GammaSeq_normSq_eq`）：复序列 `Γ_n` 的模平方 = 实序列平方 × 单因子乘积 `∏ (σ+j)²/((σ+j)²+y²)`。
   走 `Complex.normSq_add_mul_I` 与 `map_prod`，把虚部整体吸收进分母的 `+y²`。
2. **极限层**（`normSq_Gamma_strip_eq`）：两边各自 `Tendsto`，用 `tendsto_nhds_unique` 对上；
   右端乘积的可乘性由 `1 − (σ+n)²/((σ+n)²+y²) = y²/((σ+n)²+y²)` 的可和性给出
   （`multipliable_one_sub_of_summable` + `Real.summable_one_div_nat_add_rpow`）。
3. **`σ = 1` 的闭式**（`tprod_stripFactor_one`）：把反射公式用在 `z = i t` 处，
   左端化成 `−z·|Γ(z)|²`，右端用 `sin(πz) = sinh(π t)·i` 纯虚化，取模即得 `π t / sinh(π t)`。
4. **`σ`-单调**（`sq_Gamma_le_pi` + `tprod_stripFactor_mono`）：中心值用 `(0,1]` 上 `Γ` 的严格递减性
   压到 `Γ(1/2)² = π`；乘积用「`u ↦ u/(u+y²)` 单调 + 逐项比较 + 对项数归纳」。
5. **合成**（`normSq_Gamma_strip_le`）：`|Γ(σ+iy)|² ≤ π² |y|/sinh(π|y|)`，再用
   `x/sinh x ≤ (1+2x)e^{−x}`（等价于 `1+2x ≤ e^{2x}`）收尾。

## 证明规模与核验

| 文件 | 行数 | 备注 |
|---|---|---|
| `lean/GoldbachCircleToolkit/GammaStripDecayKit.lean` | 371 | 7 条公开 + 7 条 private，0 `sorry` |
| `lean/Examples/GammaStripDecayKitDemo.lean` | 21 | 端到端调用两条主结论 |

- **公理**：`#print axioms` 实测只有 `propext`、`Classical.choice`、`Quot.sound`（对 `normSq_Gamma_strip_le` 与 `normSq_Gamma_strip_eq` 各查一次）。
- **本地验证**：模块 `lake env lean` exit 0（32.7 s）；Demo exit 0（28.8 s）。Lean 4.36.0，Mathlib 按 `lake-manifest.json` 锁定。
- **复现**（Demo 要 import 模块，先把 olean 放到 `LEAN_PATH`；`lake env` 会把已有 `LEAN_PATH` 接在末尾）：
  ```
  $env:LEAN_PATH = "<abs>/build"
  cd <goldbach-work>/lean
  lake env lean -o "<abs>/build/GoldbachCircleToolkit/GammaStripDecayKit.olean" -R "<abs>/lean" "<abs>/lean/GoldbachCircleToolkit/GammaStripDecayKit.lean"
  lake env lean -R "<abs>/lean" "<abs>/lean/Examples/GammaStripDecayKitDemo.lean"
  ```
- **静态守卫**：无 `sorry`、无双引号、无 `«»`、无 `%` 相邻、无 `native_decide`/`bv_decide`、无 `attribute`、无 `set_option`、无 `axiom`/`opaque`/`unsafe`。

## 搬运说明（本模块与源文件的关系）

正文 348 行**逐字**来自本仓 `Conjectures/GammaStrip/GammaStripDecay.lean`，本次只做三处纯包装改动：
文件头块注释、外包 `namespace GoldbachCircleToolkit`、`import` 只留 `Mathlib`。
`_mk.py` 内置断言：剥掉这三处改动后逐行 `==` 原文（348 行全等，exit 0）。
行尾统一为 LF（源文件是 CRLF，行内文字不变），与 toolkit 仓现有模块一致。

## 用法

```lean
import GoldbachCircleToolkit.GammaStripDecayKit

open GoldbachCircleToolkit
-- 一致衰减：normSq_Gamma_strip_le σ y h1 h2
-- 对中心线比较：normSq_Gamma_strip_le_gamma σ y hσ
-- 显式乘积展开（要拆分因子时）：normSq_Gamma_strip_eq σ y hσ
```
