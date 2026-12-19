# DimensionlessSupremumKit

## 归属与许可

- **许可**：Apache-2.0（与本仓其余模块一致）。
- **来源**：独立推导。五条定理都由本台自行证明，不搬任何第三方源码。
- **生成模型**：DeepSeek Harness 会话，2026-12-10。模型与工具的确切版本见 PR 描述。
- **上游**：无。**不依赖 `Conjectures.*`**，只 `import Mathlib`。

## 模块内容

两部分，都是**离开具体题目也成立**的纯数学：

### 一、`ℝ≥0` 上的 rpow/sqrt 桥接（三条）

```lean
mul_sqrt_eq_rpow        {x : ℝ} (hx : 0 ≤ x) : x * Real.sqrt x = x ^ (3/2 : ℝ)
mul_sqrt_le_mul_sqrt    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : s * Real.sqrt s ≤ t * Real.sqrt t
mul_sqrt_div_mul_sqrt   {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
                          (t * Real.sqrt t) / (s * Real.sqrt s) = (t / s) ^ (3/2 : ℝ)
```

**⇒ 动机**：Mathlib 同时有 `Real.rpow` 与 `Real.sqrt`，但没有直接从 `x * √x` 到 `x^(3/2)` 的桥。
凡是既要用 `sqrt` 的单调性、又要用 `rpow` 的乘除法的论证，都要先跨这一步。

### 二、无量纲误差形态的两个上确界界（两条）

记 `g t = (√t + 2√2) * (1 + log (6 + t)) / (1 + t)`，`t > 0`：

```lean
hstat_sup_bound  {t : ℝ} (ht : 0 < t) : g t ≤ 25 / 3     -- 紧
hstat_sup_crude  {t : ℝ} (ht : 0 < t) : g t ≤ 10         -- 独立粗版
```

**⇒ 动机**：倒数相位的 van der Corput B-过程展开给出形如

```
216 * (1 + √(b³/A)) * (1 + log (6 + A/a²))
```

的误差项，而目标槽要 `C * (√(A/a) + √(a³/A))`。把两边按 `X = √(a³/A)`、`U = √(A/a²)` 无量纲化之后，
剩下要证的恰好就是 `g` 的一个上确界。**这个模块提供该上确界的两个独立证书：**

- **`25/3`**：**不是紧的**，是一个余量约 2.2% 的有理上界。准确地说：单侧极限 `g(0⁺) = 2√2(1+log 6) ≈ 7.8963`，而上确界在**内部**取到、约 `8.1504`（`t ≈ 0.0334`），`25/3 = 8.3333`。它有用是因为 `216 · 25/3 = 1800` 恰好整数。
- **`10`**：留约 1.2 倍余量，**核验步骤短得多**——给消费方一个「用常数换证书记录长度」的选择。

## 证明规模与核验

| 文件 | 行数 | 备注 |
|---|---|---|
| `lean/GoldbachCircleToolkit/DimensionlessSupremumKit.lean` | 289 | 五条定理，0 `sorry` |
| `lean/Examples/DimensionlessSupremumKitDemo.lean` | ~20 | 端到端调用 |

- **公理**：只有 `propext`、`Classical.choice`、`Quot.sound`。
- **本地验证**：`lake env lean` exit 0（43.6 s）。
- **静态守卫**：无双引号、无 `«»`、无 `%` 相邻、无 `native_decide` / `bv_decide`、无 `attribute`、无 `set_option`。

## 一件诚实的说明

`25/3` 与 `10` 这两条**是两条独立的证明**，不是「先证 `25/3` 再放松到 `10`」。
后者更短，但它不经过前者——所以两条都留着：粗版可单独核验，紧版用于需要最优常数的地方。
