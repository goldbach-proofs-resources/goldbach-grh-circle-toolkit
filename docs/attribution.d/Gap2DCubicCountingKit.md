# Gap2DCubicCountingKit

**性质**：独立原创的纯 Mathlib 模块（非改编）。复用仓库主干 [`ArithmeticDivisorConstantsKit`](../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean) 的除数亚多项式界以及 [`CubicPairSumFiberKit`](../../lean/GoldbachCircleToolkit/CubicPairSumFiberKit.lean) 的三次二元和纤维界 `cubic_pair_sum_fiber_le`，其余全部定义与证明均独立形式化。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**作者**：`han-gong`

[模块](../../lean/GoldbachCircleToolkit/Gap2DCubicCountingKit.lean) · [示例](../../lean/Examples/Gap2DCubicCountingKitDemo.lean) · [目录条目](../catalog.d/Gap2DCubicCountingKit.json) · [许可](../../LICENSE)

## 一、核心定理与数学内容

本模块提供 1D 等差数列与 2D 广义等差数列（GAP）中立方数计数、倍增原像界、阈值突破等价性与定量矩障碍的完整纯 Mathlib 形式化：

1. **三次四阶矩能量桥接**：
   - `cubic_fourth_moment_le`：由主干 `CubicPairSumFiberKit.cubic_pair_sum_fiber_le` 按左对纤维求和，直接推出任意整系数三次多项式 $P$ 与 $S \subseteq [1, M]$ 的 $r_4(0) \le K M^\varepsilon |S|^2$。
2. **1D 等差数列立方数计数**：
   - `ap_cubes_interval_card_le`、`ap_cubes_card_le`、`ap_cubes_range_card_le`：通过素数幂模下的三次根计数与 CRT 结合 $3^{\omega(q)} \le \tau(q)^2 \ll q^\varepsilon$，证明任意 $1 \le q \le M^3$ 下落入长度为 $M$ 的 1D 等差数列的 $[1, M]$ 立方数至多 $O_\varepsilon(M^{1/3+\varepsilon})$ 个。
3. **三次同余模数提升与 2D GAP 立方数计数**：
   - `cubic_cong_modulus_lower_bound`：对任意 $q \ge 1$ 与 $a \in \mathbb{Z}$，给出满足 $q \mid n^3 - a$ 的解集可被至多 $3^{\omega(q)}$ 个模 $q'$ 的同余类覆盖，且 $q^3 \le (q')^3 \cdot \gcd(q, \dots)^2$。
   - `gap2d_cubes_bound` 与 `gap2d_cubes_sqrt_bound`：对体积 $L_1 L_2 \le M$、步长 $1 \le |q_1|, |q_2| \le M^3$ 的任意 2D GAP，证明 $|\{n \in [1, M] : n^3 \in \mathrm{gap2D}(c, q_1, q_2, L_1, L_2)\}| \ll_\varepsilon M^\varepsilon (\min(L_1, L_2) + M^{1/3}) \ll_\varepsilon M^{1/2+\varepsilon}$。
4. **倍增原像界与 2D GAP 立方/立方差突破 $1/2$ 指数的精确等价性**：
   - `doubling_cubic_preimage_bound`：对任意整系数三次 $P$ 与满足 $|G+G| \le K M$ 的有限集 $G \subset \mathbb{Z}$，有 $|\{n \in [1, M] : P(n) \in G\}| \ll_{P,\varepsilon} K^{1/2} M^{1/2+\varepsilon}$。
   - `gap2d_cube_diffs_bound`：非平衡 2D GAP 中立方差 $A^3 - A^3$ 的无条件排除界。
   - `gap2d_cubes_iff_diffs`：证明 `Gap2DCubicPowerSaving ↔ Gap2DCubeDiffPowerSaving`——在 2D GAP 立方数中把 $M^{1/2}$ 指数压低任意 $\eta > 0$，与在 $|A| \le M^{1/2}$ 的立方差 $A^3 - A^3$ 中把 $M^1$ 指数压低任意 $\eta' > 0$ 逻辑等价。
5. **定量锐性与元障碍定理**：
   - `meta_barrier_c1_squares_explicit` / `meta_barrier_c1_squares`：显式缩放平方相位 $\varphi(n) = m n^2$ 在 $[1, Z]$ 上同时满足四阶矩 $r_4(0) \ll_\varepsilon Z^{2+\varepsilon}$ 与八阶矩 $\ge \frac{1}{4} Z^6$，说明任何仅依赖 $I_4 \ll Z^{2+\varepsilon}$ 的黑盒论证无法压过 $Z^6$。
   - `meta_barrier_c2_full_interval_lower`：对任意整系数三次 $P$ 与 $M \ge 2$，满区间八阶矩满足 $\int_0^1 |\sum_{n=1}^M e(P(n)t)|^8 dt \ge c_P M^5$。

## 二、复用与去重说明

- 直接复用主干 `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit` 与 `GoldbachCircleToolkit.CubicPairSumFiberKit`，未复制任何上游任务的适配代码。
- 全部公开声明封装于独立命名空间 `GoldbachCircleToolkit.Gap2DCubicCounting`，不与主干现有模块产生命名或定理重叠。

## 三、模型与工具声明

- 生成模型：Gemini / Antigravity agent（由提交者 `han-gong` 指导研究与形式化并核验）
- Harness：Antigravity CLI
- 人工复核范围：提交者核验了全部公开定理陈述、依赖边界、无开放任务剧透，并运行本地确定性门禁（`main_guard.py`、`check_tool_catalog.py`、`check_links.py`、`unittest`、`ci_pr_gate.py` 含锁定 Lean 4.36.0 编译、纯内核公理审计与 `leanchecker -v` 重放）。

## 四、边界声明

- 本模块全部结论均为纯 Mathlib 无条件定理（仅依赖 `[propext, Classical.choice, Quot.sound]`）；`Gap2DCubicPowerSaving` 与 `Gap2DCubeDiffPowerSaving` 是开放幂次节约命题的形式化定义，模块仅证明二者的逻辑等价性，不声称证明其中任一命题。
