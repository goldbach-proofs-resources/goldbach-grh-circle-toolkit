# HyperbolicMajorArcBourgainKit

**性质**：独立原创的纯 Mathlib 模块（非改编）。复用仓库主干 [`ArithmeticDivisorConstantsKit`](../../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean) 中的除数亚多项式界 `divisor_card_le_rpow` / `divisor_card_pow_le_rpow`，其余全部定义与证明均独立形式化。
**许可**：Apache-2.0（见 [LICENSE](../../LICENSE)）。
**作者**：`han-gong`

[模块](../../lean/GoldbachCircleToolkit/HyperbolicMajorArcBourgainKit.lean) · [示例](../../lean/Examples/HyperbolicMajorArcBourgainKitDemo.lean) · [目录条目](../catalog.d/HyperbolicMajorArcBourgainKit.json) · [许可](../../LICENSE)

## 一、核心定理与数学内容

本模块面向任意整系数三次多项式 $P \in \mathbb{Z}[X]$（$\deg P = 3$）、任意子集 $A \subseteq [1, M]$ 与任意 $M^{-3}$-分离频点集 $\mathcal{R} \subset [0, 1)$，提供完整可复用的双曲主弧大筛与 Bourgain 临界 $L^6$ 大值工具链：

1. **$TT^*$ 大值对偶与双曲主弧团界**：
   - `tt_star_bound`：$(|\mathcal{R}| \lambda)^2 \le |A| \sum_{\alpha,\beta \in \mathcal{R}} \left|\sum_{n=1}^M e((\alpha-\beta) P(n))\right|$。
   - `hyperbolic_major_arc_clique_bound`：当 $1 \le Q$、$16 Q^3 \le M^3$ 且 $\mathcal{R}$ 中两两之差均落入双曲主弧 `inHypArc M Q` 时，初等套筒估计给出 $|\mathcal{R}| \le 10 Q$。
2. **完全区间三次 Weyl 界与双曲主弧外衰减**：
   - `cubic_weyl_twice_diff`、`linCap_rational_sum_bound`（Vaughan 引理 2.2 形式）、`cubic_weyl_fourth_pow`、`cubic_weyl_outside_hypArc`（$M^{1+\varepsilon} Q^{-1/4}$）、`cubic_weyl_minor_arc`（$M^{3/4+\varepsilon}$）。
3. **Fejér 大筛双曲主弧加权核与 Bourgain 临界 $p = 3$ 大值估计**：
   - `hyperbolic_major_arc_edge_bound` / `hyperbolic_major_arc_edge_bound_eps`：紧的分离大筛边数界 $O(D(|\mathcal{R}| Q + |\mathcal{R}|^2 Q^2 / M^3))$。
   - `weighted_major_arc_kernel_general`：任意 $\gamma \in (0, 1)$ 的加权双曲主弧核 $\sum_{\alpha,\beta \in \mathcal{R}} W_\gamma(\alpha - \beta) \ll_\gamma D(|\mathcal{R}| Q^{1-\gamma} + |\mathcal{R}|^2 Q^{2-\gamma} / M^3)$。
   - `weighted_major_arc_kernel_cubic` / `_small_set` / `_eps` 与 `tt_star_bourgain_large_values`：在临界指数 $\gamma = 1/3$ 下推出 Bourgain 1993 临界 $L^6$ 大值界 $|\mathcal{R}| \lambda^6 \ll (B D)^3 Z^3 M^3$。
4. **全局三次 Weyl 双曲包络与无条件 $TT^*$ Weyl 大值界**：
   - `cubic_weyl_hypArcWeight_envelope`：对全体 $\theta \in \mathbb{R}$ 成立的全局逐点包络 $|S_P(\theta)| \ll_\varepsilon M^{1+\varepsilon} (W_{1/4}(\theta) + Q_{\max}^{-1/4})$。
   - `tt_star_weyl_large_values`：将全局包络与 $\gamma = 1/4$ 加权核接入 $TT^*$ 的无条件大值估计。
5. **奇偶网格最大采样连续-离散 $L^6$ 桥接**：
   - `odd_even_grid_max_sampling`、`dyadic_l6_sum_le`、`continuous_high_amp_l6_bridge`：将 $[0,1)$ 均分并在偶/奇单元取极大点，零对数损失地把任意离散 $M^{-3}$-分离 $L^6$ 大值界转化为连续高幅八阶矩积分界。
   - `continuous_high_amp_bourgain_z5` / `continuous_high_amp_bourgain_z5_eps`：在 $W_{1/3}$ 包络下直接得到高幅八阶矩 $\int_{|K_A| > \lambda_{\mathrm{thr}}} |K_A|^8 \ll_\varepsilon M^\varepsilon |A|^5$。

## 二、复用与去重说明

- 直接复用了仓库主干 `GoldbachCircleToolkit.ArithmeticDivisorConstantsKit` 的 `divisor_card_le_rpow` 与 `divisor_card_pow_le_rpow`。
- 所有定义与公开定理封装于独立命名空间 `GoldbachCircleToolkit.HyperbolicMajorArcBourgain`，低层辅助引理（`distInt`、`linCap`、调和和、单步 Weyl 差分等）均设为 `private`，避免与主干已有模块重名或重复。

## 三、模型与工具声明

- 生成模型：Gemini / Antigravity agent（由提交者 `han-gong` 指导研究与形式化并核验）
- Harness：Antigravity CLI
- 人工复核范围：提交者核验了全部公开定理陈述、依赖边界、无开放任务剧透，并运行本地确定性门禁（`main_guard.py`、`check_tool_catalog.py`、`check_links.py`、`unittest`、`ci_pr_gate.py` 含锁定 Lean 4.36.0 编译、纯内核公理审计与 `leanchecker -v` 重放）。

## 四、边界声明

- 本模块全部定理为纯 Mathlib 无条件数学结论（只依赖 `[propext, Classical.choice, Quot.sound]`）；其中 `tt_star_bourgain_large_values` 与 `continuous_high_amp_bourgain_z5` 以显式假设形式接收点态 $\gamma = 1/3$ 包络，不声称无条件证明了对应猜想，也不含任何开放平台任务的证明剧透。
