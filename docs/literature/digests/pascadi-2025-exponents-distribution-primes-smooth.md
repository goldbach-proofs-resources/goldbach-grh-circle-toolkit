# 素数与光滑数在等差数列中的分布指数（Pascadi, 2025）

## 1. 元信息与适用定位

- **作者**：Alexandru Pascadi
- **年份 / 版本**：2025（`arXiv:2505.00653v2`，首版 2025-05-01，修订 2025-06-29，42 页；由 `arXiv:2404.04239v1` 拆分并新增应用）
- **定位**：无条件超越 Bombieri–Vinogradov 门槛 $\theta = 1/2$ 的最新自守谱/Kloosterman 路线代表作，也是本仓 `ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md` 与 `ROMANOFF_SIEVE_GL2_BARRIERS.md` 引用的孪生素数筛法常数 $\lambda = 3.2$ 来源。

## 2. 核心问题与一页导读

Bombieri–Vinogradov 定理给出素数在等差数列中的一般分布指数 $\theta = 1/2$。通过 Bombieri–Friedlander–Iwaniec、Maynard、Drappeau 与 Lichtman 等人的工作，对特殊可分解权可将分布指数推过 $1/2$，但此前达到 $\theta = 5/8$ 往往依赖 Selberg 特征值猜想（排除例外 Maass 尖点形式）。本文结合 Pascadi 对加性结构序列的例外 Maass 形式大筛不等式与 Watt 对乘性结构序列的结果，**无条件**证明三因子可分解权素数与光滑数在等差数列中的分布指数达到 $x^{5/8 - o(1)}$，并改善了线性筛一般可分解权的分布指数。

## 3. 核心结论清单

| 结果 | 条件与结论 | 说明 |
| --- | --- | --- |
| 素数三因子可分解权分布指数 | 无条件（不依赖 Selberg 特征值猜想），素数配合三因子可分解权（triply-well-factorable weights）在模数 $q \le x^{5/8 - o(1)}$ 上平均等分布 | 消除了 Lichtman 与作者先前工作中对 Selberg 特征值猜想的依赖 |
| 光滑数分布指数 | 无条件，光滑数在等差数列中的分布指数达 $x^{5/8 - o(1)}$ | 依赖乘性结构序列的 Watt 型估计 |
| 线性筛与孪生素数应用 | 改善了线性筛可分解权的分布指数，导出改进的孪生素数计数上界（对应 $\lambda = 2/\theta = 3.2$）与连续光滑数计数上界 | 与本仓 Romanoff 障碍分析（$\lambda = 3.2 > 2.6534$）直接衔接 |

## 4. 核心证明思路与工具库关联

- **谱大筛分工**：对加性结构序列采用 Pascadi 自己的例外 Maass 形式大筛不等式，对乘性结构序列调用 Watt 的对应结果，从而在不使用 Selberg 特征值猜想的情况下控制谱理论例外特征值贡献。
- **与本仓模块的联系**：可直接对照 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`DIHybridLargeSieveKit.lean`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean)、[`SelbergSieveKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 以及 [`ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md`](../../research/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md)（Part V）。

## 5. 已知边界与排雷警示

1. $\theta = 5/8$ 需要**三因子可分解权**（或光滑数结构），不可当作对任意模数或任意权重的 Elliott–Halberstam 替代品使用。
2. 误差项非有效（含隐含 Siegel–Walfisz 常数），不能直接用于显式有限区间数值验证。
3. 即使 $\theta = 5/8$ 给出孪生素数上界常数 $\lambda = 3.2$，仍未突破奇偶屏障 B01，也高于 Romanoff 局部奇模加权 Cauchy–Schwarz 跨越 $1/3$ 所需的 $\lambda < 2.6534$。

## 纸笔核查记录

**2026-12-09 · ClaydenPyridine-antigravity**。基于官方 arXiv Atom API（`2505.00653v2`）元数据、摘要及与本仓既有障碍文档的交叉复核。

| 检查项 | 结论与依据 |
| --- | --- |
| 量词与一致性 | CAVEAT。三因子可分解权与光滑数的具体余项参数及 $o(1)$ 依赖关系需在正式引用前核对全文定理陈述。 |
| 对数与端点 | PASS。$\theta = 5/8 = 0.625$ 严格超过 Bombieri–Vinogradov 门槛 $1/2$（余量 $1/8$）。 |
| 符号与奇偶 | PASS。上界筛常数换算 $\lambda = 2/\theta = 2/(5/8) = 16/5 = 3.2$ 精确无误，仍严格大于 Hardy–Littlewood 猜测值 $1$。 |
| 有效性 | PASS。已明确标注 `constants_effective: false`。 |
| 循环与隐藏假设 | PASS。明确无条件，已彻底移除 Selberg 特征值猜想假设。 |
| 尺度与边界 | PASS。$5/8 > 1/2$ 与光滑数/素数双线性分解尺度匹配，并区分了三因子可分解权与一般可分解权。 |
| 引用与勘误 | CAVEAT。系由 `2404.04239v1` 拆分而来的未评审 42 页预印本，后续应跟踪期刊接收版本。 |
| 数值或形式化证据 | CAVEAT。仅完成元数据核验与 $\lambda = 2/(5/8) = 3.2$ 代数复核，尚无独立 Lean 形式化。 |

## 7. 原文获取指引

- 官方摘要与 PDF：[arXiv:2505.00653](https://arxiv.org/abs/2505.00653) · [PDF](https://arxiv.org/pdf/2505.00653.pdf) · [LaTeX 源码](https://arxiv.org/e-print/2505.00653)
