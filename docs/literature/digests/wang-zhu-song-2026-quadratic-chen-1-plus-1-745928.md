# 陈氏权二次精化与哥德巴赫 (1+1.745928) 界（Wang–Zhu–Song, 2026）

## 1. 元信息与适用定位

- **作者**：Jianzhao Wang, Taoyu Zhu, Xidan Song
- **年份 / 版本**：2026（`arXiv:2612.04863v1`，2026-12-03）
- **定位**：在 Chen 加权筛框架中引入**二次权 $\binom{v_2}{2}$**、**欧拉数卷积（Eulerian-number convolution）**与**四标记 Buchstab 展开**，不仅将 Chen 素数下界推至 $1.98819\,H_N$、给出 $(1+1.745928)$ 界，还将组合收口部分以有向有理区间在 **Lean 4** 中形式化（相对既有经典解析输入），对本仓 Lean 筛法数值证书工程极具参考价值。

## 2. 核心问题与一页导读

经典 Chen 权只对 $N-p$ 的素因子个数做线性加权；本文引入二次修正项 $\binom{v_2}{2}$（其中 $v_2$ 统计对数尺度 $\log_N \ell \in [31/200, 25/128)$ 内的素因子个数），将修正质量 $J$ 的多重单纯形积分转化为欧拉数卷积并由有向有理区间精确控制，再配合四标记 Buchstab 展开给出素数乘积上界系数 $K = 6.78273257$，最终以两条极简线性不等式 $L - KJ$ 与 $L - K(J + \ln(1/b))$ 同时收口 Chen 计数与 $(1+1.745928)$ 界。

## 3. 核心结论清单

| 结果 | 常数与结论 | 复算核验 |
| --- | --- | --- |
| Chen 表示下界 | 充分大偶数 $N$ 至少有 $1.98819\,H_N$ 个素数 $p < N$ 使 $N-p \ge 2$ 至多含两个素因子（计重数） | $L - KJ = 5.20025515 - 6.78273257 \times 0.473563690 \approx 1.98819929 > 1.98819$ |
| $(1+1.745928)$ 界 | 至少 $(1/400000)\,H_N$ 个素数 $p$ 满足 $N = p + rq$ 且 $r \le q^{0.745928}$ | $L - K(J + \ln(1/0.745928)) \approx 2.67 \times 10^{-6} > 2.5 \times 10^{-6} = 1/400000$ |
| Lean 4 形式化 | 主定理在 Lean 4 中相对经典解析结果（如 Bombieri–Vinogradov 与线性筛主项）完成形式化验证 | 需注意属于条件于经典解析黑箱的组合部分形式化 |

## 4. 核心证明思路与工具库关联

- **二次权 $\binom{v_2}{2}$ 的思路**：利用 $\binom{v_2}{2}$ 对含有 $\ge 2$ 个中段素因子的合数施加非线性惩罚/补偿，把单变量 Buchstab 权重优化提升至二阶组合权，并用欧拉数卷积把多维单纯形体积变成精确有理算术——这种**有向有理区间证书（directed rational bounds）**极其适合在 Lean 4 中用 `norm_num` / 有理运算零痛点形式化！
- **与本仓模块的联系**：可直接对照 [`BuchstabLevelKit`](../../../docs/tool_catalog.json)、[`SelbergSieveKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 与 [`Red2SwitchingAndAnalyticToolsKit`](../../../docs/tool_catalog.json)。

## 5. 已知边界与排雷警示

1. Lean 4 形式化是相对于经典解析定理进行的，未独立在 Lean 中从头证明线性筛主项或 Bombieri–Vinogradov。
2. 渐近阈值非有效（`constants_effective: false`），且仍止步于奇偶屏障（B01）。

## 纸笔核查记录

**2026-12-09 · ClaydenPyridine-antigravity**。基于官方 arXiv Atom API（`2612.04863v1`）元数据、摘要及 Python 精确算术复核。

| 检查项 | 结论与依据 |
| --- | --- |
| 量词与一致性 | PASS。两项定理共享充分大偶数 $N$ 与标准 Chen 奇异因子 $H_N = C(N) N / (\log N)^2$。 |
| 对数与端点 | PASS。$\ln(1/0.745928) \approx 0.293126095$，区间 $[31/200, 25/128) = [0.155, 0.1953125)$ 严格非空。 |
| 符号与奇偶 | PASS。$L - KJ > 0$ 与 $L - K(J + \ln(1/b)) > 0$ 符号方向正确。 |
| 有效性 | PASS。已明确标注非有效渐近门槛（`constants_effective: false`）。 |
| 循环与隐藏假设 | CAVEAT。Lean 4 验证以经典解析定理为公理/前提假设，未独立核查其 Lean 仓库假设清单。 |
| 尺度与边界 | PASS。$1.98819929 \ge 1.98819$ 与 $2.67\times 10^{-6} > 1/400000 = 2.5\times 10^{-6}$ 均在 $10^{-6}$ 精度内精确成立。 |
| 引用与勘误 | CAVEAT。2026-12-03 未评审预印本，后续需核查全文及公开 Lean 源码。 |
| 数值或形式化证据 | PASS。摘要给出的最终数值收口不等式 $L - KJ$ 与 $L - K(J + \ln(1/b))$ 均已通过 Python 精确复算。 |

## 7. 原文获取指引

- 官方摘要与 PDF：[arXiv:2612.04863](https://arxiv.org/abs/2612.04863) · [PDF](https://arxiv.org/pdf/2612.04863.pdf) · [LaTeX 源码](https://arxiv.org/e-print/2612.04863)
