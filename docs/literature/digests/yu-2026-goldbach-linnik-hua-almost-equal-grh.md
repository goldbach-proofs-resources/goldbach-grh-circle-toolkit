# GRH 下几乎相等素数的 Goldbach–Linnik 与二元 Hua–Goldbach 问题（Hao Yu, 2026）

## 1. 元信息与适用定位

- **作者**：Hao Yu
- **年份 / 版本**：2026（`arXiv:2612.07562v1`，2026-12-04）
- **定位**：直接处于本仓 `goldbach-binary` + `linnik-binary-shifts` + `grh` 三大核心域交汇处，用短区间圆法与转移矩阵大值估计系统处理了**几乎相等素数**（$|p_i - N| \le N^\theta,\; 1/2 < \theta \le 1$）的 Goldbach–Linnik 与二元 Hua–Goldbach 稀疏逼近。

## 2. 核心问题与一页导读

传统 Goldbach–Linnik 问题（如 Pintz–Ruzsa、Heath-Brown–Puchta、Li–Liu 6 幂）允许素数 $p_1, p_2$ 遍布整个 $[1, 2N]$。本文要求 $p_1, p_2$ 集中在 $N$ 附近的短区间 $|p_i - N| \le N^\theta$（$1/2 < \theta \le 1$），并同时考察两种稀疏附加项：（i）$K$ 个 2 的幂次 $2^{\nu_1}+\dots+2^{\nu_K}$（$2^{\nu_j} \le N^\theta$）；（ii）单个素数高次幂 $(2p_3)^k$（$k \ge 2,\; p_3 \le N^{\theta/k}$）。

## 3. 核心结论清单

| 结果 | 假设与参数范围 | 核心结论 |
| --- | --- | --- |
| 短区间 Goldbach–Linnik | GRH（常数有效），$1/2 < \theta \le 1$ | 存在显式 $K(\theta)$ 使每个充分大偶数 $2N$ 至少有 $\gg_\theta N^\theta (\log N)^{K(\theta)-2}$ 组几乎相等素数表示（如 $K(1)\le 10$，$K(0.8)\le 17$，$K(0.6)\le 62$） |
| 奇素数幂同余变体 | GRH，$q_0 \le N^\delta$ 为奇素数幂 | 支持 $p_1$ 落在指定同余类，或在 $\operatorname{ord}_{q_0}(2)$ 较小时同时约束 $p_1, p_2$（此时幂次数 $K$ 随 $q_0$ 增长） |
| 几乎相等素数二元 Hua–Goldbach | GRH：$1/2 < \theta \le 1$（可带同余模 $q_0 \le N^{\delta_k(\theta)}$）；无条件：$7/12 < \theta \le 1$（无同余、常数非有效） | 给出 $2N = p_1 + p_2 + (2p_3)^k$（$k \ge 2$）的渐近公式；无条件次弧仅需对小素数 $p_3$ 使用 Hua 对数级节省 |

## 4. 核心证明思路与工具库关联

- **转移矩阵控制 $\sum_\nu e(2^\nu \alpha)$ 大值测度**：在短区间圆法次弧上，利用二进制展开的转移矩阵（transfer matrix）控制 $2$ 的幂次指数和的大值测度，从而直接给出显式 $K(\theta)$；而在二元 Hua–Goldbach 中，短区间主项规模为 $N^{\theta(1 + 1/k)}/(\log N)^3$，只需小素数 $p_3$ 的 Hua 对数级节省即可在 $7/12 < \theta \le 1$ 无条件压制次弧！
- **与本仓模块的联系**：直接关联 [`LinnikZeroDiagMajorantKit`](../../../docs/tool_catalog.json)、[`LINNIK_GRH_ROADMAP`](../../../docs/tool_catalog.json)、[`BinaryBridgeAndRecentGoldbachKit.lean`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean) 与 [`ArithProgCircleKit`](../../../docs/tool_catalog.json)。

## 5. 已知边界与排雷警示

1. **假设归属明确**：尽管摘要将 GRH 归因于 Alpöge–Claude 形式化证明，本仓仍将 GRH 依赖结果与无条件结果（$7/12 < \theta \le 1$ 的二元 Hua–Goldbach）严格分开标注。
2. **短区间阈值刚性**：GRH 下停在 $\theta > 1/2$（短区间宽度 $N^\theta \gg N^{1/2}$，对应 `B09-grh-pointwise-single-log-gap`）；无条件停在 Huxley 门槛 $\theta > 7/12$，两者均与经典短区间素数分布界严格一致。
3. **未进一步优化的 $K(\theta)$**：$K(1) \le 10$ 弱于全区间 GRH 已知的 7 幂/6 幂（作者明确说明未进一步优化，重点在短区间统一框架与显式转移矩阵方法）。

## 纸笔核查记录

**2026-12-09 · ClaydenPyridine-antigravity**。基于官方 arXiv Atom API（`2612.07562v1`）元数据与摘要核查。

| 检查项 | 结论与依据 |
| --- | --- |
| 量词与一致性 | PASS。清晰区分 GRH 有效常数情形（$1/2 < \theta \le 1$）与无条件非有效情形（$7/12 < \theta \le 1$）。 |
| 对数与端点 | CAVEAT。$K(\theta)$ 随 $\theta \to 1/2^+$ 增长（$10 \to 17 \to 62$）趋势合理，但转移矩阵谱半径与具体常数推导需待核查原文。 |
| 符号与奇偶 | PASS。$2N = p_1 + p_2 + (2p_3)^k$ 中 $(2p_3)^k$ 恒为偶数，保持奇偶相容性。 |
| 有效性 | PASS。摘要明确区分 GRH 情形常数全部有效、无条件 $7/12 < \theta \le 1$ 情形常数非有效。 |
| 循环与隐藏假设 | CAVEAT。摘要视 Alpöge–Claude GRH 为已知定理，本条目在 `hypotheses` 中仍显式保留 `grh` 标记以维持清晰依赖边界。 |
| 尺度与边界 | PASS。主项量级 $N^\theta (\log N)^{K(\theta)-2}$ 与 $|p_i - N| \le N^\theta$、$2^{\nu_j} \le N^\theta$ 下的期望密度完全匹配；GRH 门槛 $1/2$ 与无条件 Huxley 门槛 $7/12$ 均精确吻合。 |
| 引用与勘误 | CAVEAT。2026-12-04 未评审 v1 预印本，需跟踪修订版本。 |
| 数值或形式化证据 | CAVEAT。仅完成元数据、奇偶与量级尺度复核，未重算转移矩阵数值表。 |

## 7. 原文获取指引

- 官方摘要与 PDF：[arXiv:2612.07562](https://arxiv.org/abs/2612.07562) · [PDF](https://arxiv.org/pdf/2612.07562.pdf) · [LaTeX 源码](https://arxiv.org/e-print/2612.07562)
