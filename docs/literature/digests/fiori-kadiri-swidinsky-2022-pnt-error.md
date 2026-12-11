# Sharper bounds for the error term in the prime number theorem (`fiori-kadiri-swidinsky-2022-pnt-error`)

## 1. 元信息与适用定位

- **规范 ID**：`fiori-kadiri-swidinsky-2022-pnt-error`（保留队列规范 ID 中的预印本年份 `2022`，正式发表于 `2023`）
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Andrew Fiori, Habiba Kadiri, Joshua Swidinsky，*Research in Number Theory* **9**(3), Art. 63 (2023)（`DOI: 10.1007/s40993-023-00454-w` · `arXiv:2206.12557`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（FKS 显式 $\psi(x)$ 论文的同行评审姊妹篇，给出 $\psi \to \theta \to \pi$ 的最锐无条件转换定理与全局 $|\pi(x) - \mathrm{Li}(x)|$ 闭式界；Python 独立验证 $x \in \{2, 10, 10^2, 10^3, 10^4, 10^5\}$ 全部严格满足全局界，并捕获全局闭式直到 $\log x_0 = 124.518074$ 即 $x_0 \approx 10^{54.08}$ 才低于主项 $x/\log x$）
- **核心假设**：无条件（`unconditional`），输入依赖有限 RH 数值验证（`finite-rh`，Platt–Trudgian $H_0 = 3\cdot 10^{12}$）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块**：[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevThetaKit`](../../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean)、[`ExplicitApThetaTailBudgetKit`](../../../lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean)

## 2. 核心问题与一页导读

本文是 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)（`arXiv:2204.02588`，*JMAA* 527, 2023）的直接姊妹篇。前文利用改进的显式零点密度估计与 Platt–Trudgian 有限 RH 验证给出了最锐的显式 $|\psi(x) - x|$ 上界；本文则系统建立将 $\psi(x)$ 渐近型与分段数值型误差界**几乎无损地转换为 $\theta(x)$ 与 $\pi(x) - \mathrm{Li}(x)$ 显式界**的精细分部求和与素数幂修正工具。由此首次证得覆盖全体 $x \ge 2$ 的紧致全局闭式界
$$|\pi(x) - \mathrm{Li}(x)| \le 9.2211\, x\sqrt{\log x}\exp\!\left(-0.8476\sqrt{\log x}\right),$$
同时对超大范围 $x \le \exp(1.8 \times 10^9)$ 给出迄今最锐的分段数值界表格。

## 3. 可复用定理与引理清单

1. **$\psi \to \theta \to \pi$ 显式转换框架**：通过精细拆分 $\psi(x) - \theta(x)$ 的素数幂项（$p^2, p^3, \dots$）与分部求和
   $$\pi(x) - \mathrm{Li}(x) = \frac{\theta(x) - x}{\log x} + \int_{x_0}^{x} \frac{\theta(t) - t}{t(\log t)^2}\, dt + \text{const},$$
   把分段 $\psi(x)$ 误差界无损传递到 $\theta(x)$ 与 $\pi(x)$，直接对接本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 与 [`ChebyshevThetaKit`](../../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean)。
2. **全区间无条件闭式 PNT 误差界**：对一切 $x \ge 2$，
   $$|\pi(x) - \mathrm{Li}(x)| \le 9.2211\, x\sqrt{\log x}\exp\!\left(-0.8476\sqrt{\log x}\right).$$
3. **超大范围分段数值最锐界**：在 $x \le \exp(1.8 \times 10^9)$ 区间上给出分点数值表 $|\pi(x) - \mathrm{Li}(x)| \le \varepsilon_k\, x / (\log x)^k$ 及对应 $\theta(x)$ 界，显著紧于全局闭式包络。

## 4. 核心证明思路与形式化切入点

1. **为何需要两套工具（分段数值表 vs 全局闭式）**：全局闭式公式的指数因子 $\exp(-0.8476\sqrt{\log x})$ 在极大 $x$ 时占优，但在 $x \le 10^{54}$ 的工程区间内，前置因子 $9.2211\sqrt{\log x}$ 会使全局界远超主项 $\mathrm{Li}(x) \sim x/\log x$。Lean 4 形式化中小区间素数计数误差时，应将本文分段表与 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)、[`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md)、[`dusart-2010-explicit-primes`](./dusart-2010-explicit-primes.md) 拼接使用。
2. **本仓模块衔接**：本仓 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevThetaKit`](../../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean) 与 [`ExplicitApThetaTailBudgetKit`](../../../lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean) 提供了纯 Mathlib 的 $\psi$–$\theta$ 桥与分部求和框架，便于在 Lean 4 中落地本文转换引理。

## 5. 已知勘误、边界局限与排雷警示

- **中小 $x$ 区间全局闭式极松警示**：Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）实测精确求得全局包络与主项尺度 $x/\log x$ 的穿越点为 $L_0 = \log x_0 = 124.518074$，即 **$x_0 \approx 10^{54.08}$**（与姊妹篇 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) 的 $10^{54.06}$ 一致）。在 $x \le 10^{54}$ 上严禁直接套用全局闭式当作紧界，必须查阅本文分段数值表。
- **规范 ID 与出版年份说明**：预印本 `arXiv:2206.12557` 提交于 `2022-06-25`（队列规范 ID 保留 `2022`），正式期刊发表于 *Research in Number Theory* **9**(3), Art. 63 (`2023-09`)，故 L1 元数据 `year` 按正式发表年记为 `2023`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 纸笔与数值核查（`DOI 10.1007/s40993-023-00454-w` + `arXiv:2206.12557` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 精确素数筛与高阶分段 Simpson 积分检验）
- **核查范围声明**：本次核查基于 Crossref 正式出版元数据与 `arXiv:2206.12557` 摘要核对全区间主定理常数，并用 Python 精确计算 $\pi(x)$ 与分段 Simpson 积分 $\mathrm{Li}(x) = \int_2^x dt/\log t$（网格加密收敛误差 $< 10^{-11}$）验证 $x \in \{2, 10, 10^2, 10^3, 10^4, 10^5\}$ 及非平凡穿越点 $L_0$；**未逐格核验至 $\exp(1.8\times 10^9)$ 的全部印刷数值表行**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全局界明确覆盖全部 $x \ge 2$，分段数值界明确给出上限 $\exp(1.8\times 10^9)$；
  - `log_and_boundary_terms`: `PASS` — 实测 $x = 2$ 左端点（$\pi(2) = 1, \mathrm{Li}(2) = 0$）满足 $1.0000 < 7.5815$，无奇异端点失效；
  - `sign_and_parity`: `PASS` — 绝对值误差 $|\pi(x) - \mathrm{Li}(x)|$ 符号与双向包络无误；
  - `effectiveness_clarity`: `PASS` — 全部常数与区间端点完全显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 清晰衔接姊妹篇 `arXiv:2204.02588` 与 Platt–Trudgian (2021) 有限 RH 验证；
  - `scaling_edge_cases`: `CAVEAT` — 全局闭式包络在 $x < 10^{54.08}$（$\log x < 124.518074$）上大于主项尺度 $x/\log x$，须用分段表；
  - `citation_and_errata`: `CAVEAT` — 需留意预印本年 `2022` 与正式出版年 `2023` 差异，及与姊妹篇 `arXiv:2204.02588` 的配套版本锁定；
  - `empirical_or_formal_check`: `PASS` — Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - $x = 2$: $\pi(2) = 1$, $\mathrm{Li}(2) = 0.0000$, $|\pi - \mathrm{Li}| = 1.0000 < 7.5815$；
    - $x = 10$: $\pi(10) = 4$, $\mathrm{Li}(10) = 5.1204$, $|\pi - \mathrm{Li}| = 1.1204 < 38.6646$；
    - $x = 100$: $\pi(100) = 25$, $\mathrm{Li}(100) = 29.0810$, $|\pi - \mathrm{Li}| = 4.0810 < 320.9655$；
    - $x = 1{,}000$: $\pi = 168$, $\mathrm{Li} = 176.5645$, $|\pi - \mathrm{Li}| = 8.5645 < 2{,}611.9649$；
    - $x = 10{,}000$: $\pi = 1{,}229$, $\mathrm{Li} = 1{,}245.0921$, $|\pi - \mathrm{Li}| = 16.0921 < 21{,}368.1258$；
    - $x = 100{,}000$: $\pi = 9{,}592$, $\mathrm{Li} = 9{,}628.7638$, $|\pi - \mathrm{Li}| = 36.7638 < 176{,}343.4280$；
    - 全局包络与 $x/\log x$ 的非平凡穿越点：$L_0 = \log x_0 = 124.518074$（$x_0 \approx 10^{54.08}$）。

## 7. L3 正文与源码获取指引

- arXiv 官方页面与 LaTeX 源码：`https://arxiv.org/abs/2206.12557` · `https://arxiv.org/e-print/2206.12557`
- 官方出版商页面（*Research in Number Theory* DOI）：`https://doi.org/10.1007/s40993-023-00454-w`
- 姊妹篇对照：[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)
