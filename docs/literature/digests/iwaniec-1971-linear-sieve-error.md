# On the error term in the linear sieve (`iwaniec-1971-linear-sieve-error`)

## 1. 元信息与适用定位

- **规范 ID**：`iwaniec-1971-linear-sieve-error`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Henryk Iwaniec，*Acta Arithmetica* 19(1) (1971), 1–30（`DOI: 10.4064/aa-19-1-1-30` · `OpenAlex: W1576513656`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Rosser–Iwaniec 线性筛误差项理论的 1971 先驱长文，主定理已由 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 在 Lean 4 中零 `sorry` 形式化；**必须醒目警示**：原文 `[I71, Lemma 5]` 在区间 $[3, 5]$ 上的 $F(s)$ 存在经 Lean 4 与数值积分独立实证的印刷反号勘误！）
- **核心假设**：无条件（`unconditional`）；渐近常数均为存在性非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B04-eh-parity-shrink` · `BuchstabLevelKit`、`DWellFactorizationKit`、`SelbergSieveKit`、`FiniteSelbergKernelKit`

## 2. 核心问题与一页导读

在 1980 年推出划时代的良因子化双线性线性筛余项（[`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md)）之前九年，年仅二十四岁的 Henryk Iwaniec 于 1971 年发表了这篇 30 页先驱长文 `[I71]`，系统剖析了 Rosser 组合截断规则在线性筛（维数 $\kappa = 1$）筛限处的误差项结构。在 Jurkat–Richert (1965) 框架中，线性筛主项的相对余项通常停留在 $O((\log y)^{-1/14})$ 级别，而 Iwaniec 在本文中通过精巧的组合筛选权与延迟微分方程分析，将筛限处主项相对误差一举锐化至 $O(1 / \log y)$（Theorem 4），同时证明余项支集规模可压低至 $O(y / \log^2 y)$（Theorem 5），并顺带导出 Jacobsthal 覆盖函数上界 $C_0(r) \ll r^2 \log^2 r$ 的先驱框架。

2026 年，Jason Davies 在 Lean 4 形式化项目 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 中对本文全套主定理进行了零 `sorry` 机器证明，期间**捕获并修复了原发表论文 `[I71, Lemma 5]` 的一处真实印刷符号错误**，这一发现在本仓独立验证脚本中已获精确复证。

## 3. 核心定理、边界与定量结果

- **标准线性筛函数与 `[I71]` 残差归一化桥梁**：
  - 现代标准线性筛主项函数 $F_{\mathrm{std}}(s), f_{\mathrm{std}}(s)$ 满足初段闭式
    $$F_{\mathrm{std}}(s) = \frac{2e^\gamma}{s} \;\;(1 \le s \le 3), \qquad f_{\mathrm{std}}(s) = \frac{2e^\gamma \log(s-1)}{s} \;\;(2 \le s \le 4),$$
    以及延迟微分方程 $(s F_{\mathrm{std}}(s))' = f_{\mathrm{std}}(s-1)$（$s > 3$）与 $(s f_{\mathrm{std}}(s))' = F_{\mathrm{std}}(s-1)$（$s > 2$）。
  - 在 `[I71]` 记号中，Iwaniec 采用残差归一化
    $$F_{I71}(s) = s\bigl(F_{\mathrm{std}}(s) - 1\bigr), \qquad f_{I71}(s) = s\bigl(1 - f_{\mathrm{std}}(s)\bigr),$$
    由此在 $[2, 4]$ 上有 $f_{I71}(u) = u - 2e^\gamma \log(u-1) > 0$，而在 $(3, 5)$ 上精确满足延迟导数方程
    $$F_{I71}'(s) = -\frac{f_{I71}(s-1)}{s-1} < 0.$$
- **筛限处误差项锐化（Theorem 1–5）**：在线性筛正则性假设下，构造 Rosser–Iwaniec 组合截断筛权，给出主项函数 $F, f$ 匹配且主项相对误差达 $O(1/\log y)$（Theorem 4）、非零截断约数个数不超过 $O(y / \log^2 y)$（Theorem 5）的上下界，并给出 Buchstab 函数 $\omega(\infty) = e^{-\gamma}$ 与 Dickman $\varrho$ 渐近配对。
- **⚠️ `[I71, Lemma 5]` 印刷符号勘误的精确公式对照（$s \in [3, 5]$）**：
  - **原文印刷错误式**：
    $$F_{\mathrm{printed}}(s) = s - 6 + 2e^\gamma\!\left(1 - \int_1^{s-2} \frac{\log t}{t+1}\, dt\right);$$
  - **正确公式**（由 $F_{I71}(3) = 2e^\gamma - 3$ 与 $F_{I71}'(s) = -f_{I71}(s-1)/(s-1)$ 积分导出，且在 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 中形式化证毕）：
    $$F_{\mathrm{correct}}(s) = 2e^\gamma\!\left(1 + \int_1^{s-2} \frac{\log t}{t+1}\, dt\right) - s.$$
  - **精确代数诊断**：两式恒满足反射恒等式
    $$F_{\mathrm{correct}}(s) + F_{\mathrm{printed}}(s) \equiv 4e^\gamma - 6 = 2\, F_{I71}(3),$$
    即原文印刷版实质上把整个曲线沿水平线 $y = F_{I71}(3) \approx 0.562145$ 上下翻转，导致导数精确反号（$F_{\mathrm{printed}}'(s) = +\frac{f_{I71}(s-1)}{s-1} > 0$），在 $s = 5$ 处错增至 `1.115588`（真值应单调递减至 `0.008702`）！

## 4. 关键方法机制与本仓工具库衔接

1. **从 1971 到 1980 的历史演进**：本文确立了 Rosser–Iwaniec 线性筛的完整组合截断体系与高精余项结构；九年后，Iwaniec 在 [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) 中将本文的组合截断条件 $p_1 \cdots p_{i-1} p_i^2 \le D$ 与 $(1+\eta)$-区间剖分结合，释放出著名的良因子化双线性余项，从而撬动超 $1/2$ 分布水平（[`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md)、[`fouvry-1984-bombieri-vinogradov`](./fouvry-1984-bombieri-vinogradov.md)、[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)）。
2. **与本仓 Lean 4 模块和外部形式化库的衔接**：
   - 外部高规格形式化对照：[`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 完整形式化了本文全部核心定理并修复 `[I71, Lemma 5]`、`Lemma 10` 与 `Corollary 3`/`Theorem 4` 细节；
   - 本仓内部模块：`BuchstabLevelKit` 形式化了 Buchstab 水平迭代记账，`DWellFactorizationKit` 形式化了后续 1980 年的贪心二桶/三桶良因子化拆分，`SelbergSieveKit` 与 `FiniteSelbergKernelKit` 提供 Selberg 上界筛对照基础设施。

## 5. 已知勘误、边界局限与排雷警示

- **【高危勘误警示】`[I71, Lemma 5]` 印刷反号**：直接摘抄 1971 原文 Lemma 5 在 $[3, 5]$ 上的闭式公式会导致 $F_{I71}(s)$ 错误单调递增并在 $s=5$ 处偏差超过 `1.10`（逾百倍相对误差！）；凡引用该段闭式公式，必须使用修正版 $F_{\mathrm{correct}}(s) = 2e^\gamma(1 + \int_1^{s-2} \frac{\log t}{t+1} dt) - s$。
- **其他形式化捕获的次级修补**：据 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 的形式化蓝图记录，原文 `[I71, Lemma 10]` 的单调性证明存在缺口，且 `Corollary 3` / `Theorem 4` 归纳松弛项需微调为 $(\log L)^2 / L^2$；好在主定理结论全部在修复后严格成立。
- **奇偶性壁垒与无双线性拆分**：本论文仍严格受制于 $f_{\mathrm{std}}(2) = 0$（`B01` / `B04`），且尚未包含 1980 年的良因子化双线性余项，因此仅适用于传统绝对值余项和场合。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.4064/aa-19-1-1-30` · `OpenAlex: W1576513656` + [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 交叉审计 + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §5 独立断言）
- **核查范围声明**：本次核查基于 IMPAN/OpenAlex 实时核验书目元信息（`W1576513656`，被引 39 次）、[`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 的 Lean 4 形式化勘误档案，以及纯标准库 Python 对标准线性筛延迟微分方程与 `[I71, Lemma 5]` 正误公式的独立复化 Simpson 积分和中心差分导数校验；未对 1971 年 30 页原 PDF 执行逐行人工 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 5]`）**：
  - **标准线性筛 ODE 核验**：对 $F_{\mathrm{std}}(s) = 2e^\gamma / s$ 与 $f_{\mathrm{std}}(s) = 2e^\gamma \log(s-1)/s$ 在 $s \in \{2.5, 3.0, 3.5\}$ 上中心差分检验 $(s f_{\mathrm{std}}(s))' = F_{\mathrm{std}}(s-1)$，误差 `< 1e-9`；
  - **端点与精确反射诊断**：在 $s = 3$ 处 $3(F_{\mathrm{std}}(3)-1) = F_{\mathrm{correct}}(3) = F_{\mathrm{printed}}(3) = 2e^\gamma - 3 = 0.56214484$；在 $s \in \{3.0, 3.5, 4.0, 4.5, 5.0\}$ 全网格上严格断言 $F_{\mathrm{correct}}(s) + F_{\mathrm{printed}}(s) = 4e^\gamma - 6$（误差 `< 1e-12`）；
  - **`[I71, Lemma 5]` 反号证伪**（2000 段复化 Simpson 积分）：$F_{\mathrm{correct}}(s)$ 在 $[3, 5]$ 上严格递减至 $F_{\mathrm{correct}}(5) = 0.008702 > 0$，且中心差分导数满足 $F_{\mathrm{correct}}'(s) = -f_{I71}(s-1)/(s-1) < 0$（误差 `< 1e-9`）；而原文印刷式 $F_{\mathrm{printed}}(s)$ 严格递增至 $F_{\mathrm{printed}}(5) = 1.115588$，导数精确反号等于 $+f_{I71}(s-1)/(s-1) > 0$（误差 `< 1e-9`）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 主定理在无平方因子条件下的量化表述严谨（并由 Lean 4 核实可进一步削弱假设 `(*)`）；
  - `log_and_boundary_terms`: `PASS` — 筛限对数余项 $O(1/\log y)$ 与 $s = 2, 3$ 拼接边界清晰；
  - `sign_and_parity`: `CAVEAT` — `[I71, Lemma 5]` 存在实证印刷反号错误，且线性筛主项受制于 $f_{\mathrm{std}}(2) = 0$ 奇偶壁垒；
  - `effectiveness_clarity`: `CAVEAT` — 全部常数均为存在性非显式；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件组合筛证明，Lean 4 仅用标准三公理；
  - `scaling_edge_cases`: `PASS` — $s = 3$ 衔接点与 $[3, 5]$ 区间行为已由数值与形式化双重检验；
  - `citation_and_errata`: `CAVEAT` — 原发表文本存在已实证的 `[I71, Lemma 5]` 印刷符号勘误及 `Lemma 10` 论证缺口，务必配合 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 使用；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §5 独立复证勘误且全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（IMPAN *Acta Arithmetica* 开放档案）：`https://doi.org/10.4064/aa-19-1-1-30`
- OpenAlex 书目记录：`https://openalex.org/W1576513656`
- 关联后续与 Lean 4 形式化勘误修复：[`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) · [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) · [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、勘误核查单与官方书目指针，绝不镜像原 PDF。
