# Zur additiven Zahlentheorie. II. (`walfisz-1936-additive-zahlentheorie`)

## 1. 元信息与适用定位

- **规范 ID**：`walfisz-1936-additive-zahlentheorie`
- **轨道 / 类型**：`classic` / `journal_paper`（德文）
- **作者与出处**：Arnold Walfisz，*Mathematische Zeitschrift* 40(1) (1936), 592–607（`DOI: 10.1007/bf01218882` · `Zbl 0013.00603` · `EuDML 215576`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（等差数列素数分布的标准一致定理，支撑 Vinogradov 三素数定理与 Bombieri–Vinogradov 小模段；核心警示是在 $A \ge 2$ 时继承 Siegel 1935 的**严格非有效性**，显式化圆法必须改用 Page / 有限 GRH / BMOR）
- **核心假设**：无条件（`unconditional`），$A \ge 2$ 时隐含常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) · [`ExplicitApThetaTailBudgetKit`](../../../lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean)、[`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`VonMangoldtNoncoprimeAndLogSeriesKit`](../../../lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)

## 2. 核心问题与一页导读

在圆法主弧（例如 Vinogradov 1937 三素数定理）与均值定理小模段（Bombieri–Vinogradov 1965）中，迫切需要模长 $q$ 随 $x$ 增长至任意固定对数幂次 $(\log x)^A$ 时仍一致成立的等差数列素数定理。Walfisz (1936) 将 Page (1935) 关于 Dirichlet $L$-函数无零点区与至多一个实例外零点的估计，与前一年发表的 [`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)（$1 - \beta > c(\varepsilon) q^{-\varepsilon}$）精确拼合，确立了著名的 **Siegel–Walfisz 定理**。该定理立刻为次年 Vinogradov 解决无条件大奇数哥德巴赫猜想（[`vinogradov-1937-three-primes`](./vinogradov-1937-three-primes.md)）提供了主弧引擎。

## 3. 可复用定理与引理清单

1. **Siegel–Walfisz 定理（Chebyshev $\psi$ 与 $\pi$ 版）**：对任意固定常数 $A > 0$，存在绝对正常数 $c > 0$ 与仅依赖于 $A$ 的（当 $A \ge 2$ 时**非有效**）常数 $C(A) > 0$，使得对一切 $x \ge 2$、一切 $1 \le q \le (\log x)^A$ 及一切 $\gcd(a, q) = 1$ 一致成立
   $$\psi(x; q, a) = \frac{x}{\varphi(q)} + O_A\!\left(x \exp\!\left(-c\sqrt{\log x}\right)\right),$$
   $$\pi(x; q, a) = \frac{\operatorname{Li}(x)}{\varphi(q)} + O_A\!\left(x \exp\!\left(-c\sqrt{\log x}\right)\right).$$
2. **指数平衡机制**：若实例外零点满足 $1 - \beta > c(\varepsilon) q^{-\varepsilon}$，在 $q \le (\log x)^A$ 范围内取 $\varepsilon = \frac{1}{2A}$，则
   $$(1 - \beta)\log x > c\!\left(\frac{1}{2A}\right) q^{-1/(2A)} \log x \ge c\!\left(\frac{1}{2A}\right) (\log x)^{1 - A\varepsilon} = c\!\left(\frac{1}{2A}\right)\sqrt{\log x},$$
   故例外零点项 $x^\beta / \varphi(q)$ 被压入 $O_A(x \exp(-c\sqrt{\log x}))$（甚至可与经典无零点区误差合并，保持绝对常数 $c > 0$ 而将 $A$ 依赖全部吸收进前导隐含常数 $O_A$）。
3. **互素特征正交拆分与非互素素数幂修剪**：
   $$\sum_{\substack{1 \le a \le q \\ (a,q)=1}} \psi(x; q, a) = \psi(x) - \sum_{p \mid q} \lfloor \log_p x \rfloor \log p, \qquad \psi(x; q, a) = \frac{1}{\varphi(q)}\sum_{\chi \bmod q} \overline{\chi(a)}\,\psi(x, \chi).$$

## 4. 核心证明思路与形式化切入点

1. **Page 零点自由区 + Siegel 例外零点界**：通过截断 Perron 公式将 $\psi(x, \chi)$ 表示为临界带零点之和 $\sum_{|\gamma| \le T} x^\rho / \rho$。对非例外零点，Page 的经典无零点区 $\sigma > 1 - c_1 / \log(q(|t|+2))$ 在 $q \le (\log x)^A$ 且 $T = \exp(c_2 \sqrt{\log x})$ 时给出 $\exp(-c\sqrt{\log x})$ 衰减；对可能存在的唯一实例外零点 $\beta$，调入 Siegel (1935) 并取 $\varepsilon = 1/(2A)$ 完成封口。
2. **本仓有效化对接路线**：在 Lean 4 显式形式化中，应避免引入 Siegel 非有效分支，转而对接：
   - [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) 与 [`DirichletLRealNonvanishingKit`](../../../lean/GoldbachCircleToolkit/DirichletLRealNonvanishingKit.lean)（有限小模实轴无零点）；
   - [`ExplicitApThetaTailBudgetKit`](../../../lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean)（显式对数-平方根尾预算 `tail_budget` / `theta_error_of_bounds`）；
   - [`VonMangoldtNoncoprimeAndLogSeriesKit`](../../../lean/GoldbachCircleToolkit/VonMangoldtNoncoprimeAndLogSeriesKit.lean)（非互素素数幂剥离）与 [`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md)（全模显式表）。

## 5. 已知勘误、边界局限与排雷警示

- **有效 vs 非有效的精确分界**：仅靠 Dirichlet 有效的 $L(1, \chi) \gg q^{-1/2}$（或 Page 定理），只能有效处理 $q \le c_0 \log x$（至多覆盖 $A < 1$ 的有效次幂）；一旦要求 $A \ge 2$，必须取 $\varepsilon = 1/(2A) \le 1/4 < 1/2$，严格落入 Siegel 非有效区间，因此任何要求显式阈值 $x \ge x_0$ 的应用均不能直接引用 Siegel–Walfisz。
- **模范围的对数天花板**：$q \le (\log x)^A$ 在解析尺度上属于极小模；在圆法次弧、大模筛法及二元哥猜中，仍受制于 [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) 与 [`B10-even-odd-character-covariance`](../../route_barriers_2026.json)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1007/bf01218882` · `Zbl 0013.00603` · `EuDML 215576` + 纸笔推导 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §3 独立验证）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、纸笔核查 $\varepsilon = 1/(2A)$ 指数平衡与有效边界分界、查阅本仓 `ExplicitApThetaTailBudgetKit.lean` 与 `DirichletLRealNonvanishingKit.lean` 接口，并在 Python stdlib 中完成指数精确分数检验与 $x = 50{,}000$ 处多模 $\psi(x;q,a)$ 实测及非互素拆分恒等式校验；**未**下载或 OCR 1936 年德文原 PDF。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对 $1 \le q \le (\log x)^A$ 及全部 $(a, q) = 1$ 一致，绝对常数 $c$ 独立于 $A$；
  - `log_and_boundary_terms`: `PASS` — 完整核验非互素素数幂拆分误差 `<= 3.7e-11`；
  - `sign_and_parity`: `PASS` — 特征正交投影与主项 $x/\varphi(q)$ 符号严谨；
  - `effectiveness_clarity`: `CAVEAT` — $A \ge 2$ 时严格继承 Siegel (1935) 非有效性；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明；
  - `scaling_edge_cases`: `CAVEAT` — 仅覆盖对数幂模 $q \le (\log x)^A$，不可外推至幂次模 $q = x^\delta$；
  - `citation_and_errata`: `PASS` — 经典定稿无已知数学勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §3 独立校验结果：
    1. 精确分数指数检验：对 $A \in \{1/2, 1, 2, 5, 10\}$，取 $\varepsilon = 1/(2A)$ 恒有 $1 - A\varepsilon = 1/2$，且 $A \ge 2 \implies \varepsilon \le 1/4 < 1/2$（严格落入非有效区）；
    2. $X = 50{,}000$ 处 $\max_{(a,q)=1} |\psi(X; q, a) - X/\varphi(q)| / (X/\varphi(q))$ 实测与精确拆分恒等式：
       - $q = 3\,(\varphi=2)$：`0.001584`（于 $a=2$，拆分误差 `1.46e-11`）；
       - $q = 4\,(\varphi=2)$：`0.002480`（于 $a=1$，拆分误差 `2.18e-11`）；
       - $q = 5\,(\varphi=4)$：`0.003004`（于 $a=1$，拆分误差 `3.64e-11`）；
       - $q = 8\,(\varphi=4)$：`0.006633`（于 $a=1$，拆分误差 `2.91e-11`）。

## 7. L3 正文与源码获取指引

- EuDML / GDZ 开放获取入口：`https://eudml.org/doc/215576`
- 官方 DOI：`https://doi.org/10.1007/bf01218882` · zbMATH：`https://zbmath.org/0013.00603`
- 关联上游与显式替代：[`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)、[`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md)、[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原始 PDF。
