# Primes in arithmetic progressions (`ramare-rumely-1996-primes-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`ramare-rumely-1996-primes-ap`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Olivier Ramaré, Robert Rumely，*Mathematics of Computation* 65(213) (1996), 397–425（`DOI: 10.1090/s0025-5718-96-00669-2` · `Zbl 0856.11042`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代等差数列显式素数界的奠基性标杆表，为 Helfgott 2013 与 `calr3/ternary-goldbach` 的历史核心引用；但定量上现已被 [`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md) 与 Platt (2016) 全面收紧逾百倍，现代新应用应优先采用 BMOR）
- **核心假设**：无条件（`unconditional`），底层依赖 Rumely (1993) 有限高度 GRH 数值验证（`finite-rh`）；**全有效显式常数**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ExplicitApThetaTailBudgetKit`](../../../lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)

## 2. 核心问题与一页导读

继 Rosser–Schoenfeld (1962) 为 $\zeta(s)$ 建立经典无条件显式素数界（[`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)）后，等差数列中的显式 $\theta(x; k, l)$ 界长期缺乏系统化的现代参考表（此前 McCurley 1984 仅针对单个极小模长或非紧常数）。Ramaré 与 Rumely (1996，简称 **RR96**) 首次结合 Rumely (1993) 对小导子 Dirichlet $L$-函数的大规模有限 GRH 计算验证与改进的平滑显式公式核，系统给出了全部 $k \le 72$ 及精选大模长至 $k \le 432$ 在 $x \ge 10^{10}$ 与 $x \ge 10^{100}$ 下的显式相对误差表 $\varepsilon(k)$。在长达二十余年间，RR96 一直是显式解析数论的权威手册（被 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md) 与 [`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md) 等直接引用），直至 Platt (2016) 与 [`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md) 将模长推至 $10^5$ 并大幅压紧常数。

## 3. 可复用定理与引理清单

1. **Theorem 1（等差数列 Chebyshev $\theta$ 显式误差表）**：对表内每个模长 $k$（完整覆盖全部 $k \le 72$，外加精选模长至 $k \le 432$）及一切 $\gcd(l, k) = 1$，
   $$\left|\theta(x; k, l) - \frac{x}{\varphi(k)}\right| \le \varepsilon(k)\, x \qquad (x \ge 10^{10}),$$
   以及对应 $x \ge 10^{100}$ 的更紧表值 $\varepsilon_{100}(k)$（例如对于 $k = 3, 4$，在 $x \ge 10^{10}$ 处典型常数为 $\varepsilon \approx 0.002238$）。
2. **Theorem 2（低高度零点求和与平滑核权重）**：系统构造具有快速衰减 Mellin 变换的平滑检验函数（改进 Rosser–Schoenfeld 核），把 $\theta(x; k, l) - x/\varphi(k)$ 拆为有限 GRH 验证高度 $T$ 以下的精确零点有限和、$T$ 以上的高高度零点尾项及已知无零点区大 $x$ 衰减项。
3. **素数和分模精确拆分恒等式**：对任意模 $q \ge 2$ 与 $x \ge 2$，
   $$\sum_{\substack{1 \le a \le q \\ (a,q)=1}} \theta(x; q, a) = \theta(x) - \sum_{\substack{p \mid q \\ p \le x}} \log p.$$

## 4. 核心证明思路与形式化切入点

1. **有限 GRH 验证区间拼接**：
   - 利用 Rumely (1993) 数值计算验证所有 $k \le 13$ 至高度 $T = 10{,}000$、以及 $14 \le k \le 72$ 至高度 $T = 2{,}500$ 的全部本原 Dirichlet $L$-函数非平凡零点均位于临界线 $\operatorname{Re}(s) = 1/2$ 上（且无实零点）；
   - 将有限 GRH 零点贡献、McCurley 显式无零点区以及 Backlund–Rosser 型显式零点计数尾界合成为可机检的闭合常数表。
2. **现代形式化建议**：
   - 若目标是复现或审计 Helfgott (2013) / `calr3/ternary-goldbach` 的既有依赖树，本文仍是必查的历史依据；
   - 若开展**全新** Lean 4 显式等差数列形式化，强烈建议直接对接 [`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md) 与本仓 [`ExplicitApThetaTailBudgetKit`](../../../lean/GoldbachCircleToolkit/ExplicitApThetaTailBudgetKit.lean) / [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) / [`PartialSummationKit`](../../../lean/GoldbachCircleToolkit/PartialSummationKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

- **已被 BMOR (2018) 与 Platt (2016) 全面超越**：以 $q = 3,\, x = 10^{10}$ 为例，RR96 给出相对界 $\varepsilon(3) = 0.002238$，而 BMOR (2018) Theorem 1.1 给出 $c_\theta(3)/\log(10^{10}) = 0.0004015 / 23.02585 \approx 1.744 \times 10^{-5}$——**收紧达 `128.35` 倍**，且 BMOR 一致覆盖全部 $3 \le q \le 10^5$（乃至大模长公式）！
- **门槛下界 $x \ge 10^{10}$ 不可误用于小 $x$**：在 $x = 10^5$ 处平方根涨落 $1/\sqrt{x} \approx 0.00316$，我们的实测显示 $q = 3, 4, 12$ 在 $x = 10^5$ 处 $|\theta(x; q, a) - x/\varphi(q)| / x$ 已达 `0.002466`–`0.002907`，直接超过 RR96 针对 $x \ge 10^{10}$ 的 `0.002238`！小 $x$ 区间必须改用直接筛算表或 BMOR Theorem 1.9（平方根界 $2.072\sqrt{x}$）。
- **跳点左极限规范**：与其他 Chebyshev 阶跃界相同，实数域上的形式化必须同时检验素数跳点 $p^-$ 与 $p$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1090/s0025-5718-96-00669-2` · `Zbl 0856.11042` + 与 BMOR 2018 交叉对比 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §10 独立实测）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl）、纸笔复核 RR96 显式表定位及与 BMOR (2018) 在 $x = 10^{10}$ 处的定量对比，并在 Python stdlib 中对 $X = 100{,}000$ 与 $q \in \{3, 4, 5, 8, 12\}$ 完成精确 `math.fsum` 分模拆分恒等式检验及误差实测；**未**下载或逐行核对原文 29 页全部数值表项，亦未重跑 Rumely (1993) 有限 GRH 零点计算。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确列出每个模长 $k$ 及 $x \ge 10^{10}$ / $x \ge 10^{100}$ 门槛；
  - `log_and_boundary_terms`: `CAVEAT` — 实数 $x \ge 10^{10}$ 门槛与素数跳点左极限 $p^-$ 严禁混淆或向下外推至小 $x$；
  - `sign_and_parity`: `PASS` — 双边绝对值界无符号歧义；
  - `effectiveness_clarity`: `PASS` — 全部常数完全显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 有限 GRH 数值计算与无条件主定理逻辑清晰无循环；
  - `scaling_edge_cases`: `CAVEAT` — 模长覆盖止步于 $k \le 72$（精选至 $432$），大模需求须转向 BMOR；
  - `citation_and_errata`: `CAVEAT` — 明确标注 `superseded_by: ["bmor-2018-explicit-primes-ap"]` 防止新项目误用旧常数；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §10 独立实测输出（$X = 100{,}000$，全部 5 个模长的素数拆分误差均为精确 `0.00e+00`）：
    - $q = 3\,(\varphi=2)$：$\max |\theta(X;q,a) - X/\varphi(q)| / X = 0.002466$（于 $a = 1$）；
    - $q = 4\,(\varphi=2)$：`0.002603`（于 $a = 1$）；
    - $q = 5\,(\varphi=4)$：`0.001796`（于 $a = 1$）；
    - $q = 8\,(\varphi=4)$：`0.001711`（于 $a = 1$）；
    - $q = 12\,(\varphi=4)$：`0.002907`（于 $a = 1$）；
    - 对比 $x = 10^{10}, q = 3$：RR96 `0.002238` vs BMOR `0.00001744`，证实 BMOR 收紧 **`128.35x`**。

## 7. L3 正文与源码获取指引

- 官方开放获取出版商页面（AMS *Math. Comp.* DOI）：`https://doi.org/10.1090/s0025-5718-96-00669-2`
- zbMATH 书目索引：`https://zbmath.org/0856.11042`
- 现代推荐替代：[`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md)、[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)、[`calr3-2026-ternary-goldbach-lean`](./calr3-2026-ternary-goldbach-lean.md)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原 PDF。
