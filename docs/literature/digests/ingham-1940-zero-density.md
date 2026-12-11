# On the estimation of $N(\sigma, T)$ (`ingham-1940-zero-density`)

## 1. 元信息与适用定位

- **规范 ID**：`ingham-1940-zero-density`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Albert E. Ingham，*The Quarterly Journal of Mathematics (Oxford Series)* 11(1) (1940), 201–202（`DOI: 10.1093/qmath/os-11.1.201` · `Zbl 0025.02704`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（仅 2 页却影响逾 80 年的零点密度里程碑；三项有理指数平衡经精确 $\mathbb{Q}$ 运算完全验证；注意事项在于常数非显式、邻近 $\sigma = 1$ 处须与高 $\sigma$ 界拼接，且在 $(7/10, 23/30)$ 已被 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 超越）
- **核心假设**：无条件（`unconditional`），渐近常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)、[`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)

## 2. 核心问题与一页导读

Riemann $\zeta$ 函数在临界带右侧矩形 $[\sigma, 1] \times [0, T]$ 内的零点个数记为 $N(\sigma, T)$。若能证明一致零点密度界 $N(\sigma, T) \ll T^{A(1-\sigma) + \varepsilon}$，则经显式公式立得短区间素数定理与相邻素数间隙界 $p_{n+1} - p_n \ll p_n^{1 - 1/A + \varepsilon}$（著名的密度猜想预言 $A = 2$）。Ingham 在 1937 年借助次凸界 $\zeta(1/2+it) \ll t^c \log t$（$c = 1/6$）证得一致指数 $A = 2 + 4c = 8/3$（给出素数间隙 $1 - 3/8 = 5/8$）；随后在这篇仅 2 页的 1940 年短文中，Ingham 证明了完全不依赖次凸指数 $c$、仅凭临界线四阶矩的经典估计 $N(\sigma, T) \ll T^{\frac{3(1-\sigma)}{2-\sigma}} (\log T)^5$，其密度指数 $A_{\mathrm{Ing}}(\sigma) = \frac{3}{2-\sigma}$ 在 $\sigma = 3/4$ 处恰好取到 $12/5$，成为半个多世纪后 Huxley (1972) 拼接 $12/5$ 一致包络的左半壁江山。

## 3. 可复用定理与引理清单

1. **Ingham (1940) 零点密度定理**：对一切 $\frac{1}{2} \le \sigma \le 1$ 与 $T \ge 2$，
   $$N(\sigma, T) \ll T^{\frac{3(1-\sigma)}{2-\sigma}} (\log T)^5, \qquad A_{\mathrm{Ing}}(\sigma) = \frac{3}{2-\sigma}.$$
   关键节点精确值：
   - $\sigma = 1/2$：$A_{\mathrm{Ing}}(1/2) = 2$（与 $N(1/2, T) \ll T \log T$ 一致）；
   - $\sigma = 7/10$：$A_{\mathrm{Ing}}(7/10) = 30/13$（Guth–Maynard 2024 左交点）；
   - $\sigma = 3/4$：$A_{\mathrm{Ing}}(3/4) = 12/5 = 2.4$（与 [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) 精确相交，总指数 $3/5$）；
   - $\sigma = 7/8$：$A_{\mathrm{Ing}}(7/8) = 8/3$（追平 Ingham 1937 的 $2+4(1/6)$ 界）；
   - $\sigma \to 1^-$：$A_{\mathrm{Ing}}(\sigma) \to 3$。
2. **短区间素数间隙推论**：结合 Ingham (1937) 的 $A \le 8/3$（或 Vinogradov–Korobov 邻近 $\sigma=1$ 界），给出 $p_{n+1} - p_n \ll p_n^{5/8 + \varepsilon}$；在 1972 年与 Huxley 的 $A_{\mathrm{Hux}}(\sigma) = \frac{3}{3\sigma-1}$ 拼接后，一致最大指数降为 $12/5$，将素数间隙推进至 $7/12 + \varepsilon$。

## 4. 核心证明思路与形式化切入点

1. **三项精确有理平衡（软化子 + Hölder $(3, 3/2)$）**：
   - 取截断 Möbius 软化子 $M_X(s) = \sum_{n \le X} \mu(n) n^{-s}$，零点探测恒等式将零点分为 **Class I**（Dirichlet 多项式 $\sum_{X < n \le Y} a_n n^{-\rho} e^{-n/Y}$ 取大值）与 **Class II**（Mellin 移线至 $\operatorname{Re}(s) = 1/2$ 处 $Y^{1/2-\sigma} |\zeta(1/2+i\gamma) M_X(1/2+i\gamma)| \gg 1$）。
   - 在 $\operatorname{Re}(s) = 1/2$ 上，对 Ingham (1926) 四阶矩 $\int_0^T |\zeta(1/2+it)|^4 dt \ll T (\log T)^4$ 与 $M_X$ 二阶矩 $\int_0^T |M_X(1/2+it)|^2 dt \ll (T + X) \log X$ 施用 $(3, 3/2)$ Hölder 不等式，在 $X \le T$ 时立得 $\int_0^T |\zeta M_X|^{4/3} dt \ll T (\log T)^C$。
   - 取最优参数 $X = T^{\frac{1}{2-\sigma}}$（满足 $X \le T$）与 $Y = T^{\frac{3}{2(2-\sigma)}}$（满足 $X < Y$），则三项估计指数在 $\mathbb{Q}(\sigma)$ 中**恒等相等**：
     $$1 + (1-2\sigma)\frac{1}{2-\sigma} = (2-2\sigma)\frac{3}{2(2-\sigma)} = 1 + \frac{2}{3}(1-2\sigma)\frac{3}{2(2-\sigma)} = \frac{3(1-\sigma)}{2-\sigma}.$$
2. **本仓 Lean 4 地基对接**：本仓 [`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean) 已无条件形式化 $\zeta(2+iT)$ 下界、Jensen 圆盘几何、局部 $O(\log T)$ 与全局 $O(T\log T)$ 零点计数，[`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean) 补全了 Borel–Carathéodory 与 Hadamard 整函数闭包，[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) 提供了 Halász 对偶大值框架。

## 5. 已知勘误、边界局限与排雷警示

- **邻近 $\sigma = 1$ 的上扬**：$A_{\mathrm{Ing}}(\sigma) = \frac{3}{2-\sigma}$ 在 $[1/2, 1]$ 上严格递增至 $3$，因此在 $\sigma > 3/4$ 必须切换至 [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md)（及 $\sigma$ 极近 $1$ 时的 Vinogradov–Korobov / Halász–Turán 界），切勿错误声称 $A_{\mathrm{Ing}}(\sigma) \le 12/5$ 对全体 $\sigma \in [1/2, 1]$ 成立！
- **与 Guth–Maynard (2024) 的互补边界**：在 $[1/2, 7/10]$ 区间内 $3/(2-\sigma) \le 30/13$，故 Ingham (1940) 至今仍是该段的经典最优基准。
- **版权红线**：Oxford University Press 版权期刊论文；本仓仅作严格非营利公益学术摘要与公式复验，绝不镜像原 PDF 或链接盗版源。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1093/qmath/os-11.1.201` · `Zbl 0025.02704` + 纸笔第一性原理重推 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §4&7 精确有理数验证）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl）、从第一性原理重推软化子 + Hölder $(3, 3/2)$ 三项指数平衡并查阅本仓 `ZetaZeroDensityKit.lean` 与 `ZetaHadamardClosureKit.lean`，在 Python stdlib `Fraction` 中完成全部有理数恒等式与单调性验证；**未**下载付费期刊原 PDF，亦未形式化证明四阶矩本身。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $1/2 \le \sigma \le 1$ 全区间一致；
  - `log_and_boundary_terms`: `PASS` — 端点 $\sigma = 1/2$ 处给出 $T (\log T)^5$ 与经典全局计数自洽；
  - `sign_and_parity`: `PASS` — 计数与 $L^{4/3}$ 范数严格非负；
  - `effectiveness_clarity`: `CAVEAT` — 渐近 $\ll$ 隐含常数非显式；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件（仅依赖 Ingham 1926 四阶矩）；
  - `scaling_edge_cases`: `CAVEAT` — $\sigma \to 1$ 处 $A_{\mathrm{Ing}}(\sigma) \to 3$，必须与 $\sigma > 3/4$ 界拼接方可导出 $12/5$ 一致指数；
  - `citation_and_errata`: `PASS` — 2 页原文无已知数学勘误，需注意勿与 Ingham (1937, *QJM* 8, 255–266) 的 $2+4c$ 界混淆；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §4&7 精确 `Fraction` 验证：
    - 对全部有理点 $\sigma = k/20\,(10 \le k \le 20)$ 验证 $X = T^{1/(2-\sigma)} \le T$、$X < Y = T^{3/(2(2-\sigma))}$ 及三项指数精确相等 $= \frac{3(1-\sigma)}{2-\sigma}$；
    - 精确节点值：$A_{\mathrm{Ing}}(1/2)=2$、$A_{\mathrm{Ing}}(7/10)=30/13$、$A_{\mathrm{Ing}}(3/4)=12/5=A_{\mathrm{Hux}}(3/4)$、$A_{\mathrm{Ing}}(7/8)=8/3$、$A_{\mathrm{Ing}}(1)=3$；
    - 素数间隙演进：$1 - 1/(8/3) = 5/8 = 0.625000 > 1 - 1/(12/5) = 7/12 = 0.583333 > 1 - 1/(30/13) = 17/30 = 0.566667$。

## 7. L3 正文与源码获取指引

- 官方出版商页面（Oxford University Press DOI）：`https://doi.org/10.1093/qmath/os-11.1.201`
- zbMATH 书目索引：`https://zbmath.org/0025.02704`
- 关联后继与现代突破：[`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md)、[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)。
- 版权提示：请通过机构订阅或图书馆查阅付费原文；本仓仅提供非营利学术摘要与独立核查记录。
