# On the difference between consecutive primes (`huxley-1972-consecutive-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`huxley-1972-consecutive-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Martin N. Huxley，*Inventiones Mathematicae* 15(2) (1972), 164–170（注：Crossref 电子日期 1971-06，期刊 Vol. 15 正式出版年 1972 · `DOI: 10.1007/bf01418933` · `Zbl 0241.10026` · `EuDML 142126`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（统治短区间素数定理与一致零点密度达 52 年的经典里程碑；精确有理数验证了与 Ingham 1940 的交点 $\sigma=3/4 \mapsto 12/5$ 与素数间隙 $7/12$；注意事项在于常数非显式，且临界窗口 $(7/10, 23/30)$ 已被 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 刷新至 $30/13$ 与 $17/30$）
- **核心假设**：无条件（`unconditional`），渐近常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)、[`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)

## 2. 核心问题与一页导读

自 [`ingham-1940-zero-density`](./ingham-1940-zero-density.md) 以来，零点密度估计的瓶颈长期卡在 $\sigma$ 较大处（因为 $A_{\mathrm{Ing}}(\sigma) = \frac{3}{2-\sigma}$ 在 $\sigma \to 1$ 时单调增至 $3$）。Huxley 在这篇仅 7 页的里程碑论文中引入了**区间细分反射技巧（Huxley subdivision）**改进 Halász–Montgomery Dirichlet 多项式大值定理，成功在 $\sigma > 3/4$ 区间建立严格递减的零点密度界 $N(\sigma, T) \ll T^{\frac{3(1-\sigma)}{3\sigma-1}+\varepsilon}$。它与 Ingham (1940) 的递增曲线在 $\sigma = 3/4$ 处完美交汇于 $A(3/4) = 12/5 = 2.4$，一举给出全局一致零点密度界 $N(\sigma, T) \ll T^{\frac{12}{5}(1-\sigma)+\varepsilon}$ 及无条件短区间素数定理 $\psi(x+h)-\psi(x) \sim h$（$h = x^{7/12+\varepsilon}$）。这一 $12/5$ 与 $7/12$ 纪录整整屹立了 **52 年**，直至 2024 年 5 月才被 Guth 与 Maynard（[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)）以 $30/13$ 与 $17/30$ 打破。

## 3. 可复用定理与引理清单

1. **Huxley 大值估计与 $\sigma > 3/4$ 零点密度界**：对长度为 $N$、系数 $|a_n| \le 1$ 的 Dirichlet 多项式与 $1$-分离点集，Huxley 大值界（$R \ll N^{2-2\sigma} + T N^{4-6\sigma}$，注意到 $4 - 6\sigma < 1 - 2\sigma \iff \sigma > 3/4$ 恰在 $\sigma > 3/4$ 严格击败均值定理）导出
   $$N(\sigma, T) \ll T^{\frac{3(1-\sigma)}{3\sigma - 1} + \varepsilon} \qquad \left(\frac{3}{4} \le \sigma \le 1\right), \qquad A_{\mathrm{Hux}}(\sigma) = \frac{3}{3\sigma - 1}.$$
2. **Ingham–Huxley 一致零点密度包络**：因 $A_{\mathrm{Ing}}(\sigma) = \frac{3}{2-\sigma}$ 在 $[1/2, 3/4]$ 上由 $2$ 严格递增至 $12/5$，而 $A_{\mathrm{Hux}}(\sigma) = \frac{3}{3\sigma-1}$ 在 $[3/4, 1]$ 上由 $12/5$ 严格递减至 $3/2$，两者在 $\sigma = 3/4$ 处取到唯一交点 $12/5$，故对一切 $\frac{1}{2} \le \sigma \le 1$ 统一成立
   $$N(\sigma, T) \ll T^{\min\left(\frac{3}{2-\sigma},\, \frac{3}{3\sigma-1}\right)(1-\sigma) + \varepsilon} \ll T^{\frac{12}{5}(1-\sigma) + \varepsilon}.$$
3. **无条件短区间素数定理（Huxley 素数定理）与相邻素数间隙**：取 $A_{\max} = 12/5$，得 $1 - 1/A_{\max} = 1 - 5/12 = 7/12$，从而对任意固定 $\varepsilon > 0$ 与 $h \ge x^{7/12+\varepsilon}$，
   $$\pi(x + h) - \pi(x) \sim \frac{h}{\log x}, \qquad p_{n+1} - p_n \ll p_n^{7/12 + \varepsilon}.$$
   （注：若只求下界/素数存在性而不要求渐近公式，后续筛法如 Heath-Brown–Iwaniec 1979、Baker–Harman–Pintz 2001 将相邻间隙压至 $0.525$，但短区间**渐近公式**保持 $7/12$ 直到 Guth–Maynard 2024 的 $17/30$。）

## 4. 核心证明思路与形式化切入点

1. **Class I 端点平衡与细分反射**：在区间 $N \in [T^{\frac{1}{3\sigma-1}}, T^{\frac{3}{2(3\sigma-1)}}]$ 上，Huxley 大值界 $N^{2-2\sigma} + T N^{4-6\sigma}$ 的两项在上下端点处精确匹配：
   $$T \cdot \left(T^{\frac{1}{3\sigma-1}}\right)^{4-6\sigma} = T^{\frac{3(1-\sigma)}{3\sigma-1}}, \qquad \left(T^{\frac{3}{2(3\sigma-1)}}\right)^{2-2\sigma} = T^{\frac{3(1-\sigma)}{3\sigma-1}}.$$
   其背后机制是将竖直区间 $[0, T]$ 细分为若干较短子区间 $[t_0, t_0 + T_0]$，在每段上施加 Halász–Montgomery 对偶与临界线四阶矩反射，再把各子区间计数相加。
2. **本仓 Lean 4 路线图**：[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) 已形式化 Halász–Montgomery 对偶核心，[`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean) 与 [`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean) 建好了零点计数与整函数闭包地基；未来若推进无条件短区间素数/哥猜形式化，可沿 Ingham $\to$ Huxley $\to$ Guth–Maynard 阶梯构建。

## 5. 已知勘误、边界局限与排雷警示

- **与 Guth–Maynard (2024) 的精确分段接力**：[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 的 $30/13$ 仅在 $\sigma \in (7/10, 23/30)$ 严格优于经典包络；一旦 $\sigma \ge 23/30 \approx 0.76667$，**Huxley 的 $3/(3\sigma-1)$ 仍严格更紧**，切勿在整段 $[3/4, 1]$ 上盲目用 $30/13$ 覆盖 Huxley！
- **非显式渐近界与出版年份**：原文含 $T^\varepsilon$ / $(\log T)^{44}$ 渐近隐含常数；另注意电子档案显示 1971 年 6 月在线/收稿记录，而期刊卷期 *Invent. Math.* 15(2) 正式年号为 `1972`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1007/bf01418933` · `Zbl 0241.10026` · `EuDML 142126` + 纸笔推导 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §4&7 精确有理数验证）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、纸笔核查大值交叉阈值 $\sigma > 3/4$、Class I 端点平衡与全局包络单调性，并在 Python stdlib `Fraction` 中完成全部有理数交点、网格单调性与 52 年演进指数校验；**未**下载或 OCR 1972 年原 PDF 逐行审校 $(\log T)^{44}$ 对数幂次。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\sigma \in [3/4, 1]$ 区间量词与一致包络 $12/5$ 清晰无误；
  - `log_and_boundary_terms`: `PASS` — 端点 $\sigma = 3/4$ 与 $\sigma = 1$ 衔接精确；
  - `sign_and_parity`: `PASS` — 零点计数与能量范数严格非负；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数与 $T^\varepsilon$ 非显式；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明；
  - `scaling_edge_cases`: `PASS` — 精确核实 $4 - 6\sigma < 1 - 2\sigma \iff \sigma > 3/4$ 的 MVT 交叉点；
  - `citation_and_errata`: `CAVEAT` — 明确记录 Crossref 1971 vs 卷期年 1972 差异及 Guth–Maynard (2024) 在 $(7/10, 23/30)$ 上的部分取代关系；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §4&7 精确 `Fraction` 验证：
    - 对 $\sigma = k/20\,(15 \le k \le 20)$ 恒等校验 Huxley Class I 端点指数 $= \frac{3(1-\sigma)}{3\sigma-1}$ 及 $4-6\sigma < 1-2\sigma\,(\sigma > 3/4)$；
    - 精确交点：$A_{\mathrm{Ing}}(3/4) = A_{\mathrm{Hux}}(3/4) = 12/5 = 2.4000$，且在 $k/100\,(50 \le k \le 100)$ 网格上验证左支严格递增、右支严格递减、全程 $\min(A_{\mathrm{Ing}}, A_{\mathrm{Hux}}) \le 12/5$；
    - 精确演进门槛：Ingham $5/8 = 0.625000 >$ **Huxley $7/12 = 0.583333$** $>$ Guth–Maynard $17/30 = 0.566667$（后者精确交点为 $\sigma = 7/10$ 与 $\sigma = 23/30$）。

## 7. L3 正文与源码获取指引

- EuDML / GDZ 开放获取全文：`https://eudml.org/doc/142126`
- 官方 DOI：`https://doi.org/10.1007/bf01418933` · zbMATH：`https://zbmath.org/0241.10026`
- 关联上游与 2024 突破：[`ingham-1940-zero-density`](./ingham-1940-zero-density.md)、[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原 PDF。
