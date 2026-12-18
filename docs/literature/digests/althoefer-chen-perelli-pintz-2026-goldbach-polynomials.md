# The exceptional set of Goldbach numbers among polynomial values (`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`)

## 1. 元信息与适用定位

- **规范 ID**：`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Ingo Althöfer, D. Chen（正文全名 Dijia Chen）, Alberto Perelli, János Pintz，`arXiv:2611.09386v1`（2026-11-06，预印本，CC BY 4.0）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（全文 HTML 逐式核查确认其 Hölder 指数链与 Borel–Cantelli 推论完全严谨无误，直接为本仓 `ATTRIBUTION.md` 第 2 条核心前沿参考文献，全面超越 16 天前的 [`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md)；须明确记录其外部 2026 依赖链：$\theta < 11/12$ 无零半平面及 Li–Liu 次弧四阶矩预印本）
- **核心假设**：要求全部本原 Dirichlet $L$-函数非平凡零点实部上确界 $\theta < 11/12$（论文由 OpenAI 2026 Quasi-RH $\theta \le 7/8$ 供应，GRH $\theta = 1/2$ 同样蕴含之），并调用 Li–Liu (`arXiv:2610.26756v1`) 次弧四阶矩（`conditional-other`, `grh`）；隐含常数非有效（`constants_effective: false`）
- **关联障碍与模块**：障碍 `B12-green-tao-and-moments`；模块 [`PolynomialMomentBarrierKit`](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean)、[`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)、[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean)、[`QuadraticStructuralDecompKit`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean)、[`RecentGoldbachSieveMomentsKit`](../../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean)

## 2. 核心问题与一页导读

对任意固定的正首项系数整系数多项式 $\phi \in \mathbb{Z}[x]$（次数 $k \ge 2$），令
$$E_{k,\phi}(N) := \#\left\{1 \le n \le N : 2\phi(n) \neq p_1 + p_2 \text{ for all primes } p_1, p_2\right\}.$$
继 2026 年 10 月 Perelli–Pintz（[`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md)）利用次弧 $L^\infty$ 界得到 $E_2(N) \ll N^{19/24+\varepsilon}$ 之后，本文改用 H. Li 与 Z. Liu（`arXiv:2610.26756v1`）在 $\theta < 11/12$ 无零半平面下的**素数指数和次弧四阶矩** $\int_{\mathfrak{m}} |S_w(\alpha)|^4\,d\alpha \ll X^{5/2}(\log X)^{100}$，将其与任意子集上的多项式均值估计统一通过三元 Hölder 不等式对接，对全部次数 $k \ge 2$ 给出大幅锐化的显式例外集指数 $\alpha_k < 1$：二次降至 $1/2$（比 $19/24$ 净省 $7/24$）、三次 $5/8$、四次 $3/4$、五次及以上 $1 - 1/(k+1)$。

## 3. 核心定理、边界与定量结果

- **Theorem 1（多项式取值哥猜例外集主定理）**：对任意固定正首项系数整系数多项式 $\phi \in \mathbb{Z}[x]$（$\deg \phi = k \ge 2$）与任意 $\varepsilon > 0$，$N \ge 2$，有
  $$E_{k,\phi}(N) \ll_{\phi,\varepsilon} N^{\alpha_k + \varepsilon}, \qquad \alpha_k = \begin{cases} 1/2, & k = 2,\\ 5/8, & k = 3,\\ 3/4, & k = 4,\\ 1 - \dfrac{1}{k+1}, & k > 4. \end{cases}$$
- **统一 Hölder 优化公式（§4, eq. 4.4–4.7）**：若对例外指标子集 $\mathcal{A} \subseteq (N/2, N]$（$Z = \#\mathcal{A}$，$X \asymp_\phi N^k$）有多项式子集 $q$-阶矩 $(\int_0^1 |K_{\mathcal{A}}|^q)^{1/q} \ll N^{b/q+\varepsilon} Z^{1/2}$（$q \ge 4, b \ge 0$），则以 $(q,\, q/(q-2),\, q)$ 施用 Hölder 得
  $$Z X \ll \left(\int_{\mathfrak{m}} |S_w|^4\right)^{1/q}\left(\int_0^1 |S_w|^2\right)^{1 - 2/q}\left(\int_0^1 |K_{\mathcal{A}}|^q\right)^{1/q} \ll_\varepsilon X^{1 + 1/(2q)} L^{1 + 98/q} N^{b/q + \varepsilon} Z^{1/2} \;\Longrightarrow\; Z \ll_\varepsilon N^{(k+2b)/q + \varepsilon}.$$
  | 次数 $k$ | 多项式子集矩来源 | 参数 $(q, b)$ | 所得指数 $\alpha_k = (k+2b)/q$ | §5 Borel–Cantelli 阈值 $r > 1/(1-\alpha_k)$ |
  | :---: | :--- | :---: | :---: | :---: |
  | $k = 2$ | Lemma G（初等除数界） | $(4, 0)$ | $1/2 = 0.5000$ | $r > 2$ |
  | $k = 3$ | Theorem F（[`hughes-wooley-2022-discrete-restriction-cubic`](./hughes-wooley-2022-discrete-restriction-cubic.md)） | $(8, 1)$ | $5/8 = 0.6250$ | $r > 8/3$ |
  | $k = 4$ | Theorem F（Hughes–Wooley 2022 任意 $\ge 3$ 次 8 阶矩） | $(8, 1)$ | $3/4 = 0.7500$（优于 NEC 的 $4/5$） | $r > 4$ |
  | $k \ge 5$ | Corollary E（Wooley 2019 NEC 推论） | $(k(k+1),\, \frac{k(k-1)}{2})$ | $1 - \frac{1}{k+1}$（$k=5$ 时 $5/6 < 7/8$ 胜出） | $r > k + 1$ |
- **§5 Proposition（稀疏序列几乎必然有限例外）**：对固定 $a > 0$ 与 $r > 1/(1 - \alpha_k)$，对几乎所有 $\beta \in [0, 1]$，一切充分大 $n$ 满足 $2\lfloor a(n+\beta)^r\rfloor^k = p_n + q_n$。

## 4. 关键方法机制与本仓工具库衔接

- **直击本仓黑盒二次矩 $1/2$ 障碍**：本文 $k = 2$ 得到 $\alpha_2 = 1/2$（由 $q = 4, b = 0$ 导出）恰好触及本仓 [`PolynomialMomentBarrierKit`](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean)（`universal_quadratic_moment_barrier` / `quadratic_moment_barrier_sharp`）所形式化的**通用黑盒高阶矩 $1/2$ 壁垒**——如果不深入利用例外集 $\mathcal{A}$ 的加性/共振结构（即 [`QuadraticStructuralDecompKit`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean) 与 [`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean) 所推进的重整除纤维剥离与 $E_3$ 能量对冲），任何只把 $\mathcal{A}$ 当作黑盒任意子集的高阶矩估计都不可能突破 $1/2$！
- **高次与抽象迁移模块**：[`WeylDifferencingHuaKit`](../../../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean) 形式化了全次数 Weyl 差分与 Hua 引理；[`RecentGoldbachSieveMomentsKit`](../../../lean/GoldbachCircleToolkit/RecentGoldbachSieveMomentsKit.lean) 形式化了本文激发的通用 $2m$ 阶偶次矩 Markov/Chebyshev 例外集转移引理（`sparse_inj_even_pow_exceptional_card_le`）。

## 5. 已知勘误、边界局限与排雷警示

1. **外部前沿依赖链（不可误作经典无条件结果）**：§2 明确指出主定理依赖 $\theta < 11/12$（文中借 Theorem A 调用未同行评审的 OpenAI Math Release family 003 Quasi-RH $\theta \le 7/8$；在 GRH 底座 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 下 $\theta = 1/2$ 同样自动满足），并依赖尚未同行评审的 H. Li & Z. Liu（`arXiv:2610.26756v1`, 2026-10-19）Theorem 1 与 Proposition 4.1（Gevrey-2 光滑权次弧四阶矩与 $\kappa \in (4/9, 9/20)$ 主弧评估）。
2. **非有效常数与 §5 非构造性**：全部隐含常数 $\ll_{\phi,\varepsilon}$ 均非有效（`constants_effective: false`）；文末 Remark 诚实指出，第一 Borel–Cantelli 引理无法显式指定哪怕一个具体 $\beta \in (0, 1]$（例如自然选择 $\beta = 0, k = 2, r = 3$ 对应所有充分大 $2n^6$ 皆为哥猜数，远非本方法可及）。
3. **作者署名格式**：arXiv 元数据将第二作者记为 `D. Chen`，论文正文末尾完整署名为 `Dijia Chen`（UW–Madison）；正文末尾亦披露使用 OpenAI Astra 辅助审校证明、文献与记号。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（`arXiv:2611.09386v1` HTML 全文 5 节逐式审计 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确有理代数与实测验算）
- **核查范围声明**：本次核查**完整通读**了 `arXiv:2611.09386v1` 全部 5 节 HTML 正文（约 22.7 KB），逐式验证了 Corollary E、Lemma G、§4 Hölder 拆分（eq. 4.5–4.7）与 §5 Borel–Cantelli 证明（eq. 5.1–5.4），并在 Python 中完成全部精确有理指数与小范围经验检验；未独立重证外部引用的 Li–Liu (`arXiv:2610.26756v1`)、OpenAI family 003、Hughes–Wooley (2022) 与 Wooley (2019)。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分指标上界 $N$ 与值域上界 $X \asymp_\phi N^k$，修正了前篇 `2610.29470v1` 摘要的量纲混淆；
  - `log_and_boundary_terms`: `PASS` — 有限个 $\phi(n) \le 0$ 指标明确归并入隐含常数，$I_w(m) \ge m - X/4 - 1 \gg X$ 与对数幂 $L^{1 + 98/q}$ 推导精确；
  - `sign_and_parity`: `PASS` — $S_w(-\alpha) = \overline{S_w(\alpha)}$ 保证 $R_1(m) \in \mathbb{R}$，例外点 $R(2\phi(n)) = 0 \implies R_2 = -R_1 \le -cX$ 符号方向严谨；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数非有效且 §5 测度论证非构造；
  - `circularity_hidden_assumptions`: `CAVEAT` — 显式依赖未评审的 OpenAI Quasi-RH ($\theta \le 7/8$) 与 Li–Liu (`arXiv:2610.26756v1`) 四阶矩输入；
  - `scaling_edge_cases`: `PASS` — 精准识别 $k = 4$（Hughes–Wooley $3/4 < 4/5$）与 $k = 5$（Wooley NEC $5/6 < 7/8$）的交叉切换点；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 v1 预印本；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 以精确 `Fraction` 验证了全部 Hölder 倒数和 $\frac{1}{q} + \frac{q-2}{q} + \frac{1}{q} = 1$、指数和 $\frac{5}{2q} + \frac{q-2}{q} = 1 + \frac{1}{2q}$、全套指数阶梯 $\alpha_2 = 1/2 < \alpha_3 = 5/8 < \alpha_4 = 3/4 < \alpha_5 = 5/6 < \alpha_6 = 6/7 < 1$（比 Perelli–Pintz $19/24$ 省 $7/24$）、$k = 4 / 5$ 交叉点及 Borel–Cantelli 阈值 $(2, 8/3, 4, 6)$，并实测验证全部 $2m^2$（$2 \le m \le 200$，至 $80{,}000$）与 $2m^3$（$2 \le m \le 35$，至 $85{,}750$）均为两素数之和（**0 例外**）。

## 7. L3 正文与源码获取指引

- arXiv 主页：`https://arxiv.org/abs/2611.09386`（CC BY 4.0，PDF: `https://arxiv.org/pdf/2611.09386.pdf`，HTML: `https://arxiv.org/html/2611.09386v1`）
- 关联文献：[`perelli-pintz-2026-goldbach-squares`](./perelli-pintz-2026-goldbach-squares.md) · [`hughes-wooley-2022-discrete-restriction-cubic`](./hughes-wooley-2022-discrete-restriction-cubic.md)
- **版权红线说明**：CC BY 4.0 开放获取预印本；本仓严格遵守非营利公益学术边界与 MIT/Apache-2.0 兼容原则，绝不镜像原文 PDF/TeX，仅保存官方索引与独立中文纸笔核查摘要。
