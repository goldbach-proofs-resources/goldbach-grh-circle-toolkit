# The pair correlation of zeros of the zeta function (`montgomery-1973-pair-correlation`)

## 1. 元信息与适用定位

- **规范 ID**：`montgomery-1973-pair-correlation`
- **轨道 / 类型**：`classic` / `book_chapter`（AMS 会议文集论文）
- **作者与出处**：Hugh L. Montgomery，*Analytic Number Theory*（*Proceedings of Symposia in Pure Mathematics*, Vol. XXIV），American Mathematical Society (1973), 181–193（[`DOI: 10.1090/pspum/024/9944`](https://doi.org/10.1090/pspum/024/9944)，OpenAlex `W4241324437`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（RH 下 $|\alpha| < 1$ 区间对关联傅里叶求值与 $\ge 2/3$ 单零点下界完全严谨；但 $|\alpha| \ge 1$ 与 GUE 密度 $1 - (\frac{\sin\pi u}{\pi u})^2$ 属未证的**超越 RH 猜想**，严禁当作 RH 已证推论引用）
- **核心假设**：黎曼猜想（`rh`）；对关联猜想（`pair-correlation`，作为未证猜想提出），常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B11-beyond-grh-zero-conjectures`、`B09-grh-pointwise-single-log-gap` · `MontgomeryExplicitFormulaKit`、`ZetaCriticalLineHadamardKit`、`ZetaZeroDensityKit`

## 2. 核心问题与一页导读

即使假设黎曼猜想（RH）成立，仅知全体非平凡零点 $\rho = \frac{1}{2} + i\gamma$ 位于临界线上，仍不足以回答零点之间的**精细纵向间距统计**（例如是否存在高重零点或异常聚集）。Hugh L. Montgomery 在 1973 年这篇传奇论文中，引入了零点差值分布的傅里叶形态因子 $F(\alpha, T)$，借显式公式在 RH 下严格算出了 $|\alpha| < 1$ 范围内的精确渐近式，由此导出至少 $2/3$ 的非平凡零点为单零点；更富戏剧性的是，他在普林斯顿与 Freeman Dyson 交流时发现，他所猜想的完整对关联密度 $1 - (\frac{\sin\pi u}{\pi u})^2$ 竟与**高斯酉系综（GUE）随机矩阵本征值的对关联函数完全一致**，由此开创了数论与随机矩阵理论长达半个世纪的深度融合。

## 3. 核心定理、边界与定量结果

- **对关联形态因子 $F(\alpha, T)$（RH 下 $|\alpha| < 1$ 已证定理）**：对实数 $\alpha$ 与 $T \ge 2$，定义
  $$F(\alpha, T) = \left(\frac{T}{2\pi}\log T\right)^{-1} \sum_{0 < \gamma,\, \gamma' \le T} T^{i\alpha(\gamma - \gamma')}\, w(\gamma - \gamma'), \qquad w(u) = \frac{4}{4 + u^2}.$$
  在 RH 条件下，对任意固定 $\delta > 0$，在 $|\alpha| \le 1 - \delta$ 上一致成立
  $$F(\alpha, T) = (1 + o(1))\, T^{-2|\alpha|}\log T + |\alpha| + o(1) \qquad (T \to \infty).$$
- **单零点比例下界（RH 下推论，p. 191）**：选取支撑于 $[-1, 1]$ 的非负 Fejér 核 $\hat{r}(\alpha) = \max(1 - |\alpha|, 0)$（其反变换为 $r(u) = (\frac{\sin\pi u}{\pi u})^2 \ge 0$ 且 $r(0) = 1$）。由于 $F(\alpha, T) \ge 0$ 且对角重数满足 $\sum_{0 < \gamma \le T} m_\rho \le \sum_{\gamma,\gamma'} r\!\left(\frac{\gamma-\gamma'}{2\pi}\log T\right) w(\gamma-\gamma')$，积分立即给出
  $$\frac{1}{N(T)} \sum_{0 < \gamma \le T} m_\rho \le \int_{-1}^{1} (1 - |\alpha|) F(\alpha, T)\,d\alpha = 1 + 2\int_0^1 (1-\alpha)\alpha\,d\alpha + o(1) = 1 + \frac{1}{3} + o(1) = \frac{4}{3} + o(1),$$
  再由 $N_{\text{simple}}(T) = \sum_{m_\rho = 1} 1 \ge \sum_\rho (2 - m_\rho) = 2 N(T) - \sum_\rho m_\rho$ 得
  $$\frac{N_{\text{simple}}(T)}{N(T)} \ge 2 - \frac{4}{3} - o(1) = \frac{2}{3} - o(1).$$
- **Montgomery–GUE 对关联猜想（未证猜想）**：猜想对一切 $|\alpha| \ge 1$ 有 $F(\alpha, T) = 1 + o(1)$；等价地，对任意固定区间 $0 < \alpha < \beta$，
  $$\frac{1}{N(T)} \#\!\left\{0 < \gamma, \gamma' \le T : \frac{2\pi\alpha}{\log T} \le \gamma - \gamma' \le \frac{2\pi\beta}{\log T}\right\} \sim \int_\alpha^\beta \left(1 - \left(\frac{\sin \pi u}{\pi u}\right)^2\right) du.$$
  其总对关联测度 $d\mu(u) = \delta(u) + (1 - (\frac{\sin\pi u}{\pi u})^2)\,du$ 的傅里叶变换恰为 $\delta(\alpha) + \min(|\alpha|, 1)$。

## 4. 关键方法机制与本仓工具库衔接

1. **显式公式到对角/非对角素数和**：通过把 $-\frac{\zeta'}{\zeta}(s)$ 与光滑加权因子结合，Montgomery 把 $\sum_{\gamma} x^{i\gamma} w(\gamma - t)$ 转化为短截断素数和 $\sum_n \Lambda(n) n^{-1/2 - it} \min(n/x, x/n)$（参数 $x = T^\alpha$）。在 $|\alpha| < 1$ 时（$x < T$），对 $t \in [0, T]$ 积分后的均方由素数平方对角项主导，精确产出 $|\alpha|$ 线性段；而当 $|\alpha| \ge 1$（$x \ge T$）时，非对角交叉项 $\sum_{n \neq m} \Lambda(n)\Lambda(m)$ 需要对孪生素数型关联 $\sum_{n \le x} \Lambda(n)\Lambda(n+h)$ 的精确控制，这正是突破 $|\alpha| = 1$ 的根本壁垒。
2. **与哥德巴赫问题及本仓工具库的衔接**：
   - 在 [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) 中，Goldston 阐明了把 Montgomery 对关联猜想（或其 Dirichlet $L$-函数推广）引入圆法如何将 GRH 二元哥德巴赫方差由 $X^{5/2}(\log X)^3$ 压紧至 $X^{5/2}\log X$（从而 $E(X) \ll X^{1/2}\log X$），但仍受制于 `B11-beyond-grh-zero-conjectures` 与 `B09-grh-pointwise-single-log-gap`；
   - 本仓 `MontgomeryExplicitFormulaKit`、`ZetaCriticalLineHadamardKit` 与 `ZetaZeroDensityKit` 直接对应显式公式、临界线零点和与零点统计的基础工具链。

## 5. 已知勘误、边界局限与排雷警示

- **严格区分「RH 已证范围 $|\alpha| < 1$」与「未证对关联猜想 $|\alpha| \ge 1$」**：任何证明若使用 $|\alpha| \ge 1$ 处的 $F(\alpha, T) \sim 1$ 或完整 GUE 间距密度，都**不是** RH 的推论，而必须显式标注额外假设 `pair-correlation`（`B11-beyond-grh-zero-conjectures`）。
- **单零点比例的后续进展**：$2/3$ 是仅用支持于 $[-1, 1]$ 的单变量 Fejér 核所得下界；后续 Conrey–Ghosh–Gonek 与 Bui–Heath-Brown 等在 RH 下将该比例进一步提升（但仍未证得 $100\%$ 单零点）。
- **常数非显式性**：全文渐近 $o(1)$ 未显式化（`constants_effective: false`），且严格条件依赖于 RH。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（DOI `10.1090/pspum/024/9944` / OpenAlex `W4241324437` + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §5 独立断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 一手书目元数据、Titchmarsh / Montgomery–Vaughan 专著与 Goldston (1992) 对本文核心定理及 Fejér $2/3$ 推论的权威复述，以及纯标准库 Python 对 GUE 核傅里叶恒等式、截断尾界积分与 $2/3$ 精确有理代数的独立验算，未获取 1973 AMS 会议论文集付费 PDF。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 5]`）**：
  - **GUE 傅里叶变换精确对标**：在 $U = 60$（Simpson 24,000 步，严格截断尾界 $2/(\pi^2 U) = 3.38\times 10^{-3}$）上对 6 个频率 $\alpha \in \{0, 0.25, 0.5, 0.75, 1.0, 1.5\}$ 检验 $1 - \int_{-U}^U (\frac{\sin\pi u}{\pi u})^2 \cos(2\pi\alpha u)\,du$ 与 $\min(|\alpha|, 1)$ 的一致度，最大误差 `1.69e-03 < 3.38e-03`；
  - **对关联密度积分检验**：实算 $\int_{-50}^{50} (1 - (\frac{\sin\pi u}{\pi u})^2)\,du = 99.00203$，与理论渐近 $2U - 1 = 99.0$ 的偏差严格受尾界控制；
  - **$\ge 2/3$ 单零点比例精确有理复算**：以精确 `Fraction` 验证 $2\int_0^1 (1-\alpha)\alpha\,d\alpha = 1/3$、重数均值上界 $1 + 1/3 = 4/3$、单零点比例下界 $2 - 4/3 = 2/3$，并验证对角尖峰积分 $2\int_0^1 (1-\alpha)T^{-2\alpha}\log T\,d\alpha = 1 - (1-T^{-2})/(2\log T) \to 1$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $F(\alpha, T)$ 在 $|\alpha| \le 1 - \delta$ 紧子集上一致成立，边界 $\alpha = \pm 1$ 界定清晰；
  - `log_and_boundary_terms`: `PASS` — 核对 $T^{-2|\alpha|}\log T$ 尖峰积分在 $\alpha = 0$ 附近精确贡献 $1 + O(1/\log T)$；
  - `sign_and_parity`: `PASS` — $F(\alpha, T) \ge 0$、$r(u) = \mathrm{sinc}^2(\pi u) \ge 0$ 与 $2 - m_\rho \le \mathbf{1}_{m_\rho = 1}$ 不等式方向严密；
  - `effectiveness_clarity`: `CAVEAT` — 全文渐近 $o(1)$ 常数非有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — 已证部分严格假设 RH，对关联猜想则更强于 RH（`B11`）；
  - `scaling_edge_cases`: `PASS` — 检验了 $\alpha = 0, 1, 1.5$ 转折点与 GUE 核在 $u=0$ 处的零点排斥 $1 - \mathrm{sinc}^2(0) = 0$；
  - `citation_and_errata`: `PASS` — DOI `10.1090/pspum/024/9944`、PSPUM Vol. 24 pp. 181–193 与 OpenAlex `W4241324437` 核实一致；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §5 全部断言通过。

## 7. L3 正文与源码获取指引

- AMS 官方 DOI 落地页：`https://doi.org/10.1090/pspum/024/9944`（*Proc. Symp. Pure Math.* Vol. 24, 1973, pp. 181–193）
- 关联文献：[`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) · [`riemann-1859-primzahlen`](./riemann-1859-primzahlen.md) · [`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md)
