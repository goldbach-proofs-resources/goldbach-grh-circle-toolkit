# Sur la fonction ζ(s) de Riemann et le nombre des nombres premiers inférieurs à une limite donnée (`dlvp-1899-zeta-zero-free`)

## 1. 元信息与适用定位

- **规范 ID**：`dlvp-1899-zeta-zero-free`
- **轨道 / 类型**：`classic` / `journal_paper`（法文历史奠基长文，公版）
- **作者与出处**：Charles-Jean de la Vallée Poussin，*Mémoires couronnés et autres mémoires publiés par l'Académie Royale des Sciences, des Lettres et des Beaux-Arts de Belgique* 59(1) (1899), 1–74
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（经典无零点区域与素数定理定量余项的百年奠基文献，3-4-1 论证完全严谨且常数有效；但原文常数 $R \approx 30.4679$ 已被现代显式纪录大幅压紧，渐近形状在极高处被 Vinogradov–Korobov 超越）
- **核心假设**：无条件（`unconditional`），常数原则有效（`constants_effective: true`）
- **关联本仓障碍与模块**：无直接障碍绑定 · `ZeroFreeLogDerivBoundKit`、`ExplicitChebyshevMertensKit`、`ZetaHadamardClosureKit`

## 2. 核心问题与一页导读

1896 年 Hadamard 与 de la Vallée Poussin 各自独立证得 $\zeta(1+it) \neq 0$ 并完成素数定理 $\pi(x) \sim \operatorname{li}(x)$ 的定性证明，但未给出误差项的衰减速率。三年后，de la Vallée Poussin 在这篇 74 页的经典法文长文中，以极简的非负三角多项式 $3 + 4\cos\theta + \cos 2\theta = 2(1+\cos\theta)^2 \ge 0$ 结合 Hadamard 对数导数部分分式展开，首次将 $\operatorname{Re}(s)=1$ 边界上的定性无零点推进为**定量无零点区域** $\sigma > 1 - \frac{c}{\log(|t|+2)}$，并借 Perron 截断围道积分与鞍点平衡导出经典素数定理余项 $\pi(x) = \operatorname{li}(x) + O(x\exp(-a\sqrt{\log x}))$，一举回答了 Gauss 与 Chebyshev 遗留的「$\operatorname{li}(x)$ 是否严格优于一切 $x/(\log x - A)$ 近似」的百年问题。

## 3. 核心定理、边界与定量结果

- **3-4-1 非负三角恒等式与欧拉乘积推论**：对一切实数 $\theta$，
  $$3 + 4\cos\theta + \cos(2\theta) = 2(1 + \cos\theta)^2 \ge 0,$$
  代回 $\sigma > 1$ 的欧拉乘积对数展开 $\operatorname{Re}\log\zeta(\sigma+it) = \sum_{n \ge 2} \frac{\Lambda(n)}{n^\sigma \log n}\cos(t\log n)$，立得
  $$\left|\zeta(\sigma)^3\,\zeta(\sigma+it)^4\,\zeta(\sigma+2it)\right| \ge 1 \qquad (\sigma > 1,\; t \in \mathbb{R}).$$
- **经典定量无零点区域**：存在显式常数 $R > 0$（1899 原文得 $R \approx 30.4679$，历史综述亦见 $34.82$ 口径；现代显式最优为 Mossinghoff–Trudgian–Yang 2024 的 $R = 5.558691$，对 $|t| \ge 2$），使得 $\zeta(\sigma+it) \neq 0$ 在区域
  $$\sigma \ge 1 - \frac{1}{R \log(|t| + 2)}$$
  内无条件成立。
- **经典素数定理定量余项**：存在显式常数 $a > 0$，使得
  $$\psi(x) = x + O\!\left(x \exp(-a\sqrt{\log x})\right), \qquad \pi(x) = \operatorname{li}(x) + O\!\left(x \exp(-a\sqrt{\log x})\right).$$
  其指数 $1/2$ 直接来自显式公式误差 $x^{-\frac{c}{\log T}} + T^{-1}$ 的鞍点极小化 $\min_{T} \left(\frac{c}{\log T}\log x + \log T\right) = 2\sqrt{c\log x}$。

## 4. 关键方法机制与本仓工具库衔接

1. **非负余弦多项式 + 对数导数压制机制**：将 $3 + 4\cos\theta + \cos 2\theta \ge 0$ 施于 $-\frac{\zeta'}{\zeta}(s)$，转化为
   $$3\left(-\frac{\zeta'}{\zeta}(\sigma)\right) + 4\operatorname{Re}\left(-\frac{\zeta'}{\zeta}(\sigma+it)\right) + \operatorname{Re}\left(-\frac{\zeta'}{\zeta}(\sigma+2it)\right) \ge 0,$$
   再把 $s=1$ 极点主部 $3/(\sigma-1)$ 与假定零点 $\rho = \beta + i\gamma$ 的极点贡献 $-4/(\sigma-\beta)$ 竞争，在最优步长 $\sigma - 1 = \lambda/\log|t|$ 处推出 $1 - \beta \ge \frac{1}{R\log|t|}$。后续 Stechkin、Kadiri 与 Mossinghoff–Trudgian–Yang 通过更高阶非负三角多项式 $\sum_{k=0}^d a_k \cos(k\theta) \ge 0$ 与更精零点和估计不断压低 $R$。
2. **与本仓 Lean 4 工具模块的衔接**：
   - `ZeroFreeLogDerivBoundKit` 形式化了无零点区域内 $|\zeta'/\zeta|$ 界与从无零点宽度推导对数导数控制的接口；
   - `ZetaHadamardClosureKit` 提供上述证明所必需的 Hadamard 部分分式表示；
   - `ExplicitChebyshevMertensKit` 衔接由经典无零点区域驱动的 $\psi(x), \theta(x), \pi(x)$ 显式误差框架，并与 [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md) 构成完整显式链。

## 5. 已知勘误、边界局限与排雷警示

- **1899 原常数已被大幅超越**：现代显式计算切勿使用 1899 原文 $R \approx 30.4679$；经典形状的现代显式最优常数已收紧至 $R = 5.558691$（Mossinghoff–Trudgian–Yang 2024），且 PNT 显式经典衰减常数已推进至 $a = 0.8274$（Johnston–Yang 2023）。
- **与 Vinogradov–Korobov (1958) 的分域适用性**：在渐近极限 $|t| \to \infty$ 上，[`vinogradov-1958-zeta-estimate`](./vinogradov-1958-zeta-estimate.md) 将宽度改进至 $c/(\log|t|)^{2/3}(\log\log|t|)^{1/3}$、PNT 余项指数由 $1/2$ 提升至 $3/5$；但 Python 精确二分表明，即使使用现代显式常数，经典区域在 $\log|t| < 8271.7$（$t < e^{8271.7}$）以及 PNT 在 $\log x < 3.53 \times 10^8$ 时依然**严格更优**——因此在绝大多数工程与显式有限验证尺度中，de la Vallée Poussin 经典形状仍是主力。
- **迁移到 Dirichlet $L$-函数时的 Siegel 零点陷阱**：将 3-4-1 技巧推广到实本原特征 $\chi \bmod q$ 时，$\chi^2 = \chi_0$ 导致 $L(s, \chi^2)$ 在 $s=1$ 处仍有极点，从而可能残留至多一个实例外零点 $\beta_1$（Landau–Siegel 零点）；处理该零点将迫使常数非有效化（见 [`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（Internet Archive 1899 公版档案 + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §2 & §4 独立断言）
- **核查范围声明**：本次核查基于 Internet Archive 托管的 1899 比利时皇家科学院公版书目记录、标准专著（Titchmarsh Ch. 3、Davenport Ch. 13）对 3-4-1 证明及 $R \approx 30.4679$ 历史常数的交叉核对，以及纯标准库 Python 对 3-4-1 恒等式、欧拉乘积不等式与现代显式交叉阈值的独立验算，未对 74 页法文原始扫描件执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 2 & 4]`）**：
  - **3-4-1 精确代数与网格核验**：以精确 `Fraction` 核验多项式系数 $3 + 4c + (2c^2-1) \equiv 2(1+c)^2$，并在 $[0, 2\pi]$ 上 10,001 个均匀格点验证误差 $< 10^{-14}$ 且非负（最小值 $0$ 于 $\theta = \pi$ 达到）；
  - **欧拉乘积不等式直接数值检验**：利用 Euler–Maclaurin $\zeta(s)$ 在 $\sigma \in \{1.05, 1.1, 1.25\}$ 与 $t \in \{5.0, 14.134725, 21.022\}$ 全部 9 组点上实测 $|\zeta(\sigma)^3 \zeta(\sigma+it)^4 \zeta(\sigma+2it)|$，最小值为 `6.6214 >= 1`；
  - **经典 vs Vinogradov–Korobov 精确交叉点**：对比现代经典常数 $R_1 = 5.558691$（MTY 2024）与 VK 常数 $R_2 = 54.004$（Bellotti 2024），无零点宽度精确交叉于 $\log t^* = 8271.7$；对比 PNT 衰减项 $0.8274\sqrt{\log x}$ 与 $0.2098(\log x)^{3/5}(\log\log x)^{-1/5}$，精确交叉于 $\log x^* = 3.53\times 10^8$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 3-4-1 恒等式对一切实数 $\theta$、欧拉乘积不等式对一切 $\sigma > 1, t \in \mathbb{R}$ 一致成立；
  - `log_and_boundary_terms`: `PASS` — 核对 $\log(|t|+2)$ 低高度正则化与鞍点 $\log T \asymp \sqrt{\log x}$ 匹配；
  - `sign_and_parity`: `PASS` — $3 + 4\cos\theta + \cos 2\theta \ge 0$ 与对数导数负号方向完全一致；
  - `effectiveness_clarity`: `PASS` — 1899 原文对 $\zeta(s)$ 给出了完全有效的显式常数；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件，仅依赖 Hadamard 1893 乘积定理与欧拉乘积；
  - `scaling_edge_cases`: `PASS` — 精确量化了中等高度经典区域胜出与极高处 VK 胜出的分域阈值；
  - `citation_and_errata`: `CAVEAT` — 1899 常数已被现代显式界大幅收紧，历史综述中亦同时流传 $30.4679$ 与 $34.82$ 两种口径；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §2 & §4 全部断言通过。

## 7. L3 正文与源码获取指引

- Internet Archive 公版数字化扫描件（法文，pp. 1–74）：`https://archive.org/details/surlafonctionze00pousgoog`
- 关联经典与现代衔接：[`riemann-1859-primzahlen`](./riemann-1859-primzahlen.md) · [`vinogradov-1958-zeta-estimate`](./vinogradov-1958-zeta-estimate.md) · [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md) · [`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md)
