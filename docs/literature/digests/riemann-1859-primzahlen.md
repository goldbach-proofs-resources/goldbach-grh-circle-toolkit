# Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse (`riemann-1859-primzahlen`)

## 1. 元信息与适用定位

- **规范 ID**：`riemann-1859-primzahlen`
- **轨道 / 类型**：`classic` / `journal_paper`（德文历史奠基论文，公版）
- **作者与出处**：Bernhard Riemann，*Monatsberichte der Königlichen Preußischen Akademie der Wissenschaften zu Berlin*，1859 年 11 月，pp. 671–680
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（解析数论的诞生宣言：解析延拓与函数方程完全严谨，但 Hadamard 乘积、零点计数 $N(T)$ 与显式公式的条件收敛性在 1859 原文中为纲领性启发步骤，分别由 Hadamard 1893 与 von Mangoldt 1895/1905 完成严格证明；黎曼猜想本身仍为未证猜想）
- **核心假设**：无条件（解析延拓、函数方程、显式公式）；黎曼猜想（`rh`，在文中作为猜想提出）
- **关联本仓障碍与模块**：`B11-beyond-grh-zero-conjectures` · `ZetaCriticalLineHadamardKit`、`ZetaGlobalZerosGrowthKit`、`ZetaHadamardClosureKit`、`MontgomeryExplicitFormulaKit`

## 2. 核心问题与一页导读

在 1859 年这篇仅十页却改变整个数论版图的唯一数论论文中，Bernhard Riemann 将 Euler 仅在实半平面 $\operatorname{Re}(s) > 1$ 讨论的乘积函数 $\zeta(s) = \sum_{n=1}^{\infty} n^{-s} = \prod_p (1 - p^{-s})^{-1}$ 推进至整个复平面 $\mathbb{C}$。Riemann 证明了 $\zeta(s)$ 除 $s=1$ 处一阶极点外全平面解析，通过 Jacobi $\theta$-函数的 Mellin 变换建立完备函数方程 $\xi(s) = \xi(1-s)$，并用 Mellin 反演把素数幂加权计数函数 $J(x) = \sum_{k \ge 1} \frac{1}{k}\pi(x^{1/k})$ 表达为主项 $\operatorname{li}(x)$ 与 $\zeta(s)$ 全体非平凡零点 $\rho$ 的振荡叠加 $-\sum_\rho \operatorname{li}(x^\rho)$。在讨论 $\xi(\frac{1}{2}+it)$ 零点分布时，他顺笔写下了后来位列千禧年七大难题之首的**黎曼猜想（RH）**——所有非平凡零点均位于临界线 $\operatorname{Re}(s) = \frac{1}{2}$ 上。

## 3. 核心定理、边界与定量结果

- **解析延拓与完备函数方程（1859 原文严谨建立）**：定义完备函数
  $$\xi(s) = \frac{1}{2} s(s-1)\,\pi^{-s/2}\,\Gamma\!\left(\frac{s}{2}\right)\zeta(s),$$
  则 $\xi(s)$ 为整函数，满足对称关系
  $$\xi(s) = \xi(1-s) \qquad (\forall s \in \mathbb{C}),$$
  且对实数 $t$ 有 $\xi(\frac{1}{2}+it) \in \mathbb{R}$。Riemann 给出两条独立证明：一是绕正实轴的 Hankel 围道积分，二是利用 $\psi_{\theta}(x) = \sum_{n=1}^{\infty} e^{-\pi n^2 x}$ 的模变换关系 $2\psi_\theta(x) + 1 = x^{-1/2}(2\psi_\theta(1/x) + 1)$ 作 Mellin 积分。
- **黎曼显式公式（1859 提出，von Mangoldt 1895 严格证明）**：记 $J(x) = \sum_{k \ge 1} \frac{1}{k}\pi(x^{1/k})$（在素数幂跳点取左右极限平均 $J^*(x) = \frac{1}{2}(J(x+0)+J(x-0))$），对 $x > 1$ 有
  $$J^*(x) = \operatorname{li}(x) - \sum_{\rho} \operatorname{li}(x^\rho) - \log 2 + \int_x^\infty \frac{dt}{t(t^2-1)\log t},$$
  其中 $\sum_\rho$ 须按对称配对 $\lim_{T \to \infty} \sum_{|\operatorname{Im}\rho| \le T}$ 条件求和；素数计数函数 $\pi(x)$ 经 Möbius 反演复原为 $\pi(x) = \sum_{k \ge 1} \frac{\mu(k)}{k} J(x^{1/k})$。
- **零点计数渐近与黎曼猜想**：提出临界带内高度 $\le T$ 的非平凡零点个数 $N(T) \sim \frac{T}{2\pi}\log\frac{T}{2\pi e}$（后由 von Mangoldt 1905 严格证明为 $N(T) = \frac{T}{2\pi}\log\frac{T}{2\pi e} + O(\log T)$），并猜想全体非平凡零点满足 $\operatorname{Re}(\rho) = \frac{1}{2}$。

## 4. 关键方法机制与本仓工具库衔接

1. **复分析与素数分布的对偶桥梁**：将欧拉乘积取对数 $\log\zeta(s) = s \int_0^\infty J(x) x^{-s-1}\,dx$，把离散的素数幂分布转化为复变函数的零极点与增长阶问题，奠定了后续 Hadamard–de la Vallée Poussin 素数定理证明（见 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md)）及全部显式公式与圆法主弧零点分析的共同根基。
2. **与本仓 Lean 4 工具模块的直接对应**：
   - `ZetaCriticalLineHadamardKit` 与 `ZetaHadamardClosureKit` 对应 Hadamard (1893) 补全的 $\xi(s)$ 整函数一阶乘积展开与对数导数部分分式；
   - `ZetaGlobalZerosGrowthKit` 对应由 $\xi(s)$ 增长阶与零点密度导出的全局零点界；
   - `MontgomeryExplicitFormulaKit` 对应 von Mangoldt 严格化后的 Chebyshev 函数 $\psi(x)$ 显式公式及其光滑权变体。

## 5. 已知勘误、边界局限与排雷警示

- **1859 原文的非完全严格步骤**：Riemann 在 1859 短文中对四项关键断言仅给了纲领性论述，直至三十余年后才由他人逐一补全严格证明：（1）$\xi(s)$ 的 Hadamard 无穷乘积分解（Hadamard 1893）；（2）零点计数公式 $N(T)$ 的精确余项（von Mangoldt 1905）；（3）显式公式中对 $\rho$ 条件求和次序与积分交换的合法性（von Mangoldt 1895）；（4）黎曼猜想本身至今未在传统同行评审意义下获证。引用 1859 原文时切勿将其中的启发式推论等同于已由 Riemann 本人严格证毕的定理。
- **主值 $\operatorname{li}(x)$ 与偏移 $\operatorname{Li}(x)$ 的常数差陷阱**：Riemann 显式公式中的主项是柯西主值 $\operatorname{li}(x) = \operatorname{li}(2) + \int_2^x \frac{dt}{\log t}$（其中 $\operatorname{li}(2) \approx 1.04516378$），而非某些文献定义的 $\operatorname{Li}(x) = \int_2^x \frac{dt}{\log t}$；数值检验 $-\log 2$ 常数项时若混用两者会出现约 $1.045$ 的系统偏移。
- **跳点归一化与非显式性**：在素数幂处必须使用半值平均 $J^*(x)$；原文未给出显式有限高度误差常数（`constants_effective: false`），现代显式素数估计请查阅 [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md) 及 [`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（CMI / Wilkins 公版档案 + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §1 独立断言）
- **核查范围声明**：本次核查基于 Clay Mathematics Institute 与 Trinity College Dublin (David R. Wilkins) 维护的 1859 公版转录书目元信息、权威专著（Titchmarsh *Theory of the Riemann Zeta-Function* 与 Edwards *Riemann's Zeta Function*）对 1859 启发式步骤与后续 Hadamard/von Mangoldt 严格化边界的交叉核对，以及纯标准库 Python 对 $\zeta(s)$、$\xi(s)=\xi(1-s)$、首个非平凡零点与 $J(x)$ 的独立数值复算，未对 1859 柏林科学院德文印刷原件执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 1]`）**：
  - **精确 Bernoulli 与 Euler–Maclaurin $\zeta(s)$ 自检**：复 $\Gamma(z)$ 通过反射恒等式 $|\Gamma(\frac{1}{2}+it)|^2 = \pi/\cosh(\pi t)$（误差 $< 10^{-12}$），Euler–Maclaurin 精确复现 $\zeta(2)=\pi^2/6$、$\zeta(4)=\pi^4/90$、$\zeta(0)=-1/2$、$\zeta(-1)=-1/12$（误差 $< 10^{-12}$）；
  - **完备函数方程 $\xi(s) = \xi(1-s)$ 数值核验**：在三个非平凡复点 $s \in \{0.3+5i,\; 0.7+14.134725i,\; 0.25+21.02204i\}$ 上测得最大相对误差 `2.08e-14`（断言 `< 1e-11`）；
  - **首个非平凡零点定位与变号夹逼**：测得 $|\zeta(\frac{1}{2}+14.134725141734693i)| = 1.75\times 10^{-15}$，且实函数 $\xi(\frac{1}{2}+it)$（虚部 $< 10^{-12}$）在 $[14.13, 14.14]$ 两端严格异号；
  - **素数幂函数 $J(x)$ 对标 $\operatorname{li}(x)$**：精确算得 $J(100) = 28.5333$（$\operatorname{li}(100) = 30.1261,\; \pi(100) = 25$）、$J(1000) = 176.6956$（$\operatorname{li}(1000) = 177.6097,\; \pi(1000) = 168$）、$J(10000) = 1247.0980$（$\operatorname{li}(10000) = 1246.1372,\; \pi(10000) = 1229$），全部满足 $|J(x)-\operatorname{li}(x)| < |\pi(x)-\operatorname{li}(x)|$ 且远小于 $\sqrt{x}$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 1859 原文未对 $\sum_\rho \operatorname{li}(x^\rho)$ 条件收敛次序与 $N(T)$ 余项作严格一致化，由 von Mangoldt (1895/1905) 补全；
  - `log_and_boundary_terms`: `PASS` — 核实主值 $\operatorname{li}(x)$、$-\log 2$ 常数项与素数幂跳点半值约定；
  - `sign_and_parity`: `PASS` — $\xi(s)=\xi(1-s)$ 对称性与 $\xi(\frac{1}{2}+it)$ 实值变号核验无误；
  - `effectiveness_clarity`: `CAVEAT` — 原文属纯理论纲领，未给出显式数值误差常数；
  - `circularity_hidden_assumptions`: `CAVEAT` — 原文中的 Hadamard 乘积与显式公式依赖尚未证毕的整函数阶理论（Hadamard 1893 补证），RH 为未证猜想；
  - `scaling_edge_cases`: `PASS` — 验证 $s=0, -1, 2, 4$ 特殊点及 $J(x)$ 去除 $-\frac{1}{2}\operatorname{li}(\sqrt{x})$ 主偏差的尺度表现；
  - `citation_and_errata`: `PASS` — 1859 年 11 月柏林科学院公报出处与公版转录源核对一致；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §1 全部非平凡断言高精通过。

## 7. L3 正文与源码获取指引

- Clay Mathematics Institute 托管 Wilkins 英译公版 PDF：`https://www.claymath.org/wp-content/uploads/2023/04/Wilkins-translation.pdf`
- Trinity College Dublin (David R. Wilkins) 德文/英译公版档案：`https://www.maths.tcd.ie/pub/HistMath/People/Riemann/Zeta/`
- Clay Mathematics Institute 黎曼猜想专题页：`https://www.claymath.org/millennium-problems/riemann-hypothesis/`
- 关联专著与后续文献：[`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md) · [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md)
