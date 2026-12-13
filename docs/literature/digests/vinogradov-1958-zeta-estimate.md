# A new estimate of the function ζ(1+it) (`vinogradov-1958-zeta-estimate`)

## 1. 元信息与适用定位

- **规范 ID**：`vinogradov-1958-zeta-estimate`
- **轨道 / 类型**：`classic` / `journal_paper`（俄文经典短文）
- **作者与出处**：I. M. Vinogradov，*Izvestiya Akademii Nauk SSSR. Seriya Matematicheskaya* 22(2) (1958), 161–164（俄文原题：*Новая оценка функции $\zeta(1+it)$*，[`Math-Net.Ru im3962`](https://www.mathnet.ru/eng/im3962)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（自 1958 年以来近七十年未被渐近超越的无条件无零点区域与 $3/5$ 指数素数定理余项奠基短文；须注明常数在 1958 原文非显式、由 N. M. Korobov 同年独立证得，且现代显式常数在中等高度反而不如经典 $1/(R\log t)$ 区域）
- **核心假设**：无条件（`unconditional`），1958 原文常数非有效（`constants_effective: false`；现代显式版由 Ford 2002 / MTY 2024 / Bellotti 2024 给出）
- **关联本仓障碍与模块**：无直接障碍绑定 · `ZeroFreeLogDerivBoundKit`、`ExplicitChebyshevMertensKit`、`ZetaGlobalZerosGrowthKit`

## 2. 核心问题与一页导读

自 de la Vallée Poussin (1899) 建立经典无零点区域 $\sigma > 1 - c/\log|t|$ 以来，半个多世纪内仅由 Littlewood (1922) 与 Chudakov (1936) 借 Weyl 差分法获得渐进突破。1958 年，I. M. Vinogradov（与 N. M. Korobov 同年独立完成）将高度优化的**维诺格拉多夫中值定理（Vinogradov's Mean Value Theorem）**应用于 $\zeta(\sigma+it)$ 的 Dirichlet 截断指数和 $\sum_{N < n \le 2N} n^{-it}$，在 $\sigma = 1$ 附近压出决定性的次幂界 $|\zeta(\sigma+it)| \ll |t|^{B(1-\sigma)^{3/2}} (\log|t|)^{2/3}$，从而无条件将无零点区域拓宽至 $(\log|t|)^{-2/3}(\log\log|t|)^{-1/3}$、将素数定理余项衰减指数由经典的 $1/2$ 跃升至 $3/5$。迄今近七十年，该渐近阶仍是无条件解析数论的最高纪录。

## 3. 核心定理、边界与定量结果

- **临界带右缘的 Richert–Vinogradov–Korobov 型增长界**：存在绝对常数 $B > 0$（现代显式由 Ford 2002 给出 $B = 4.45$、Bellotti 2024 给出 $B = 4.438$），使得对 $\frac{1}{2} \le \sigma \le 1$ 及 $|t| \ge 3$ 有
  $$|\zeta(\sigma + it)| \ll |t|^{B(1-\sigma)^{3/2}} (\log|t|)^{2/3}, \qquad \text{特别地 } |\zeta(1+it)| \ll (\log|t|)^{2/3}.$$
- **Vinogradov–Korobov 无零点区域**：存在绝对常数 $R > 0$（1958 原文非显式；现代显式纪录为 Ford 2002 $R = 57.54$、Mossinghoff–Trudgian–Yang 2024 $R = 55.241$、Bellotti 2024 $R = 54.004$ 且渐近 $48.0718$），使得 $\zeta(\sigma+it) \neq 0$ 于
  $$\sigma \ge 1 - \frac{1}{R\,(\log|t|)^{2/3}(\log\log|t|)^{1/3}} \qquad (|t| \ge 3).$$
- **素数定理 3/5 指数余项**：由显式公式在无零点宽度 $\nu(T) = c (\log T)^{-2/3}(\log\log T)^{-1/3}$ 下作鞍点极小化 $\min_T (\nu(T)\log x + \log T)$，取 $\log T \asymp (\log x)^{3/5}(\log\log x)^{-1/5}$，无条件推出
  $$\psi(x) = x + O\!\left(x \exp\!\left(-c\,(\log x)^{3/5}(\log\log x)^{-1/5}\right)\right), \qquad \pi(x) = \operatorname{li}(x) + O\!\left(x \exp\!\left(-c\,(\log x)^{3/5}(\log\log x)^{-1/5}\right)\right).$$

## 4. 关键方法机制与本仓工具库衔接

1. **多项式相位逼近与中值定理引擎**：将 $n^{-it} = e\!\left(-\frac{t}{2\pi}\log n\right)$ 在短区间 $n = N + m$ 上按 Taylor 展开为高次多项式相位 $\sum_{j=1}^k \alpha_j m^j$，借维诺格拉多夫中值定理（该中值定理的主猜想后于 2016 年由 Bourgain–Demeter–Guth 与 Wooley 彻底证毕，但在 $k$ 随 $\log t / \log N$ 增长的体制下其对 $B$ 的影响仅改善常系数而非 $3/2$ 指数）压制指数和的幂次，进而输入至 3-4-1 零点排斥框架（见 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md)）。
2. **与本仓 Lean 4 工具模块的衔接**：
   - `ZeroFreeLogDerivBoundKit` 与 `ZetaGlobalZerosGrowthKit` 提供了抽象无零点函数 $\nu(t)$ 到 $|\zeta'/\zeta|$ 界及零点计数控制的通用接口；
   - `ExplicitChebyshevMertensKit` 衔接将无零点区域转化为显式 $\psi(x), \pi(x)$ 余项的分析链路；相关显式 PNT 后继文献见 [`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md) 与 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)。

## 5. 已知勘误、边界局限与排雷警示

- **1958 原文无显式常数**：4 页俄文短文只给出存在性常数 $c > 0$；任何需要显式数值界的应用必须改引现代显式文献（Ford 2002、Mossinghoff–Trudgian–Yang 2024、Bellotti 2024）。
- **独立优先权标注**：N. M. Korobov (1958) 同年独立得到同阶估计，文献中应规范称作 **Vinogradov–Korobov 无零点区域**。
- **天文尺度的数值交叉陷阱**：尽管 $3/5 > 1/2$ 且 $(\log t)^{2/3}(\log\log t)^{1/3} = o(\log t)$，但由于 VK 显式常数 $R_2 \approx 54.004$ 远大于现代经典常数 $R_1 \approx 5.558691$，Python 精确计算显示两者无零点宽度的交叉点高达 $\log t^* \approx 8271.7$（$t^* \approx e^{8271.7}$），而对应 PNT 衰减因子（Johnston–Yang 2023 经典 $a = 0.8274$ vs Ford 2002 VK $c = 0.2098$）的交叉点更高达 $\log x^* \approx 3.53\times 10^8$。在可计算及中等理论尺度下切勿盲目假定 VK 显式界强于经典界。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（Math-Net.Ru `im3962` 官方记录 + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §2 & §4 独立断言）
- **核查范围声明**：本次核查基于 Math-Net.Ru 官方门户 `im3962` 俄文书目记录、Titchmarsh Ch. 6 与现代显式文献（Ford 2002、MTY 2024、Bellotti 2024）的定理交叉比对，以及纯标准库 Python 对经典与 VK 无零点区域及 PNT 衰减项精确交叉点的数值二分验证，未对 1958 俄文 4 页扫描 PDF 执行全文 OCR。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 2 & 4]`）**：
  - **指数严格性**：精确有理验证 $3/5 > 1/2$ 与鞍点缩放机制；
  - **无零点宽度交叉精确二分**：对比 MTY 2024 经典 $1/(5.558691\log t)$ 与 Bellotti 2024 VK $1/(54.004(\log t)^{2/3}(\log\log t)^{1/3})$，在 $\log t = 100$ 时经典严格更宽，在 $\log t = 10{,}000$ 时 VK 严格更宽，精确交叉点 $\log t^* = 8271.7$；
  - **PNT 衰减因子交叉精确二分**：对比 $0.8274(\log x)^{1/2}$ 与 $0.2098(\log x)^{3/5}(\log\log x)^{-1/5}$，在 $\log x = 10^3$ 时经典衰减占优，在 $\log x = 10^9$ 时 VK 衰减占优，精确交叉点 $\log x^* = 3.53 \times 10^8$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 渐近无零点区域与 PNT 余项表述对大 $|t|, x$ 一致成立；
  - `log_and_boundary_terms`: `PASS` — $(\log|t|)^{2/3}(\log\log|t|)^{1/3}$ 与鞍点导出的 $(\log x)^{3/5}(\log\log x)^{-1/5}$ 量纲精确匹配；
  - `sign_and_parity`: `PASS` — 依赖 3-4-1 正性与指数和模长上界，无符号歧义；
  - `effectiveness_clarity`: `CAVEAT` — 1958 原文常数非显式，现代显式化须另引 Ford / MTY / Bellotti；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件，零循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 显式常数在 $\log t < 8271.7$ 与 $\log x < 3.53\times 10^8$ 上反而不如经典区域，须按尺度分段切换；
  - `citation_and_errata`: `CAVEAT` — 须注明与 N. M. Korobov (1958) 独立同步发现及现代显式文献接力；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §2 & §4 全部断言通过。

## 7. L3 正文与源码获取指引

- Math-Net.Ru 官方俄文原文页：`https://www.mathnet.ru/eng/im3962`（*Izv. Akad. Nauk SSSR Ser. Mat.* 22(2) (1958), 161–164）
- 关联文献：[`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) · [`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md) · [`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md)
