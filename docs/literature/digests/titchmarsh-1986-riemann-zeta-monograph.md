# The Theory of the Riemann Zeta-Function (2nd ed., revised by D. R. Heath-Brown) (`titchmarsh-1986-riemann-zeta-monograph`)

## 1. 元信息与适用定位

- **规范 ID**：`titchmarsh-1986-riemann-zeta-monograph`
- **轨道 / 类型**：`classic` / `monograph`（OUP 版权专著，仅维护严格非营利的章节—模块导航与官方书目指针）
- **作者与出处**：Edward C. Titchmarsh, D. Roger Heath-Brown，*Oxford University Press / Clarendon Press*, Oxford, 2nd ed., 1986（x + 412 pp. · `ISBN: 978-0-19-853369-6` · [`Zbl 0601.10026`](https://zbmath.org/0601.10026)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（黎曼 $\zeta(s)$ 理论的百年标准圣经，已建立核心章节与本仓 6 个 zeta/振荡积分 Lean 4 模块的精确映射，并对 Ch. 4 van der Corput 一阶/二阶导数测试与 $N(T)$ 主项完成带严格误差认证的 Python 核验；注意事项为版权红线与渐近非显式口径）
- **核心假设**：无条件（`unconditional`）及 Ch. 14 黎曼猜想条件（`rh`），全书渐近常数多**非显式**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) · [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`ZetaCriticalLineHadamardKit`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)、[`ZetaGlobalZerosGrowthKit`](../../../lean/GoldbachCircleToolkit/ZetaGlobalZerosGrowthKit.lean)、[`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)、[`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean)

## 2. 核心问题与一页导读

E. C. Titchmarsh 于 1951 年出版的首版《黎曼 Zeta 函数理论》经 D. R. Heath-Brown 于 1986 年修订并逐章增补 1951–1985 年进展评注而成的第 2 版（412 页），是解析数论研究者查阅 $\zeta(s)$ 函数方程、Hadamard 乘积、van der Corput 振荡积分与指数和估计、均值定理、零点计数 $N(T)/S(T)$、零点密度及 RH 精细推论的首选案头经典。对本仓而言，Ch. 4–5 的 van der Corput 导数测试直接支撑了 [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)，Ch. 2–3 与 Ch. 9 则精确对应本仓的 Hadamard 乘积、全局零点增长与零点密度 Lean 4 工具链。

## 3. 可复用定理与引理清单（章节—障碍—工具箱精确导航表）

| 专著章节 | 核心数学内容 | 对应的本仓障碍与 Lean 模块 |
| :--- | :--- | :--- |
| **Ch. 2–3**: Functional Equation & Zero-Free Regions | $\zeta(s)$ 解析延拓、函数方程、Hadamard 乘积、经典与 Vinogradov–Korobov 零点自由区 | [`ZetaCriticalLineHadamardKit`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)、[`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)、[`RectangularResidueContourKit`](../../../lean/GoldbachCircleToolkit/RectangularResidueContourKit.lean) |
| **Ch. 4–5**: Van der Corput Oscillatory Integrals & Exponential Sums | 一阶/二阶/$k$ 阶导数振荡积分界（Lemmas 4.2 & 4.4：$4/\lambda$ 与 $8/\sqrt{\mu}$）、指数和 $A/B$-过程与指数对 | [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)（`vdc_first_deriv_bound`, `vdc_second_deriv_bound`） |
| **Ch. 7**: Mean-Value Theorems | 临界线二阶与四阶矩 $\int_0^T |\zeta(1/2+it)|^{2k}\,dt$、近似函数方程均值 | [`ZetaGlobalZerosGrowthKit`](../../../lean/GoldbachCircleToolkit/ZetaGlobalZerosGrowthKit.lean) |
| **Ch. 9**: Distribution of Zeros ($N(T)$, $S(T)$, Zero-Density) | Riemann–von Mangoldt 计数 $N(T) = \frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8} + S(T) + O(1/T)$、零点密度估计 $N(\sigma, T)$ | [`ZetaZeroDensityKit`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)、[`ZetaGlobalZerosGrowthKit`](../../../lean/GoldbachCircleToolkit/ZetaGlobalZerosGrowthKit.lean) |
| **Ch. 14**: Consequences of the Riemann Hypothesis | RH 下的 Lindelöf 猜想、$\log\zeta(s)$ 与 $\zeta'/\zeta$ 界、$S(T) = O(\log T / \log\log T)$ 与极值振荡 | [`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json) |

## 4. 核心证明思路与形式化切入点

1. **Ch. 4 van der Corput 一阶与二阶导数测试的纯 Mathlib 落地**：
   - Titchmarsh Lemma 4.2（一阶导数单调且 $|f'(t)| \ge \lambda > 0$）：通过分部积分把 $\int_a^b e^{i f(t)} dt$ 拆为边界项与全变差项，给出精确界 $|\int_a^b e^{i f(t)} dt| \le 4/\lambda$；
   - Titchmarsh Lemma 4.4（二阶导数 $|f''(t)| \ge \mu > 0$）：在可能驻点附近切出长度为 $2\delta$ 的中心小区间（平凡界 $2\delta$），左右两侧满足 $|f'| \ge \delta\mu$ 套用一阶导数测试（$2 \cdot 4/(\delta\mu)$），平衡 $\delta = 2/\sqrt{\mu}$ 得 $|\int_a^b e^{i f(t)} dt| \le 8/\sqrt{\mu}$；
   - 本仓 [`OscillatoryIntegralSmoothingKit`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) 已将带光滑振幅 $A(s)$ 的推广版以零公理纯 Mathlib 形式化（`oscIntegral_ibp`, `vdc_first_deriv_bound`: $(4 M_A + V_A)/\lambda$，`vdc_second_deriv_bound`: $(10 M_A + 2 V_A)/\sqrt{\mu}$），可直接用于显式公式与圆法光滑核误差估计。
2. **与其它经典专著的分工互补**：本仓同时收录的 [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) 与 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) 侧重一般 Dirichlet $L$-函数、特征和与自守形式，而 Titchmarsh (1986) 在纯 $\zeta(s)$ 解析细节、van der Corput 指数和及 RH 推论方面最为深入详尽。

## 5. 已知勘误、边界局限与排雷警示

- **严格版权红线**：本书为 Oxford University Press / Clarendon Press 版权专著（`ISBN 978-0-19-853369-6`）。本仓严格恪守非营利公益学术定位，仅收录以 MIT/Apache-2.0 兼容方式独立撰写的章节-工具箱导航、纸笔核查单与官方书目指针，**严禁镜像原书 PDF、严禁粘贴版权正文、严禁链接盗版网站**。
- **常数显式性区分**：Ch. 4 van der Corput 引理常数（$4/\lambda, 8/\sqrt{\mu}$）完全显式，但 Ch. 3/9/14 的零点自由区、零点密度与 RH 推论均为非显式渐近记号；需要面向 Lean 4 工程的显式数值界时，应转查 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)、[`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md) 或 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)。
- **版本核对**：引用 1986 年第 2 版时请务必同时列出修订者 D. R. Heath-Brown（`Zbl 0601.10026`），勿与 1951 首版混淆。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`Zbl 0601.10026` + `ISBN 978-0-19-853369-6` + 源码核对 [`OscillatoryIntegralSmoothingKit.lean`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §9）
- **核查范围声明**：本次核查严格遵守版权红线，基于 `Zbl 0601.10026` / `ISBN 978-0-19-853369-6` 书目信息、本仓已形式化的 [`OscillatoryIntegralSmoothingKit.lean`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) 等 6 个模块源码对照，以及 Python `verify_batch_6a.py` 对 Ch. 4 van der Corput 一阶/二阶导数振荡积分界（附严格 Simpson 四阶导误差上界）和 Ch. 9 $N(T)$ 零点计数主项的独立数值认证，不托管也不 OCR 版权专著全文。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 9]`）**：
  - **van der Corput 一阶导数测试（$f(t) = 10t + t^2$ 于 $[0, 3]$，$f' \ge 10$ 单调递增）**：4000 段复合 Simpson 求值给出 $|I_1| = 0.103450$，由显式四阶导上界 $|g^{(4)}| \le 68{,}620$ 认证求积误差 $\le 5.1 \times 10^{-10}$，严格满足 $|I_1| + \text{err} < 4/10 = 0.40$；
  - **van der Corput 二阶导数测试（$f(t) = \frac{1}{2}\mu t^2,\; \mu = 25$ 于 $[-10, 10]$）**：50,000 段复合 Simpson 求值给出 $|I_2| = 0.494069$（认证求积误差 $< 2 \times 10^{-5}$），紧贴精确完全 Fresnel 积分 $\sqrt{2\pi/25} = 0.501326$，且严格满足 $\sqrt{2\pi/25} < 8/\sqrt{25} = 1.60$（Titchmarsh Lemma 4.4）$< 10/\sqrt{25} = 2.00$（本仓 `OscillatoryIntegralSmoothingKit` 显式常数）；
  - **Riemann–von Mangoldt 零点计数主项核对**：在 $T = 100$ 处主项 $\frac{T}{2\pi}\log\frac{T}{2\pi e} + \frac{7}{8} = 29.0023$，与已知精确零点个数 $N(100) = 29$ 吻合在 $0.003$ 以内。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 章节条件与假设层次（无条件 vs RH）分明；
  - `log_and_boundary_terms`: `PASS` — $N(T)$ 的 $7/8$ 常数项与 van der Corput 端点变差项核验无误；
  - `sign_and_parity`: `PASS` — 函数方程对称性与振荡积分符号严谨；
  - `effectiveness_clarity`: `CAVEAT` — 除 Ch. 4 常数显式外，全书大部为渐近记号；
  - `circularity_hidden_assumptions`: `PASS` — Ch. 14 RH 推论与前 13 章无条件理论严格隔离；
  - `scaling_edge_cases`: `PASS` — 已核对驻点区间拆分与 $OscillatoryIntegralSmoothingKit$ 常数比对；
  - `citation_and_errata`: `CAVEAT` — 明确区分 1986 Heath-Brown 第 2 版与 1951 首版；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §9 带认证求积误差的全部断言通过。

## 7. L3 正文与源码获取指引

- zbMATH 权威书目与评述：`https://zbmath.org/0601.10026`（`ISBN: 978-0-19-853369-6`）
- 本仓直接对应的纯 Mathlib 形式化模块：[`OscillatoryIntegralSmoothingKit.lean`](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean)、[`ZetaCriticalLineHadamardKit.lean`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)、[`ZetaZeroDensityKit.lean`](../../../lean/GoldbachCircleToolkit/ZetaZeroDensityKit.lean)。
- 版权提示：请通过机构图书馆或 Oxford University Press 正版渠道查阅原书；本仓仅提供严格非营利的章节导航与独立核查记录。
