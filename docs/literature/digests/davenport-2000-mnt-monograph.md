# Multiplicative Number Theory (3rd ed.) (`davenport-2000-mnt-monograph`)

## 1. 元信息与适用定位

- **规范 ID**：`davenport-2000-mnt-monograph`
- **轨道 / 类型**：`classic` / `monograph`（版权专著，仅维护非营利章节导航与书目指针）
- **作者与出处**：Harold Davenport（第 2、3 版由 Hugh L. Montgomery 修订），*Graduate Texts in Mathematics* 74, Springer-Verlag New York, 3rd ed., 2000（xiv + 177 pp. · `ISBN: 978-0-387-95097-6` · `Zbl 1002.11001`；注：Crossref DOI `10.1007/978-1-4757-5927-3` 归属 1980 年第 2 版）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（解析乘性数论最凝练的经典教材；已用 Python 独立验证原特征 Gauss 和 $|\tau(\chi)|^2 = q$、模 8 非原特征 Gauss 和为零与 Pólya–Vinogradov 界；注意事项在于 Ch. 21/22/28 非有效常数、第 2 版与第 3 版 DOI 区分，以及 Springer 版权零镜像红线）
- **核心假设**：无条件（`unconditional`）、RH（`rh`）与 GRH（`grh`），渐近常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) · [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)

## 2. 核心问题与一页导读

Harold Davenport 的 *Multiplicative Number Theory*（由 Hugh L. Montgomery 修订的第 3 版，仅 177 页、28 个精炼短章）是进入解析数论与等差数列素数分布的最短主干路线。与 552 页百科式的 [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) 相比，Davenport 的最大优势在于「零冗余直达核心」：前 16 章迅速建立 Dirichlet 特征、原特征 Gauss 和、完备 $L$-函数函数方程、Hadamard 乘积与显式公式；后 12 章一气呵成证明素数定理、Siegel 定理与 Siegel–Walfisz、Pólya–Vinogradov 不等式、大筛法、Vaughan 恒等式（Montgomery 第 2 版新增取代旧双线性论证），并最终以短短数页给出 Bombieri–Vinogradov 定理的经典精简证明。

## 3. 可复用定理与引理清单（章节—障碍—工具箱精确导航表）

| 专著章节 | 核心数学内容 | 对应的本仓障碍与 Lean 模块 |
| :--- | :--- | :--- |
| **Ch. 1–9**: Characters, Gauss Sums & Functional Equations | Dirichlet 特征正交、原特征归约、Gauss 和 $|\tau(\chi)|^2 = q$（非原特征可退化为零）、类数公式与 $\xi(s), \xi(s,\chi)$ 函数方程 | [`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`B10-even-odd-character-covariance`](../../route_barriers_2026.json) |
| **Ch. 10–16**: Hadamard Product, Zero-Free Regions & Explicit Formulas | $\xi(s)/\xi(s,\chi)$ 的 Hadamard 乘积展开、$N(T,\chi)$ 零点计数、经典无零点区及 $\psi(x), \psi(x,\chi)$ 显式公式 | [`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)、[`DirichletLRightHalfPlaneKit`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean) |
| **Ch. 17–22**: PNT, Siegel–Walfisz & Pólya–Vinogradov | 素数定理、Page/Landau/Siegel 例外零点理论、**非有效** Siegel–Walfisz 定理与 Pólya–Vinogradov 特征和界 $|\sum \chi(n)| \ll \sqrt{q}\log q$ | [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) |
| **Ch. 23–28**: Large Sieve, Vaughan's Identity & Bombieri–Vinogradov | 乘法大筛法不等式、Vaughan 三项恒等式（Ch. 24）与等差数列平均误差 Bombieri–Vinogradov 定理（Ch. 28，$\theta = 1/2$） | [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) |

## 4. 核心证明思路与形式化切入点

1. **原特征与非原特征的严格区分（Ch. 5 & Ch. 9）**：形式化 Gauss 和与 $L$-函数函数方程时，恒等式 $|\tau(\chi)|^2 = q$ **仅对原特征 $\chi \pmod q$ 成立**。例如模 8 由模 4 诱导的非原实特征 $\chi(3)=-1, \chi(5)=1, \chi(7)=-1$ 满足 $\tau(\chi) = 0$（由 `verify_batch_5b.py` 显式复验）；在 Lean 中处理一般模 $q$ 的扭曲素数和时，必须先归约到导子 $q^*$ 再应用 $|\tau(\chi^*)| = \sqrt{q^*}$。
2. **Hadamard 乘积与 Vaughan–BV 管线**：Ch. 12 的对数导数部分分式展开直接映射至本仓 [`ZetaHadamardClosureKit`](../../../lean/GoldbachCircleToolkit/ZetaHadamardClosureKit.lean)；Ch. 24 的 Vaughan 恒等式对应 [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) 的 `apMangoldtSum_vaughan_decomp`，Ch. 23 Pólya–Vinogradov 对应 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)。

## 5. 已知勘误、边界局限与排雷警示

- **第 2 版 vs 第 3 版 DOI 辨析**：Crossref 登记的 DOI `10.1007/978-1-4757-5927-3` 实为 1980 年第 2 版（`ISBN 978-1-4757-5929-7` / `978-1-4757-5927-3`）；2000 年第 3 版（`ISBN 978-0-387-95097-6`，`Zbl 1002.11001`，修订了 Ch. 11/12 等细节与参考文献）在 Crossref 无独立 DOI，故本条索引严守零伪造原则留空 `identifiers.doi = null`。
- **Siegel 非有效性**：Ch. 21 Siegel 定理（$\beta_1 < 1 - c(\varepsilon) q^{-\varepsilon}$）的常数 $c(\varepsilon)$ 本质非有效，连带 Ch. 22 Siegel–Walfisz 与 Ch. 28 Bombieri–Vinogradov 的常数均非有效；显式常数工程须衔接 [`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`bmor-2018-explicit-primes-ap`](./bmor-2018-explicit-primes-ap.md) 或 [`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md)。
- **版权红线**：Springer-Verlag 版权专著；本仓坚持严格非营利公益学术定位，以 MIT/Apache-2.0 兼容方式独立撰写章节导航，绝不镜像全文 PDF 或链接任何盗版站点。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 纸笔与数值核查（`Zbl 1002.11001` + `ISBN 978-0-387-95097-6` + Crossref 2nd-ed DOI 辨析 + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 实测）
- **核查范围声明**：本次核查基于 zbMATH、Crossref 书目元数据与经典章节结构完成工具箱模块映射，并用 Python 独立验证原特征/非原特征 Gauss 和与 Pólya–Vinogradov 界；因属闭源版权专著，**未抓取或镜像书籍电子全文**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 原特征归约、特征导子与大筛法模数范围量词严谨；
  - `log_and_boundary_terms`: `PASS` — 显式公式截断高度 $T$ 与 $\log q$ 对数阶精确；
  - `sign_and_parity`: `PASS` — 偶/奇原特征 $\chi(-1) = \pm 1$ 在函数方程 Gamma 因子与 Gauss 和共轭中符号无误；
  - `effectiveness_clarity`: `CAVEAT` — Ch. 21/22/28 依赖 Siegel 定理，常数严格非有效；
  - `circularity_hidden_assumptions`: `PASS` — 章节递进无循环依赖；
  - `scaling_edge_cases`: `PASS` — 显式区分非原特征（如模 8 诱导特征）Gauss 和退化情形；
  - `citation_and_errata`: `CAVEAT` — 已核清第 3 版（2000, `ISBN 978-0-387-95097-6`, `Zbl 1002.11001`）与第 2 版 DOI（`10.1007/978-1-4757-5927-3`, 1980）归属；
  - `empirical_or_formal_check`: `PASS` — Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）独立验证并断言：
    - 原特征 Gauss 和 $|\tau(\chi)|^2 = q$：在 $q \in \{3, 5, 7, 8\}$ 全部原特征（分别 1、3、5、2 个）上最大误差 $< 2\cdot 10^{-14}$；同时验证模 8 由模 4 诱导的非原特征满足 $|\tau(\chi)| = 0$（误差 $2.48\cdot 10^{-16}$）；
    - Pólya–Vinogradov 界（全周期和为 0，故扫遍 $1 \le N \le q$ 即覆全部 $N \ge 1$）：$q = 5$ 实测最大部分和 `1.414214` $< \sqrt{5}\log 5 = 3.598813$；$q = 7$ 最大 `2.000000` $< 5.148394$；$q = 11$ 最大 `3.000000` $< 7.952919$。

## 7. L3 正文与源码获取指引

- zbMATH 权威书目索引（第 3 版，2000）：`https://zbmath.org/1002.11001`（`ISBN: 978-0-387-95097-6`）
- Springer 官方页面（第 2 版 1980 DOI 参照）：`https://doi.org/10.1007/978-1-4757-5927-3`
- 版权提示：请通过机构图书馆或正版渠道查阅原文，本仓绝不镜像版权专著或链接盗版站点；进阶百科版对照 [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md)。
