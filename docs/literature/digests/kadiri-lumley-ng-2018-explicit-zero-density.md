# Explicit zero density for the Riemann zeta function (`kadiri-lumley-ng-2018-explicit-zero-density`)

## 1. 元信息与适用定位

- **规范 ID**：`kadiri-lumley-ng-2018-explicit-zero-density`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Habiba Kadiri, Allysa Lumley, Nathan Ng，*Journal of Mathematical Analysis and Applications* **465** (2018), no. 1, 22–46（`DOI: 10.1016/j.jmaa.2018.04.071` · `arXiv:2101.12263v1` · `OpenAlex: W2801998207`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代显式素数定理的核心零点密度引擎，将 Ingham/Ramaré 显式对数指数由 $5$ 降至 $5 - 2\sigma$ 并大幅收紧常数；**高优先上游排雷**：2018 原始常数表依赖 Hiary (2016) 受 Cheng–Graham (2004) 缺陷影响的临界线界，工程调用须改用替换 Patel 修正界后的重算常数表）
- **核心假设**：无条件（`unconditional`）+ 有限高度 RH 数值证书（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块与文献**：模块 `ZetaZeroDensityKit`、`ZetaGlobalZerosGrowthKit`、`ExplicitChebyshevMertensKit`；下游直接应用于 [`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md)、[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) 与 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md)；经典对照 [`ingham-1940-zero-density`](./ingham-1940-zero-density.md)

## 2. 核心问题与一页导读

记 $N(\sigma, T) = \#\{\rho = \beta + i\gamma : \zeta(\rho)=0,\ \sigma < \beta < 1,\ 0 < \gamma < T\}$ 为临界带右侧矩形内的黎曼 $\zeta$ 函数非平凡零点计数。在无条件显式素数定理（如对 $|\psi(x)-x|$ 或 $|\theta(x)-x|$ 求极紧显式误差界）中，零点求和按实部切分为 $\beta \le \sigma$ 与 $\beta > \sigma$ 两段，其中 $\sigma$ 通常取在极其贴近 $1$ 的窄带（如 $\sigma \in [0.98, 0.99999]$）。

Ingham (1937) 给出了经典渐近零点密度估计 $N(\sigma, T) = O(T^{\frac{8}{3}(1-\sigma)} (\log T)^5)$，Ramaré (2016) 给出了其显式化版本。Kadiri–Lumley–Ng (2018) 推广了 Ingham 与 Ramaré 的光滑软化器与复均值积分方法，在 $\sigma$ 贴近 $1$ 的关键区间给出了**形同 $N(\sigma, T) \le C_1(\sigma) T^{\frac{8}{3}(1-\sigma)} (\log T)^{5 - 2\sigma} + C_2(\sigma) (\log T)^2$ 的全显式上界**：不仅把对数幂次从 $5$ 降至 $5 - 2\sigma$（在 $\sigma \to 1$ 时趋近 $3$），还显著降低了主常数 $C_1(\sigma)$ 与次项常数 $C_2(\sigma)$，由此直接驱动了 2021–2023 年几乎全部无条件显式 $\psi(x)/\theta(x)/\pi(x)$ 新纪录。

## 3. 核心定理、边界与定量结果

- **显式零点密度主界（如 Lemma 4.14 及对应参数表，由 Johnston–Yang 2023 eq. (2.2) 精确引用）**：对 $\sigma \in [0.75, 1)$ 及 $T \ge H_0$（有限 RH 验证高度），存在显式正可算常数 $C_1(\sigma), C_2(\sigma)$（其中在算法口径下 $C_1(\sigma)$ 关于 $\sigma$ 递增、$C_2(\sigma)$ 关于 $\sigma$ 递减），使得
  $$N(\sigma, T) \le C_1(\sigma)\, T^{\frac{8}{3}(1-\sigma)} (\log T)^{5 - 2\sigma} + C_2(\sigma) (\log T)^2.$$
- **指数优势区间精确刻画**：比较本文的 $T$ 幂次 $\frac{8}{3}(1-\sigma)$ 与经典 Ingham 指数 $\frac{3(1-\sigma)}{2-\sigma}$（[`ingham-1940-zero-density`](./ingham-1940-zero-density.md)）：
  $$\frac{8}{3}(1-\sigma) < \frac{3(1-\sigma)}{2-\sigma} \iff 2 - \sigma < \frac{9}{8} \iff \sigma > \frac{7}{8} = 0.875.$$
  因此在 $\sigma > 7/8$（尤其是显式 PNT 优化的 $\sigma \ge 0.98$ 区间）上，$\frac{8}{3}(1-\sigma)$ 严格胜过经典 $\frac{3(1-\sigma)}{2-\sigma}$，且对数幂次由 $5$ 同步压至 $5 - 2\sigma \in (3, 3.25)$。
- **在显式 PNT 指数中的直接映射**：由 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) 式 (3.10) 可见，本文对数指数 $5 - 2\sigma$ 直接决定经典显式 PNT 包络中 $(\log x)^B$ 的幂次 $B = \frac{5 - 2\sigma}{2}$，而 $8/3$ 指数直接决定 $\exp(-C\sqrt{\log x})$ 中的衰减常数 $C_0 = \frac{8\sigma - 2}{3} - \frac{8}{3K}(1-\sigma)$。

## 4. 关键方法机制与本仓工具库衔接

1. **软化器 + Littlewood 引理 + 临界线次凸界三联机制**：利用带截断 Dirichlet 多项式软化器 $M_X(s)$ 构造 $f(s) = \zeta(s)M_X(s)$，结合 Littlewood 辐角原理把矩形内零点计数转化为左竖线上的 $\log|f|$ 与均方积分，再利用临界线次凸界 $|\zeta(1/2+it)| \le a_1 t^{1/6}\log t$、有限 RH 验证高度 $H_0$ 与二阶矩估计完成全显式定界。
2. **与本仓工具库衔接**：
   - 对应本仓 `ZetaZeroDensityKit` 与 `ZetaGlobalZerosGrowthKit` 的显式零点计数接口；
   - 作为无条件显式素数分布链条的中枢环节，向上承接有限 RH 高度与临界线次凸界，向下喂给 [`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md)、[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) 与 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md)（并最终衔接本仓 `ExplicitChebyshevMertensKit`）。

## 5. 已知勘误、边界局限与排雷警示

1. **【关键跨文献上游排雷】2018 原始常数表受 Hiary (2016) / Cheng–Graham (2004) 缺陷波及**：正如 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md)（§1.4 与 Lemma 2.6）在与 H. Kadiri 及 G. Hiary 通信后公开指出的，本文 2018 原版式 (3.2) 使用了 Hiary (2016, Theorem 1.1) 的临界线估计 $|\zeta(1/2+it)| \le 0.63 t^{1/6}\log t$，而后者沿用了 Cheng–Graham (2004) 显式 van der Corput 二阶导数检验中的一处计算/分析错误。**安全修复方案**：采用 Patel (2021 §2.2.1) 的修补界 $|\zeta(1/2+it)| \le 0.77 t^{1/6}\log t$（在本文第 27 页将参数置为 $a_1 = 0.77,\ a_2 = 3.161$），并同步代入 Platt–Trudgian 的新验证高度 $H_0 = 3{,}000{,}175{,}332{,}800$ 与改进的 $N(T)$ 界重算 $C_1(\sigma), C_2(\sigma)$（见 Johnston–Yang 2023 Table 3 与 FKS 2023）。**严禁直接把 2018 原印刷表中的数值常数当作未修正真值写死进 Lean 4。**
2. **仅在 $\sigma > 7/8$ 处优于 Ingham 指数**：当 $\sigma \in [0.75, 0.875]$ 时，$\frac{8}{3}(1-\sigma) \ge \frac{3(1-\sigma)}{2-\sigma}$，本文胜在显式常数而非渐近幂次；在 $\sigma$ 极度贴近 Korobov–Vinogradov 边界时则另有 [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md) 的常数型界 $N(\sigma, T) = O(1)$。
3. **arXiv 追溯发布时间差**：正式期刊发表于 2018 年（JMAA 465(1)），而 `arXiv:2101.12263v1` 迟至 2021-01-28 才追溯上传，检索时勿误判为 2021 年新稿。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`DOI 10.1016/j.jmaa.2018.04.071` + `arXiv:2101.12263v1` 元数据 + Johnston–Yang 2023 §1.4 & Lemma 2.6 原文跨文献溯源 + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3A 精确有理指数核验）
- **核查范围声明**：本次核查基于 JMAA/OpenAlex (`W2801998207`) 与 `arXiv:2101.12263v1` 书目元数据、[`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) HTML 原文对 eq. (2.2)、(3.2) 与 p. 27 参数 $a_1, a_2$ 的精确引述，并以 Python 精确有理算术复核了 KLN 指数与 Ingham 指数的交点及对数幂单调性；**未逐页重算 2018 印刷版全部数值表项**。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3A）**：
  - 精确有理交点断言：$\frac{8}{3}(1-\sigma) = \frac{3(1-\sigma)}{2-\sigma} \iff \sigma = 7/8$；在 $\sigma \in \{0.75, 0.80, 0.85\}$ 上 $\frac{8}{3}(1-\sigma) \ge \frac{3(1-\sigma)}{2-\sigma}$，在 $\sigma \in \{0.90, 0.95\}$ 上严格小于；
  - 对数幂次验证：在 $\sigma \in [0.75, 1)$ 上 $3 < 5 - 2\sigma \le 7/2 < 5$ 严格单调递减；
  - 同步核验了 Johnston–Yang Table 1 由本文指数导出的 $B = (5-2\sigma)/2$ 与 $C_0 = \frac{8\sigma-2}{3} - \frac{8}{3K}(1-\sigma)$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确给出 $\sigma$ 区间与 $T \ge H_0$ 量化范围；
  - `log_and_boundary_terms`: `PASS` — 主项 $(\log T)^{5-2\sigma}$ 与次项 $C_2(\sigma)(\log T)^2$ 结构清晰；
  - `sign_and_parity`: `N/A` — 零点计数上界，非筛法奇偶问题；
  - `effectiveness_clarity`: `PASS` — 常数算法与所有辅助界全显式可算；
  - `circularity_hidden_assumptions`: `CAVEAT` — 2018 原版显式依赖受 Cheng–Graham (2004) 缺陷影响的 Hiary (2016) 临界线界，须用 Patel 修正界重算；
  - `scaling_edge_cases`: `PASS` — $\sigma \to 1^-$ 与 $\sigma = 7/8$ 穿越点标度精确一致；
  - `citation_and_errata`: `CAVEAT` — 需特别提示 Hiary (2016) 上游缺陷引起的常数表重算及 2018 刊载 vs 2021 arXiv 上传时间差；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3A 全部有理指数与 PNT 映射断言通过。

## 7. L3 正文与源码获取指引

- arXiv 开放获取页面（24 页，追溯上传）：`https://arxiv.org/abs/2101.12263` · `https://arxiv.org/pdf/2101.12263.pdf` · `https://arxiv.org/e-print/2101.12263`
- JMAA 正式出版页：`https://doi.org/10.1016/j.jmaa.2018.04.071`
- 经 Hiary 缺陷修正后的重算表推荐对照：[`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md)（Lemma 2.6 & Table 3）· [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、上游排雷记录与独立验算摘要。
