# Explicit zero-free regions for the Riemann zeta-function (`mossinghoff-trudgian-yang-2024-zero-free`)

## 1. 元信息与适用定位

- **规范 ID**：`mossinghoff-trudgian-yang-2024-zero-free`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Michael J. Mossinghoff, Timothy S. Trudgian, Andrew Yang，*Research in Number Theory* **10** (2024), Paper No. 11（`DOI: 10.1007/s40993-023-00498-y` · `arXiv:2212.06867v1` · `OpenAlex: W4390813842`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（将经典 de la Vallée Poussin 无零点区常数推进至纪录值 $R_0 = 5.558691$，并首创模拟退火 40/46 次非负三角多项式推进 Korobov–Vinogradov 界；纸笔与直接数值积分**捕获 Lemma 4.7 中 $W'(0)$ 的一处符号笔误**，而正文式 (5.10) 使用了正确负号不影响主结论；KV 部分随后于 2024 年由 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md) 进一步刷新）
- **核心假设**：无条件（`unconditional`）+ Platt–Trudgian 有限高度 RH 验证 $3\times 10^{12}$（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块与文献**：模块 `ZeroFreeLogDerivBoundKit`、`ZetaGlobalZerosGrowthKit`、`ZetaCriticalLineHadamardKit`；直接衔接 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)、[`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) 与 [`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md)

## 2. 核心问题与一页导读

确定黎曼 $\zeta(s)$ 在临界带内的最大显式无零点区域（经典区 $1 - 1/(R_0 \log|t|)$、中段次 Weyl 区、以及超大高度的 Korobov–Vinogradov 区 $1 - 1/(C_2 (\log|t|)^{2/3}(\log\log|t|)^{1/3})$）是全部显式素数定理与相邻立方数间素数问题的上游底座。自 Ford (2000/2002) 给出 KV 显式常数 $57.54$（渐近 $49.13$）与 Mossinghoff–Trudgian (2015) 给出经典常数 $5.573412$ 以来，提高非负三角多项式 $P_K(x) = \sum_{k=0}^K b_k \cos(kx) \ge 0$ 的次数一直被视作潜能最大的突破口。

本文通过大规模模拟退火分别搜得 **40 次** 与 **46 次**非负三角多项式，同时吸收 Jang–Kwon (2014) 的 Xylouris 平滑核、Platt–Trudgian 的 $3\times 10^{12}$ 零点验证、Patel 的次 Weyl 界 $|\zeta(1/2+it)| \le 307.098 |t|^{27/164}$ 与 Hasanalizade–Shen–Wong 的 $N(T)$ 显式误差项，全面刷新了经典区（$R_0 = 5.558691$）、中段区（$\exp(1000) \le |t| \le \exp(52238)$）与 KV 区（$55.241$ / 渐近 $48.1588$）三段纪录，并将相邻立方数 $n^3, (n+1)^3$ 间必有素数的门槛压低至 $n \ge \exp(\exp(32.76))$。

## 3. 核心定理、边界与定量结果

- **Theorem 1.3（纪录级经典无零点区）**：对一切 $|t| \ge 2$，$\zeta(\sigma+it) \neq 0$ 当
  $$\sigma \ge 1 - \frac{1}{5.558691 \log|t|}.$$
  改进 Mossinghoff–Trudgian (2015) 的 $5.573412$（及更新 RH 高度后的 $5.5666305$），在 $3\times 10^{12} < |t| \le \exp(64.1)$ 上为已知最宽区。
- **Theorem 1.4（基于次 Weyl 界的中段无零点区）**：对 $|t| \ge \exp(1000)$，$\zeta(\sigma+it) \neq 0$ 当
  $$\sigma > 1 - \frac{0.05035}{h(t)} + \frac{0.0349}{h^2(t)}, \qquad h(t) = \frac{27}{164}\log|t| + 7.096,$$
  在 $\exp(1000) < |t| \le \exp(52238)$ 上严格宽于 Ford 式 (1.8) 与 Theorem 1.1。
- **Theorems 1.1 & 1.2（高次多项式驱动的显式与渐近 KV 区）**：
  - 使用 40 次多项式 $P_{40}$（$b_0 = 1,\ b_1 = 1.74600190914994,\ b = \sum_{k=1}^{40} b_k = 3.56453965437134$，平滑根 $\theta = 1.13331020636698$，参数 $E = 1.8821259$），证得对一切 $|t| \ge 3$：
    $$\sigma \ge 1 - \frac{1}{55.241 (\log|t|)^{2/3}(\log\log|t|)^{1/3}};$$
  - 使用 46 次多项式 $P_{46}$（$b_0 = 1,\ b_1 = 1.74708744081848,\ b = 3.57440943022073$，$\theta = 1.13269369969232$），证得对充分大 $|t|$ 可取 $48.1588$，对应渐近 PNT 常数 $d = \left(\frac{5^6}{2^2\cdot 3^4 \cdot 48.1588^3}\right)^{1/5} = 0.212349 \ge 0.2123$。
- **四段无零点区完整拼图**：$|t| \le 3\times 10^{12}$（RH 成立）$\to (3\times 10^{12}, \exp(64.1)]$（Thm 1.3 经典区）$\to (\exp(64.1), \exp(1000)]$（Ford 式 1.8）$\to (\exp(1000), \exp(52238)]$（Thm 1.4 中段区）$\to (\exp(52238), \infty)$（Thm 1.1 KV 区；直接与 Thm 1.3 对比则交于 $\log|t| = 8928.2$）。

## 4. 关键方法机制与本仓工具库衔接

1. **Ford 零点探测积分 + 高次非负三角多项式 + Heath-Brown 平滑核**：在 Lemma 4.1 零点探测器上施加紧支集自卷积核 $w = g*g$（$g(u) = (\cos(u\tan\theta)-\cos\theta)\sec^2\theta$），其中 $\theta \in (0, \pi/2)$ 唯一解 $\sin^2\theta = \frac{b_1}{b_0}(1 - \theta\cot\theta)$；以 $P_{40}/P_{46}$ 的极低 $b/b_0$ 换高 $b_1/b_0$ 比值（远优于经典 2 次多项式 $3+4\cos x+\cos 2x$ 与 Ford 4 次多项式 $(0.225+\cos x)^2(0.9+\cos x)^2$）大幅压缩对数积分系数；在 Lemma 4.5 中顺便修补了 Ford (2002) Lemma 4.2 中 $0 < \eta \le 1/4$ 与 $\sigma \le 1.06$ 区间不匹配的小疏漏（改用 Ramaré 的 $\zeta(\sigma) \le e^{\gamma(\sigma-1)}/(\sigma-1)$）。
2. **与本仓工具库衔接**：本文的经典无零点区 $R_0 = 5.558691$ 与对数导数放缩架构直接对接本仓 `ZeroFreeLogDerivBoundKit` 与 `ZetaGlobalZerosGrowthKit`；而其 KV 零点探测框架随后被 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md) 直接继承，配合更锐 Richert 界将 KV 常数进一步推至 $54.004 / 53.989$ 与 $48.0718$。

## 5. 已知勘误、边界局限与排雷警示

1. **【本次纸笔+数值积分新捕获】`arXiv:2212.06867v1` Lemma 4.7 存在一处 $W'(0)$ 符号笔误**：由于 $w(u) = (g*g)(u) \ge 0$ 支集在 $[0, 2\theta\cot\theta]$，其 Laplace 变换导数 $W'(0) = -\int_0^\infty u w(u)\,du$ **必然严格为负**！直接数值积分与正文式 (4.6) 均精确算出 $w(0) = 5.645302424$、$W'(0) = -0.661719420 < 0$，故 $\frac{W'(0) b_1}{w(0) b_0} = -0.20465925 < 0$。然而 Lemma 4.7 左端却误写为 $\frac{1}{\lambda}\left(\cos^2\theta - \frac{W'(0)b_1}{w(0)b_0}\left(\frac{1-\beta}{\lambda}-1\right)\right)$（实际应为 $+ \frac{W'(0)b_1}{w(0)b_0}$ 即 $- \frac{|W'(0)|b_1}{w(0)b_0}$）。所幸紧接的正文式 (5.10) 代入数值时写出了**正确的减号** $0.17949 - 0.20466(\frac{1-\beta}{\lambda}-1)$，故主定理 55.241 不受破坏；但在 Lean 4 中逐引理形式化 Lemma 4.7 时切忌照抄该符号！
2. **KV 部分已被 Bellotti (2024) 刷新**：在 $|t| \ge 3$ 的显式与渐近 Korobov–Vinogradov 区域方面，[`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md) 已把 $55.241 \to 54.004\text{ (v1)} / 53.989\text{ (JMAA)}$、$48.1588 \to 48.0718$；本文至今保持纪录地位的核心成果是 **Theorem 1.3 经典常数 $R_0 = 5.558691$** 与 **Theorem 1.4 中段无零点区**。
3. **高次多项式非负性证书范围**：40 次与 46 次多项式系数表位于正文 §8（本次截断 HTML 止于 §5），若需在 Lean 4 内核独立验证 $P_{40}(x) \ge 0$，需通过平方和分解（Fejér–Riesz）或有理区间算术重证。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`arXiv:2212.06867v1` 全文 HTML §§1–5 逐式审计 + `DOI 10.1007/s40993-023-00498-y` + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §2 独立复算）
- **核查范围声明**：本次核查完整通读了 `arXiv:2212.06867v1` HTML 文本 §§1–5（约 47.5 KB，含全部 Theorems 1.1–1.4、Lemmas 4.1–4.7 与 §5 主证明框架），并用 Python 精确验证了经典 $P_2$ 与 Ford $P_4$ 的有理余弦展开、式 (4.1)–(4.6) 根与数值积分、及全部区间穿越高度；**未读取截断后的 §§6–9（含 §8 的 40/46 次多项式完整系数表与 §9 经典区完整数值细节）**。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §2）**：
  - $P_2(x) = 3 + 4\cos x + \cos 2x = 2(1+\cos x)^2 \ge 0$ 与 Ford $P_4(x) = (9/40+\cos x)^2(9/10+\cos x)^2$ 精确 `Fraction` 余弦系数全部严格 $> 0$ 且 $b_1 > b_0$，3,601 网格点非负误差 $< 10^{-13}$；
  - 平滑方程 (4.1) 二分求解：$\theta(P_{40}) = 1.133310206367$、$\theta(P_{46}) = 1.132693699692$（与原文吻合至 $10^{-12}$）；$\cos^2\theta(P_{40}) = 0.179495 > 0.17949$；$W'(0) = -0.661719 < 0$ 且 $|W'(0)| b_1 / (w(0) b_0) = 0.204659 < 0.20466$（与直接数值积分一致，确诊 Lemma 4.7 符号笔误）；
  - 无零点区精确穿越高度：经典 $R_0 = 5.558691$ vs MTY KV (`55.241`) 交于 $\log|t| = 8928.2$（印证原文 `8928`）；Theorem 1.4 中段区 vs MTY KV (`55.241`) 交于 $\log|t| = 52241.9$（印证原文 `52238` 量级）；渐近 PNT $d(48.1588) = 0.212349 \ge 0.2123$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 四段高度区间衔接完备无空隙；
  - `log_and_boundary_terms`: `PASS` — 显式检查并修补了 Ford Lemma 4.2 的 $\eta$ 上界漏洞；
  - `sign_and_parity`: `CAVEAT` — 纸笔+数值积分抓出 Lemma 4.7 中 $-W'(0)$ 的符号笔误（实应为 $+W'(0) = -|W'(0)|$），式 (5.10) 代入数值符号正确，不影响主结论；
  - `effectiveness_clarity`: `PASS` — 全部常数与区间边界完全显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 上游依赖（Platt–Trudgian、Patel、HSW、Ford）清晰无环；
  - `scaling_edge_cases`: `PASS` — 各区间穿越点与 $T_0 - 1$ 邻域反证法处理严密；
  - `citation_and_errata`: `CAVEAT` — KV 常数 55.241 / 48.1588 已被 Bellotti (2024) 刷新，且需留意 Lemma 4.7 符号笔误；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §2 全部多项式、平滑根与穿越点断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2212.06867` · `https://arxiv.org/e-print/2212.06867` · `https://arxiv.org/pdf/2212.06867.pdf`
- *Research in Number Theory* 正式出版页：`https://doi.org/10.1007/s40993-023-00498-y`
- KV 后续刷新文献：[`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、纸笔排雷记录与独立验算脚本。
