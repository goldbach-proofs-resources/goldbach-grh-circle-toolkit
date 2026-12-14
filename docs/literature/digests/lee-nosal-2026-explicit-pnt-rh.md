# Sharper bounds for the error in the prime number theorem assuming the Riemann Hypothesis (`lee-nosal-2026-explicit-pnt-rh`)

## 1. 元信息与适用定位

- **规范 ID**：`lee-nosal-2026-explicit-pnt-rh`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Ethan Simpson Lee, Paweł Nosal，*Journal of Number Theory* **283** (2026), 241–258（DOI: `10.1016/j.jnt.2025.12.003`，预印本 `arXiv:2312.05628v4`，2025-10-02）
- **核查裁决**：`VERIFIED_SOUND`（JNT 同行评审正式发表论文；全常数显式有效，我们通过左右极限连续性扫描独立复验了全部实数 $x \in [101, 200{,}000]$ 上的 $\psi$ 与 $x \in [2{,}657, 200{,}000]$ 上的 $\vartheta$ 零违例，并实测验证了 $101^-$ 与 $2{,}657^-$ 处的精确阈值尖锐性）
- **核心假设**：黎曼猜想 RH（`rh`）；全常数显式有效（`constants_effective: true`）
- **关联障碍与模块**：无阻塞障碍；模块 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`ChebyshevThetaKit`](../../../lean/GoldbachCircleToolkit/ChebyshevThetaKit.lean)、[`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md)、[`MERTENS_PEER_LEARNING`](../../research/MERTENS_PEER_LEARNING.md)

## 2. 核心问题与一页导读

在假设黎曼猜想（RH）的显式解析数论文献中，[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md) 的经典界 $|\psi(x) - x| \le \frac{\sqrt{x}\log^2 x}{8\pi}$（$x \ge 73.2$）与 $|\vartheta(x) - x| \le \frac{\sqrt{x}\log^2 x}{8\pi}$（$x \ge 599$）被沿用了半个世纪。Lee 与 Nosal 结合现代零点计数界（Brent–Platt–Trudgian / Hasanalizade–Shen–Wong）、零点倒数和数据库 $\sum_{0 < |\gamma| \le 10^7} |\gamma|^{-1} \le 16.2106480369$ 与 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) 至 $10^{19}$ 的显式数值验证，在括号内完整省去了一个 $-\log\log x$ 项，同时给出 Goldston 方法的超大 $x$ 改进版（Theorem 1.1）与四条全显式 Mertens 误差新界（Corollary 1.3）。

## 3. 核心定理、边界与定量结果

在黎曼猜想（RH）成立的前提下：

- **Theorem 1.2（锐化 Schoenfeld 显式 Chebyshev 界）**：
  $$|\psi(x) - x| \le \frac{\sqrt{x}\log x(\log x - \log\log x)}{8\pi}\quad (\forall x \ge 101),$$
  $$|\vartheta(x) - x| \le \frac{\sqrt{x}\log x(\log x - \log\log x)}{8\pi}\quad (\forall x \ge 2{,}657).$$
  对一切 $x \ge 101$ 严格强于 Schoenfeld (1976) 的 $\frac{\sqrt{x}\log^2 x}{8\pi}$（相对节省比例为 $\frac{\log\log x}{\log x}$）。
- **Theorem 1.1（Goldston 显式方法，超大 $x$ 更紧）**：对一切 $x \ge 11$，
  $$|\psi(x) - x| \le \sqrt{x}\log x\left(\frac{\log x}{8\pi} - \left(\frac{1}{2\pi} + \frac{1.465}{\log x}\right)\log\log x + 1.2325\right),$$
  在 $x > e^{30{,}369.581\dots}$ 时严格超越 Theorem 1.2（二阶项系数从 $-\frac{1}{8\pi}$ 提升四倍至 $-\frac{1}{2\pi}$）。
- **Corollary 1.3（四条显式 RH Mertens 界）**：记 $E = -1.33258\dots$、$B = 0.26149\dots$、$C = 0.57721\dots$（Euler 常数），则
  - $\left|\sum_{p \le x}\frac{\log p}{p} - \log x - E\right| \le \frac{3(\log x)^2}{8\pi\sqrt{x}}$（$x \ge 43.1$）；
  - $\left|\sum_{p \le x}\frac{1}{p} - \log\log x - B\right| \le \frac{3\log x}{8\pi\sqrt{x}}$（$x \ge 24.4$）；
  - $\left|e^C \log x \prod_{p \le x}\left(1 - \frac{1}{p}\right) - 1\right| \le \frac{3\log x}{8\pi\sqrt{x}}$（$x \ge 23.8$）与倒数形式（$x \ge 24.2$）。

## 4. 关键方法机制与本仓工具库衔接

- **双路线显式证明**：对 $x \le 10^{19}$ 接入 Büthe (2018) 显式计算范围；对 $x > 10^{19}$，Theorem 1.1 将 Goldston 的 $\psi_1(x) = \int_2^x \psi(t)\,dt$ 有限差分法显式化（Lemma 3.1 结合 Lehman 引理与 $H_1 = 10^7$ 零点数据库），Theorem 1.2 则使用 Rosser–Schoenfeld 平滑显式公式导出全区间简洁形式，最后通过分部求和推出 Corollary 1.3 的四条 Mertens 误差界。
- **与本仓工具库衔接**：可直接作为 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)（`schoenfeld_theta_transfer` 与 `mertens_absolute_limit_closure_of_tendsto`）及 [`GRH_EXPLICIT_BOUNDS`](../../research/GRH_EXPLICIT_BOUNDS.md) 显式常数层的升级参照；配合 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 在 Lean 4 生态中可消去 RH 假设。

## 5. 已知勘误、边界局限与排雷警示

1. **起始阈值变化需留意小 $x$ 拼接**：相较 [`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md)，$\psi$ 的起始点由 $73.2$ 略升至 $101$，$\vartheta$ 的起始点由 $599$ 升至 $2{,}657$；本仓 Python 实测证实紧贴端点左侧即发生真实违例（$\psi(101^-)$ 处比值 $1.221261 > 1$，$\vartheta(2657^-)$ 处比值 $1.038555 > 1$），因此低段拼接绝不可把阈值下移。
2. **对有限数值输入的依赖**：$x \le 10^{19}$ 区间依赖 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) 的数值验证，高段依赖 $|\gamma| \le 10^7$ 零点表 $\omega_1 \le 16.2106480369$；形式化迁移时须把这部分有限段替换为内核可验证数据。
3. **仅限 RH（主特征 $q = 1$）**：本文不处理一般模 $q > 1$ 的 Dirichlet 特征 $\psi(x; q, a)$（该方向见 [`dudek-lee-2026-explicit-primes-ap-short-grh`](./dudek-lee-2026-explicit-primes-ap-short-grh.md)）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（Crossref DOI `10.1016/j.jnt.2025.12.003` + `arXiv:2312.05628v4` HTML 全文核查 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 连续实数严格跃点扫描）
- **核查范围声明**：本次核查核实了 Crossref 正式发表元数据（*J. Number Theory* 283, 241–258, 2026）与 `arXiv:2312.05628v4` HTML 全部定理 1.1–1.2、Corollary 1.3 及 §§2–3.1 推导框架，并用 Python 在 $x \le 200{,}000$ 上执行了覆盖全体实数的严格左右极限扫描；**未重新计算 Büthe (2018) 所覆盖的 $(2\cdot 10^5, 10^{19}]$ 中高数值段**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部阈值（$11, 101, 2657, 43.1, 24.4, 23.8, 24.2$）精确至一位小数或精确整数；
  - `log_and_boundary_terms`: `PASS` — 严格核实 $101^-$ 与 $2657^-$ 左极限违例与 $[101, 200000]$ / $[2657, 200000]$ 零违例；
  - `sign_and_parity`: `PASS` — 绝对值双侧界与 Mertens 常数符号（$E < 0, B > 0, C > 0$）无误；
  - `effectiveness_clarity`: `PASS` — 全常数显式无隐藏 $O(\cdot)$；
  - `circularity_hidden_assumptions`: `PASS` — RH 假设及 Büthe/零点表外部输入在 §1–§2 明确声明；
  - `scaling_edge_cases`: `PASS` — 界函数导数 $B'(x) \in (0, 0.20) \subset (0, 1)$ 保证任意单位区间 $[n-1, n)$ 上的最值严格取于端点 $n-1$ 与 $n^-$；
  - `citation_and_errata`: `PASS` — 经 4 轮 arXiv 修订并于 JNT 283 (2026) 正式发表；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 实测结果：
    - 全体实数 $x \in [101, 200{,}000]$ 上 $\psi(x)$ **0 违例**（最大比值 `0.962550` 取于 $x = 223^-$）；$x = 101^-$ 处比值 `1.221261 > 1`；
    - 全体实数 $x \in [2{,}657, 200{,}000]$ 上 $\vartheta(x)$ **0 违例**（最大比值 `0.979609` 取于 $x = 3299^-$）；$x = 2657^-$ 处比值 `1.038555 > 1`；
    - 严格优于 Schoenfeld (1976)，且验证 Theorem 1.1 与 Theorem 1.2 括号差在 $\log x \in (30369.58, 30369.59)$ 内精确变号；
    - Corollary 1.3 全部 4 条 Mertens 显式界在 $x = 200{,}000$ 处全部通过断言。

## 7. L3 正文与源码获取指引

- 正式发表版 DOI：`https://doi.org/10.1016/j.jnt.2025.12.003`（Elsevier，*Journal of Number Theory* **283** (2026), 241–258）
- 开放预印本：`https://arxiv.org/abs/2312.05628`（v4 PDF: `https://arxiv.org/pdf/2312.05628.pdf`）
- 关联基线文献：[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md) · [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)
- **版权红线说明**：正式期刊版归 Elsevier 版权所有；本仓严格遵守非营利公益学术定位与 MIT/Apache-2.0 兼容边界，绝不镜像原 PDF 或链接非授权站点，仅保存独立中文核查摘要与官方指针。
