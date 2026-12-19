# On Goldbach numbers in short intervals (`chirre-hagen-2025-goldbach-short-intervals`)

## 1. 元信息与适用定位

- **规范 ID**：`chirre-hagen-2025-goldbach-short-intervals`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Andrés Chirre（PUCP）、Markus Valås Hagen（NTNU），`arXiv:2512.23534v1`（2025-12-29；2020 MSC: 11M26, 11P32）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（RH 下首次将全显式短区间哥德巴赫存在性常数压低至 $123\log^2 x$，对一切 $x \ge 2$ 成立，较 Cully-Hugill–Dudek 2024 的 $9696$ 缩小逾 $78.8$ 倍；**排雷提醒**：§4.2.1 有限积分上界 $8400$ 依赖非区间算术 `mpmath.quad`，且全文检出 3 处不影响主定理的局部排版笔误）
- **核心假设**：黎曼猜想 RH（仅需 $\zeta(s)$，不需一般 Dirichlet GRH）+ Oliveira e Silva–Herzog–Pardi (2014) 至 $4\cdot 10^{18}$ 的哥猜数值验证；全常数**显式有效**（`constants_effective: true`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B12-green-tao-and-moments` · `GoldstonMontgomery1987Kit`、`ZetaSelbergMeanValueKit`、`ChebyshevThetaKit`、`ExplicitChebyshevMertensKit`；紧密对照 [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md)、[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)、[`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md) 及 [`bai-2026-goldbach-one-sided-short-grh`](./bai-2026-goldbach-one-sided-short-grh.md)

## 2. 核心问题与一页导读

给定实数 $x \ge 2$，在 RH 下最短需要多长的区间 $(x, x+H]$ 才能保证包含至少一个**哥德巴赫数**（可表为两奇素数之和的正偶数）？历史上 Linnik (1952) 给出 $\log^{3+\varepsilon} x$，Kátai (1967) 与 Montgomery–Vaughan (1975) 各自独立降至 $O(\log^2 x)$（对充分大 $x$）。2024 年 Cully-Hugill 与 Dudek 首次将该结论全显式化，证明对所有 $x \ge 2$ 在 $(x, x + 9696\log^2 x]$ 中存在哥德巴赫数。

Chirre 与 Hagen (2025, `arXiv:2512.23534v1`) 抛弃了 Cully-Hugill–Dudek 经由 Selberg 矩公式估计 $\zeta'/\zeta$ 临界带二阶矩的路线，改为**直接操作 $\zeta$ 非平凡零点显式公式**并结合 Saffari–Vaughan (1977) 双重平均法，先导出高精度显式 Selberg 积分界 $J_\psi(x,\delta)$，再经 Perron 公式与 Plancherel 等式精细处理从 $\psi$ 到 $\theta$ 的素数幂差项，最终把常数从 $9696$ 剧降至 **$123$**。

## 3. 核心定理、边界与定量结果

以下定理与常数均直接核对自 `arXiv:2512.23534v1` 全文 HTML：

- **Theorem 1（RH 下全显式短区间哥德巴赫数）**：假定 RH。对**一切** $x \ge 2$，区间 $(x, x + 123\log^2 x]$ 内至少含一个哥德巴赫数。
  - 精确衔接机制：对 $x \ge 1.1\cdot 10^{18}$，解析证明给出 $C = 122.75 < 123$；对 $2 \le x < 4\cdot 10^{18}$，直接调用 [`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md) 对偶哥猜至 $4\cdot 10^{18}$ 的实证结果无缝覆盖。
- **Theorem 2（显式 $J_\psi(x, \delta)$ 界）**：假定 RH。对 $x \ge 10^{13}$ 与 $\delta \in (0, 10^{-13}]$，
  $$J_\psi(x, \delta) := \int_1^x \bigl(\psi((1+\delta)y) - \psi(y) - \delta y\bigr)^2\,\mathrm{d}y \le 2.2258 \cdot \delta \log^2\!\left(\frac{2.0001}{\delta}\right) x^2.$$
  （通过优化 $\kappa = 100,\ \lambda = 1.677,\ \eta = 5\cdot 10^{-11}$，主系数为 $\mathcal{C}(\kappa,\lambda,\eta)/(\kappa^2-1) = 2.22571\ldots < 2.2258$。）
- **Theorem 3（显式 $J_\theta(x, \delta)$ 界）**：假定 RH。对 $x \ge 10^{13}$ 与 $\delta \in (0, 10^{-13}]$，
  $$J_\theta(x, \delta) := \int_1^x \bigl(\theta((1+\delta)y) - \theta(y) - \delta y\bigr)^2\,\mathrm{d}y \le 2.5571 \cdot \delta \log^2\!\left(\frac{2.0001}{\delta}\right) x^2.$$
  （脚注 4 指出当 $x\to\infty,\ \delta\to 0$ 时渐近常数可压至 $2.2259$；本界相比 Cully-Hugill–Dudek 的 $202 \delta x^2 \log^2 x$ 缩减近 $79$ 倍。）
- **关键支撑引理（§2 与附录 A）**：
  - Lemma 2.1（RH）：$1 \le \sigma \le 2,\ |t| \ge 100 \implies |\zeta'/\zeta(\sigma+it)| \le 4\log|t|$；
  - Lemma 2.2（RH）：$\sum_\gamma \frac{1}{6+(t-\gamma)^2} \le \frac{\log|t|}{2\sqrt{6}}$（$|t|\ge 4$）与 $\sum_\gamma \frac{1}{1/4+(t-\gamma)^2} \le 9\log|t|$（$|t|\ge 100$）；
  - Lemma 2.3（RH）：$T \ge 4\cdot 10^{13} \implies \int_{10^4}^T |\zeta'/\zeta(1+it)|^2\,\mathrm{d}t \le 0.8056\,T$（调用 Dona–Helfgott–Zuniga Alterman 2022 显式 Dirichlet 多项式均值定理）；
  - Lemma 2.4（无条件）：$0 < t \le 1/2 \implies |\zeta'/\zeta(1+it) + 1/(it)| \le 2.635$。

## 4. 关键方法机制与本仓工具库衔接

1. **直接零点展开 + Saffari–Vaughan 平均（§3）**：利用 $[x, \kappa x] \subset [x\nu/\lambda, \kappa x\nu]$（$1 \le \nu \le \lambda$）将 $J_\psi$ 的局部积分平均化，代入 $\psi$ 显式公式后产生双分母 $|1+\rho_1+\bar\rho_2|\,|2+\rho_1+\bar\rho_2| \ge 6 + (\gamma_1 - \gamma_2)^2$，借助 Lemma 2.2 的局部零点密度和与 Brent–Platt–Trudgian (2022) 零点和估计（Lemma 2.6），干净消去非对角振荡。
2. **精细的 $\psi \to \theta$ 过渡（§4）**：直接套用 Saffari–Vaughan 原文会导致误差与主项同阶 $O(\delta \log^2(1/\delta) x^2)$；作者改为对 $\psi(y)-\theta(y)-\sqrt{y}+1$ 写出 Perron 积分（式 (4.2)），换元 $y = e^\nu$ 后通过 Plancherel 转化为 $\int_0^\infty |F(t)|^2 \min\{\delta, \ell/|t|\}^2\,\mathrm{d}t$，再以 Lemma 2.3 的 $\operatorname{Re} s = 1$ 二阶矩将其压为 $O(\delta x^2)$（严格低 $\log^2(1/\delta)$ 阶！）。
3. **与本仓工具库及前沿对比**：
   - 与 `ZetaSelbergMeanValueKit`、`GoldstonMontgomery1987Kit`、`ChebyshevThetaKit`、`ExplicitChebyshevMertensKit` 高度契合，可作为本仓 RH 显式 Selberg 积分的标杆常数；
   - **对比 [`bai-2026-goldbach-one-sided-short-grh`](./bai-2026-goldbach-one-sided-short-grh.md)（Paper A）**：Chirre–Hagen 的 $123\log^2 x$ 是对**一切 $x \ge 2$ 显式有效**的存在性界（至少 1 个哥德巴赫数）；Paper A 在未显式起点 $H \ge H_0$ 下用正定 Fourier 核与 $2\times 2$ 协方差测度给出两侧开区间 $0.64\log^2 H$（手算 $0.82\log^2 H$）内 $\gg \log^2 H$ 个哥德巴赫数且各有 $\gg H/\log^2 H$ 个表示，两者在「全显式 vs 渐近最优常数与重数」上互补。

## 5. 已知勘误、边界局限与排雷警示

1. **【非区间算术数值积分依赖（§4.2.1 脚注 5）】**：中低频段积分 $\int_{1/2}^{10^4} |\zeta'/\zeta(1+it) + 1/(it)|^2\,\mathrm{d}t \le 8400$ 由 Python `mpmath.quad` 数值计算给出，而非经严格误差认证的区间算术（Arb/FLINT）或 Lean 证书；若将该界纳入完全形式化管线，须重做该有限区间的严格区间积分认证。
2. **【本次精读检出的三处局部排版笔误】**：
   - §4.2 式 (4.5) 前将积分范围误印为 `for any a >= b >= 0`（实应为 $0 \le a \le b$，与右端 $(b-a)$ 一致）；
   - §3 末选参句误夹入西班牙语连词 `y`（`we choose \kappa = 100, \lambda = 1.677 y \eta = 5 \cdot 10^{-11}`）；
   - Lemma 2.3 证明中写有 `(with 10^4 <= T_0 <= T)` 但 $T_0$ 从未使用；参考文献 [10] 将作者姓氏 `Oliveira` 拼写为 `Oliviera`。
3. **【哥德巴赫数定义措辞细微差异】**：正文 §1 定义哥德巴赫数为「两**奇**素数之和」（最小者为 $6 = 3+3$），而摘要仅写「两素数之和」。因 $x \ge 2$ 时 $x + 123\log^2 x > 61 > 6$，两种定义在 $x \ge 2$ 下均完全无碍。
4. **【无法触及单点哥猜（B09/B12）】**：该方法依赖对 $y \in [ax, x]$ 积分平方平均，本质上无法把区间长度 $123\log^2 x$ 压至常数 $2$ 以证明固定大偶数的二元哥猜。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 前沿核查（`arXiv:2512.23534v1` 全文 HTML §§1–5 与附录 A 逐节精读 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §1 独立复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2512.23534v1` 完整 HTML（第 1–5 节、Appendix A 及全部 19 条参考文献），并用纯标准库 Python 独立复算了 Lemma 2.4、Theorem 2、Theorem 3、Section 5 阈值及 $x \in [2, 20000]$ 实测验证；**未独立重放 §4.2.1 脚注 5 的 `mpmath.quad` 数值积分及 Lemma A.1 截断至第 $26{,}355{,}867$ 个素数的数值求和**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_01_chirre_hagen`，13 组断言全过）**：
  - Lemma 2.4：$0.578 - 2\log(1-1/(2\pi)) - \log(1-1/(4\pi^2)) < 0.951$，$4/(2\pi-1) + 4/(4\pi^2-1) < 0.862$，$(0.862/2+0.951)/(1-0.951/2) \le 2.635$；
  - Theorem 2：$\mathcal{C}(100, 1.677, 5\cdot 10^{-11}) / (100^2 - 1) \in (2.22571, 2.22572) < 2.2258$；
  - Theorem 3：$\eta = 0.0693$ 时括弧项落于 $(2.5570, 2.5571)$；
  - Section 5：$6\cdot 2.5571 / (1/8 - 10^{-39}) = 122.7408 < 122.75 < 123$；阈值 $122.75\log^2 x / (2x)$ 在 $x = 10^{18}$ 处仍 $> 10^{-13}$，在 $x = 1.1\cdot 10^{18}$ 处首次 $< 10^{-13} < 4\cdot 10^{18}$；
  - 实证扫描：对全部整数 $x \in [2, 20000]$，$(x, x + 123\log^2 x]$ 均含两奇素数之和。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 量词清晰，明确区分 $x \ge 1.1\cdot 10^{18}$ 解析段与 $2 \le x < 4\cdot 10^{18}$ 有限验证段；
  - `log_and_boundary_terms`: `PASS` — 正确处理 $\delta \le 10^{-13}$ 与 $x \ge 2$ 边界，且 $\log(4.0002/(C\log^2 x)) \le 0$ 符号安全；
  - `sign_and_parity`: `PASS` — 奇素数之和定义在 $x \ge 2$ 处无小值漏洞；
  - `effectiveness_clarity`: `PASS` — 全常数显式给出且起算点无隐性依赖；
  - `circularity_hidden_assumptions`: `PASS` — RH 与 Schoenfeld/Dona–Helfgott–Zuniga Alterman/Oliveira e Silva 外部输入透明无循环；
  - `scaling_edge_cases`: `PASS` — 已核验 $x = 10^{18} \to 1.1\cdot 10^{18}$ 的精确跨越阈值；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 arXiv v1 预印本，存在 §4.2 `a >= b >= 0` 等 3 处局部排版笔误；
  - `empirical_or_formal_check`: `CAVEAT` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §1 全部 13 组断言通过，但原文 §4.2.1 有限区间积分依赖非认证 `mpmath.quad`。

## 7. L3 正文与源码获取指引

- arXiv 主页、源码与 PDF：`https://arxiv.org/abs/2512.23534` · `https://arxiv.org/e-print/2512.23534` · `https://arxiv.org/pdf/2512.23534.pdf`
- 本仓 L1 索引与验算脚本：[`chirre-hagen-2025-goldbach-short-intervals.json`](../index.d/chirre-hagen-2025-goldbach-short-intervals.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) · [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) · [`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md) · [`bai-2026-goldbach-one-sided-short-grh`](./bai-2026-goldbach-one-sided-short-grh.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、笔误排雷与独立复算代码。
