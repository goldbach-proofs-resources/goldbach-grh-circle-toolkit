# On the representation of numbers in the form $ax^2 + by^2 + cz^2 + dt^2$ (`kloosterman-1926-quaternary-quadratic`)

## 1. 元信息与适用定位

- **规范 ID**：`kloosterman-1926-quaternary-quadratic`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Hendrik Douwe Kloosterman，*Acta Mathematica* 49(3–4) (1926), 407–464（部分目录按合订卷记为 1927 · [`DOI: 10.1007/bf02564120`](https://doi.org/10.1007/bf02564120) · [`JFM 53.0155.01`](https://zbmath.org/53.0155.01)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（克鲁斯特曼和与圆法细化的奠基之作，其初等四阶矩恒等式与逐点界 $2^{1/4} p^{3/4}$ 已由本仓 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 纯 Mathlib 完整形式化；逐点指数 $3/4$ 已被 [`weil-1948-exponential-sums`](./weil-1948-exponential-sums.md) 改进至 $1/2$，但零代数几何方法在 Lean 4 工程化中极具实战价值）
- **核心假设**：无条件（`unconditional`），核心克鲁斯特曼和四阶矩恒等式与逐点界常数**完全显式有效**（`constants_effective: true`，四元二次型渐近表法起始阈值除外）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)

## 2. 核心问题与一页导读

经典 Hardy–Littlewood 圆法处理 $s \ge 5$ 元二次型时，可直接利用 Gauss 和模长控制 Farey 弧误差；但当变量降至 $s = 4$（正定对角四元二次型 $ax^2 + by^2 + cz^2 + dt^2$）时，逐弧取绝对值恰巧失去收敛所需的幂次节省。Kloosterman (1926) 的创举在于**保留相邻 Farey 弧端点间的相位相消**（即圆法的**克鲁斯特曼细化**），把误差归结为一类全新的模逆指数和——**克鲁斯特曼和**：
$$S(m, n; q) = \sum_{\substack{x \bmod q \\ (x, q) = 1}} e\!\left(\frac{mx + n\bar{x}}{q}\right).$$
更为关键的是，Kloosterman 不借助任何代数几何工具，仅通过有限域 $\mathbb{F}_p^\times$ 上四元组方程组的初等计数，精确算出 $S(m, n; p)$ 的**四阶矩闭合公式**，从而首次对完整指数和建立了非平凡的幂次节省 $|S(m, n; p)| \le 2^{1/4} p^{3/4}$，一举攻克四元二次型渐近公式，并开启了跨越一个世纪的 Kloosterman 和与色散法理论。

## 3. 可复用定理与引理清单

- **精确二阶矩与单位伸缩不变性（对所有素数 $p$ 与 $p \nmid n$）**：
  - 实值性与边界值：$S(m, n; q) \in \mathbb{R}$，$S(0, 0; q) = \varphi(q)$，$S(0, n; p) = S(m, 0; p) = -1$（$p \nmid mn$）；
  - 单位轨道不变性：$S(u m, u^{-1} n; q) = S(m, n; q)$（$(u, q) = 1$），故对 $p \nmid mn$ 有 $S(m, n; p) = S(mn, 1; p)$；
  - 扭曲积性（CRT）：若 $(q_1, q_2) = 1$，则 $S(m, n; q_1 q_2) = S(m\bar{q}_2, n\bar{q}_2; q_1)\,S(m\bar{q}_1, n\bar{q}_1; q_2)$；
  - 精确二阶矩：$\sum_{m \bmod q} |S(m, n; q)|^2 = q\varphi(q)$（对素数 $p$ 且 $p \nmid n$，剔除 $m = 0$ 得 $\sum_{m=1}^{p-1} |S(m, n; p)|^2 = p^2 - p - 1$）。
- **Kloosterman (1926) 素数域精确四阶矩恒等式（对任意奇素数 $p \ge 3$）**：
  - **全二维四阶矩**（`KloostermanDispersionKit.kloostermanSum_fourth_sum_all_prime`）：
    $$\sum_{m \in \mathbb{F}_p} \sum_{n \in \mathbb{F}_p} |S(m, n; p)|^4 = p^2 (p - 1)(3p - 6);$$
  - **非零二维四阶矩**（`KloostermanDispersionKit.kloostermanSum_fourth_sum_nonzero_prime`）：
    $$\sum_{m \in \mathbb{F}_p^\times} \sum_{n \in \mathbb{F}_p^\times} |S(m, n; p)|^4 = (p - 1)\bigl(2p^3 - 3p^2 - 3p - 1\bigr);$$
  - **固定 $n \in \mathbb{F}_p^\times$ 的一维四阶矩**：由单位轨道不变性除以 $(p - 1)$ 得
    $$\sum_{m=1}^{p-1} |S(m, n; p)|^4 = 2p^3 - 3p^2 - 3p - 1, \qquad \sum_{m=0}^{p-1} |S(m, n; p)|^4 = 2p^3 - 3p^2 - 3p.$$
- **零代数几何逐点上界（`kloostermanSum_norm_le_prime` & `kloostermanSum_norm_le_squarefree`）**：
  - 素数模：对任意素数 $p$ 与 $p \nmid mn$，$|S(m, n; p)|^4 \le 2p^3$，即 $|S(m, n; p)| \le 2^{1/4} p^{3/4}$；
  - 无平方因子合数模：由 CRT 扭曲积性立得 $|S(m, n; q)| \le \tau(q)^{1/4} q^{3/4}$（$(mn, q) = 1$）。

## 4. 核心证明思路与形式化切入点

1. **四元组计数与双曲轨道平均**：展开 $\sum_{m, n \in \mathbb{F}_p} |S(m, n; p)|^4 = p^2 \cdot \#Q_p$，其中 $Q_p$ 为满足 $x_1 + x_2 = y_1 + y_2$ 且 $x_1^{-1} + x_2^{-1} = y_1^{-1} + y_2^{-1}$ 的单位四元组 $(x_1, x_2, y_1, y_2) \in (\mathbb{F}_p^\times)^4$。由 $x_1^{-1} + x_2^{-1} = \frac{x_1+x_2}{x_1 x_2}$ 立即推出：要么 $x_1 + x_2 = y_1 + y_2 = 0$（给出 $(p-1)^2$ 解），要么 $x_1 + x_2 = y_1 + y_2 \ne 0$ 且 $x_1 x_2 = y_1 y_2$，于是 $\{x_1, x_2\} = \{y_1, y_2\}$！精确去重计数即得 $\#Q_p = (p-1)(3p-6)$。随后剥离 $m = 0$ 与 $n = 0$ 的平凡项，再利用 $(p-1)$ 元轨道 $\{(um, u^{-1}n)\}$ 上 $|S|^4$ 取值恒同，便立得 $(p-1)|S(m, n; p)|^4 \le (p-1)(2p^3 - 3p^2 - 3p - 1) < (p-1)\cdot 2p^3$。
2. **本仓 Lean 4 零公理直接形式化**：
   - [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 已**完整形式化**上述全部步骤（`kloostermanSum_fourth_sum_all_prime`, `kloostermanSum_fourth_sum_nonzero_prime`, `kloostermanSum_norm_pow_four_le_prime`, `kloostermanSum_norm_le_prime`, `kloostermanSum_norm_le_squarefree`），并直接驱动了不完全模逆和完备化与无条件超平方根双线性色散界（`bilinear_dispersion_beyond_sqrt_margin`，素数模达 $p \le X^{4/7}/L^{8/7}$）；
   - [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 亦给出 `kloosterman1926_two_sevenths_margin`（$R_0 \le N^{2/7}$）与 `weil_one_third_and_two_fifths_margin` 的直接对比；
   - 在尚无 Mathlib étale 上同调库的情况下，Kloosterman (1926) 的纯初等四阶矩路线是当前 Lean 4 形式化中最强可用的零公理完整 Kloosterman 界。

## 5. 已知勘误、边界局限与排雷警示

- **逐点指数 $3/4 \to 1/2$ 的超越与小素数交叉点**：[`weil-1948-exponential-sums`](./weil-1948-exponential-sums.md) 借助有限域曲线黎曼猜想把素数模上界锐化为 $|S(m, n; p)| \le 2\sqrt{p}$。对比 $(2^{1/4} p^{3/4})^4 = 2p^3$ 与 $(2\sqrt{p})^4 = 16p^2$ 可见：$2p^3 \le 16p^2 \iff p \le 8$！因此对 $p \ge 11$，Weil 界严格更强；而对 $p \in \{2, 3, 5, 7\}$，Kloosterman (1926) 初等界反而比 $2\sqrt{p}$ 更紧（本仓 [`DIWeilBranchKit`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) 正是利用这一事实零代数几何证得 $p \le 7$ 的 Weil 分支）。
- **警惕一维 vs 二维四阶矩的 $(p-1)$ 因子**：固定 $n \not\equiv 0 \pmod p$ 时，$\sum_{m=1}^{p-1} |S(m, n; p)|^4 = 2p^3 - 3p^2 - 3p - 1$（$O(p^3)$ 阶）；唯有同时对 $m, n \in \mathbb{F}_p^\times$ 求双重和，结果才是 $(p-1)(2p^3 - 3p^2 - 3p - 1)$（$O(p^4)$ 阶）。
- **与 `B13` 超 $1/2$ 障碍的联系**：无论 Kloosterman ($p^{3/4}$) 还是 Weil ($p^{1/2}$)，逐点界在等差数列模长越过 $X^{1/2}$ 或哥德巴赫区域 $Q$（[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)）处均遭遇瓶颈，进一步突破必须依赖跨模数平均相消（如 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) 与 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)）。
- **版权红线**：本仓严格恪守非营利学术导航定位，不镜像 *Acta Mathematica* 原文 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`DOI 10.1007/bf02564120` + `JFM 53.0155.01` + 源码核对 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §2）
- **核查范围声明**：本次核查结合 `DOI 10.1007/bf02564120` / `JFM 53.0155.01` 书目元信息、本仓已编译通过的纯 Mathlib 形式化证明 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)（L744–920），以及 Python `verify_batch_6a.py` 对全体奇素数 $p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$ 与合数模 $q \in \{15, 21, 35\}$ 的直接复算断言；未对 1926 年全文中四元二次型奇异级数全部算术分支逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 2 & 5]`）**：
  - **精确性、实值性与轨道不变性**：在 $p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$ 上全部验证 $|\mathrm{Im}\, S(m, 1; p)| < 10^{-11}$、$S(0, 0; p) = p - 1$、$S(0, 1; p) = -1$、$|S(m, n; p) - S(mn \bmod p, 1; p)| < 10^{-11}$；
  - **一维/二维二阶矩与四阶矩精确恒等式**：对上述全部 8 个奇素数精确验证：
    - $\sum_{m=0}^{p-1} |S(m, 1; p)|^2 = p(p-1)$、$\sum_{m=1}^{p-1} |S(m, 1; p)|^2 = p^2 - p - 1$（误差 $< 10^{-9}$）；
    - $\sum_{m=1}^{p-1} |S(m, 1; p)|^4 = 2p^3 - 3p^2 - 3p - 1$（例如 $p=3 \mapsto 17,\; p=5 \mapsto 159,\; p=7 \mapsto 517,\; p=11 \mapsto 2265,\; p=13 \mapsto 3847$，误差 $< 10^{-7}$）；
    - 2D 非零和 $(p-1)(2p^3 - 3p^2 - 3p - 1)$ 与全 2D 和 $p^2(p-1)(3p-6)$ 全部精确匹配（误差 $< 10^{-6}$）；
  - **逐点界与 $p = 8$ 交叉点**：验证 $|S(m, 1; p)| \le \min(2^{1/4} p^{3/4},\; 2\sqrt{p})$，且严格满足 $2^{1/4} p^{3/4} < 2\sqrt{p}$ 当且仅当 $p \in \{3, 5, 7\}$，$2\sqrt{p} < 2^{1/4} p^{3/4}$ 当且仅当 $p \in \{11, 13, 17, 19, 23\}$；
  - **CRT 扭曲积性与合数界**：对 $(q_1, q_2) \in \{(3, 5), (3, 7), (5, 7)\}$ 验证 CRT 因子分解误差 $< 10^{-10}$ 且满足无平方因子上界 $\tau(q)^{1/4} q^{3/4}$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部素数与无平方因子模量词与互素条件严格精确；
  - `log_and_boundary_terms`: `PASS` — 零参数边界 $S(0,0;q)=\varphi(q)$、$S(0,n;p)=-1$ 剥离精确无误；
  - `sign_and_parity`: `PASS` — Kloosterman 和严格实值，四阶矩展开相位精确配对；
  - `effectiveness_clarity`: `CAVEAT` — 核心 Kloosterman 界完全显式有效，四元二次型渐近表法阈值为非显式渐近；
  - `circularity_hidden_assumptions`: `PASS` — 纯初等无条件，零代数几何与零额外公理；
  - `scaling_edge_cases`: `PASS` — 奇素数 $p \ge 3$ 与 $p = 2$（$|S| \le 1$）全覆盖；
  - `citation_and_errata`: `CAVEAT` — 标注 *Acta Math.* 49(3–4) 的 1926 刊期与 1927 合订卷编目差异；
  - `empirical_or_formal_check`: `PASS` — 已同时获本仓 Lean 4 零公理形式化证明与 `verify_batch_6a.py` 数值双重认证。

## 7. L3 正文与源码获取指引

- 官方出版商页面（*Acta Mathematica* DOI）：`https://doi.org/10.1007/bf02564120`
- zbMATH / JFM 书目入口：`https://zbmath.org/53.0155.01`
- 本仓直接对应的纯 Mathlib Lean 4 形式化源码：[`lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)。
