# On some exponential sums (`weil-1948-exponential-sums`)

## 1. 元信息与适用定位

- **规范 ID**：`weil-1948-exponential-sums`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：André Weil，*Proceedings of the National Academy of Sciences of the United States of America* 34(5) (1948), 204–207（[`DOI: 10.1073/pnas.34.5.204`](https://doi.org/10.1073/pnas.34.5.204) · [`Zbl 0032.26102`](https://zbmath.org/0032.26102)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（有限域克鲁斯特曼和与多项式指数和的最优平方根界，常数完全显式且不可再降；工程注意事项在于 Lean 4/Mathlib 尚缺 $p \ge 11$ 的曲线 RH 证明，且逐点 $p^{1/2}$ 天花板无法单独突破 `B13` 的 $q = X^{1/2}$ 屏障）
- **核心假设**：无条件（`unconditional`），全部常数**完全显式且尖锐**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`DIWeilBranchKit`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)

## 2. 核心问题与一页导读

在 [`kloosterman-1926-quaternary-quadratic`](./kloosterman-1926-quaternary-quadratic.md) 用纯初等四阶矩给出 $|S(m, n; p)| \le 2^{1/4} p^{3/4}$ 之后，人们长期猜想克鲁斯特曼和的真实阶数应为平方根相消 $O(\sqrt{p})$。André Weil 在仅 4 页的 PNAS 短文中，直接应用他刚完成的有限域上代数曲线黎曼猜想（Hasse–Weil 定理与 Artin–Schreier 覆盖 $y^p - y = mx + nx^{-1}$ 的 $L$-函数零点均在 $|\alpha_j| = \sqrt{p}$ 上），一举证明了精确界 $|S(m, n; p)| \le 2\sqrt{p}$ 以及一般单变量多项式指数和界 $|\sum_{x \in \mathbb{F}_p} e(f(x)/p)| \le (\deg f - 1)\sqrt{p}$。该结果成为现代解析数论中几乎一切指数和、等差数列色散与筛法估计的「标准逐点黑盒」。

## 3. 可复用定理与引理清单

- **Weil 素数模克鲁斯特曼和尖锐界**：对任意素数 $p$ 及任意整数 $m, n$ 满足 $p \nmid \gcd(m, n)$，
  $$|S(m, n; p)| = \left|\sum_{x \in \mathbb{F}_p^\times} e\!\left(\frac{mx + n\bar{x}}{p}\right)\right| \le 2\sqrt{p}.$$
  确切而言，存在 $\theta_{m,n,p} \in [0, \pi]$ 使得 $S(m, n; p) = 2\sqrt{p}\cos\theta_{m,n,p}$（当 $p \nmid mn$），且按 Katz 的 Sato–Tate 定理，系数 $2$ 在渐近意义下不可改进。
- **Estermann (1961) 合数模标准推广**：联用 CRT 扭曲积性与素数幂 $p^k$（$k \ge 2$）的初等 $p$-进平稳相位计算，对任意正整数 $q \ge 1$ 及任意 $m, n \in \mathbb{Z}$，
  $$|S(m, n; q)| \le \tau(q)\,\gcd(m, n, q)^{1/2}\,\sqrt{q}$$
  （这正是本仓 [`DIWeilBranchKit`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) 所对接的 `cuspWeilMajorant` 精确形态）。
- **Weil 单变量多项式指数和界**：设 $f \in \mathbb{Z}[X]$ 满足 $d = \deg f \ge 1$、$p \nmid \operatorname{lc}(f)$ 且 $p \nmid d$（避免 Artin–Schreier 退化 $f(x) \equiv g(x)^p - g(x) \pmod p$），则
  $$\left|\sum_{x \in \mathbb{F}_p} e\!\left(\frac{f(x)}{p}\right)\right| \le (d - 1)\sqrt{p}.$$

## 4. 核心证明思路与形式化切入点

1. **Artin–Schreier 曲线与 $L$-函数零点**：对 $p \nmid mn$，将 $S(m, n; p)$ 识别为有限域 $\mathbb{F}_p$ 上曲线 $y^p - y = mx + nx^{-1}$ 对应非平凡加性特征的 Artin $L$-多项式的一阶系数之负，其次数恰为 $2$，两个互逆根满足 $|\omega_1| = |\omega_2| = \sqrt{p}$，立得 $|S(m, n; p)| = |\omega_1 + \omega_2| \le 2\sqrt{p}$。1970 年代 Stepanov 与 Bombieri 给出了不依赖 étale 上同调的纯多项式/Riemann–Roch 初等证明，大大降低了形式化门槛（但尚未进入 Mathlib）。
2. **本仓 Lean 4 工具箱的「双轨工程策略」**：
   - **零公理初等轨**（[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)）：使用 [`kloosterman-1926-quaternary-quadratic`](./kloosterman-1926-quaternary-quadratic.md) 的 $2^{1/4} p^{3/4}$ 界，纯 Mathlib 零额外公理；
   - **参数化 Weil 轨**（[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) & [`DIWeilBranchKit`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean)）：将素数模 Weil 界 $|S(m, n; p)| \le 2\sqrt{p}$ 抽象为显式假设接口，并已在 `DIWeilBranchKit` 中零代数几何地闭合了 $p \le 7$ 分支（利用 $2p^3 \le 16p^2 \iff p \le 8$！）及全共享分支 `gcdWQ`（任意素数幂），同时在 `WeilDispersionKit` 中清晰对比了 `kloosterman1926_two_sevenths_margin`（$R_0 \le N^{2/7}$）与 `weil_one_third_and_two_fifths_margin`（$R_0 \le N^{1/3}, N^{2/5}$）。

## 5. 已知勘误、边界局限与排雷警示

- **逐点平方根天花板与 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)**：Weil 界虽已把单个克鲁斯特曼和压至终极的 $O(\sqrt{q})$，但对等差数列分布水平一旦越过 $q = X^{1/2}$ 或哥猜区域 $Q$ 的对称边界 $\beta = \beta' = 1/3$，逐点取绝对值套用 Weil 界仍撞上平方根死线！要进一步突破 $1/2$，必须转向**跨模数克鲁斯特曼和的谱平均相消**（Kuznetsov 迹公式 / Deshouillers–Iwaniec 1982 / [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) / [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)），或是如 [`friedlander-iwaniec-1985-incomplete-kloosterman`](./friedlander-iwaniec-1985-incomplete-kloosterman.md) 那样借助 Deligne 更高维 Weil 猜想处理多变量超克鲁斯特曼和。
- **特征 $p$ 多项式退化陷阱**：在应用多项式 Weil 界时务必排除 $f(x) = x^p - x$（在 $\mathbb{F}_p$ 上恒为 $0$，指数和等于 $p$ 而非 $(p-1)\sqrt{p}$！）等 Artin–Schreier 退化情形；安全充分条件为 $1 \le \deg f < p$ 且 $p \nmid \operatorname{lc}(f)$。
- **版权红线**：本仓仅维护非营利学术摘要、核查记录与官方 DOI/zbMATH 指针，不镜像 PNAS 原文 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`DOI 10.1073/pnas.34.5.204` + `Zbl 0032.26102` + 源码核对 [`DIWeilBranchKit.lean`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §2 & §5）
- **核查范围声明**：本次核查结合 `DOI 10.1073/pnas.34.5.204` / `Zbl 0032.26102` 书目信息、*Iwaniec–Kowalski* Ch. 11 对 Weil 界与 Estermann 推广的系统陈述、本仓 [`DIWeilBranchKit.lean`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) / [`WeilDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 源码状态，以及 Python `verify_batch_6a.py` 对素数模/合数模克鲁斯特曼和与三次多项式指数和的实测断言，未对 1948 年 PNAS 扫描页执行逐字 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 2 & 5]`）**：
  - **素数模 Weil 界与 Kloosterman 界交叉点**：在全体奇素数 $p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$ 与一切 $1 \le m < p$ 上精确验证 $|S(m, 1; p)| \le 2\sqrt{p}$，并断言精确阈值：$2^{1/4} p^{3/4} < 2\sqrt{p}$ 对 $p \in \{3, 5, 7\}$ 成立，$2\sqrt{p} < 2^{1/4} p^{3/4}$ 对 $p \in \{11, 13, 17, 19, 23\}$ 严格成立；
  - **合数模 Estermann–Weil 界**：对 $q \in \{15, 21, 35\}$ 与多组含公共因子的 $(m, n) \in \{(1,1),(2,3),(3,5),(4,7)\}$ 验证 $|S(m, n; q)| \le \tau(q)\gcd(m, n, q)^{1/2}\sqrt{q}$ 全部成立；
  - **三次多项式 Weil 界**：对 $f(x) = x^3 + ax$（$a \in \{1, 2, 3\}$，$p \in \{5, 7, 11, 13, 17, 19, 23\}$）全部验证 $|\sum_{x=0}^{p-1} e(f(x)/p)| \le 2\sqrt{p}$，实测最大比值达 $0.9002 \le 1$（紧贴常数 $2$ 的尖锐度）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 素数模及 Estermann 合数推广的参数量词清晰准确；
  - `log_and_boundary_terms`: `PASS` — 零对数损失，常数 $2$ 与 $\deg f - 1$ 均尖锐；
  - `sign_and_parity`: `PASS` — 与曲线 Frobenius 特征值共轭配对完全一致；
  - `effectiveness_clarity`: `PASS` — 全部常数完全显式；
  - `circularity_hidden_assumptions`: `PASS` — 基于已完全证明的曲线黎曼猜想（无条件成立）；
  - `scaling_edge_cases`: `CAVEAT` — 多项式界须防范特征 $p$ 下的 Artin–Schreier 退化（$p \mid \deg f$），合数模须计入 $\tau(q)(m, n, q)^{1/2}$；
  - `citation_and_errata`: `PASS` — PNAS 34(5) 信息精确无勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` 与本仓 `DIWeilBranchKit` 双重核验通过。

## 7. L3 正文与源码获取指引

- 官方出版商页面（PNAS DOI）：`https://doi.org/10.1073/pnas.34.5.204`
- zbMATH 书目入口：`https://zbmath.org/0032.26102`
- 现代精读替代本与本仓接口：H. Iwaniec & E. Kowalski, *Analytic Number Theory* (2004), Chapter 11（[`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)）；本仓 [`WeilDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 与 [`DIWeilBranchKit.lean`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean)。
