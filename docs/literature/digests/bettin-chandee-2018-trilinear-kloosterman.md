# Trilinear forms with Kloosterman fractions (`bettin-chandee-2018-trilinear-kloosterman`)

## 1. 元信息与适用定位

- **规范 ID**：`bettin-chandee-2018-trilinear-kloosterman`（L1 索引：[`bettin-chandee-2018-trilinear-kloosterman.json`](../index.d/bettin-chandee-2018-trilinear-kloosterman.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（现代 Kloosterman 分式三线性界标准外部引擎）
- **作者与出处**：Sandro Bettin, Vorrapan Chandee，*Advances in Mathematics* 328 (2018), 1234–1262（`DOI: 10.1016/j.aim.2018.01.026` · `arXiv:1502.00769` · `OpenAlex: W1633102314`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（对任意三组复权重的 Kloosterman 分式三线性形式证得显著超越 DFI 1997 及小 $A$ 区间 Cauchy–Schwarz + Weil 的幂次节省界，是当代色散法、除数关联与 2026 前沿（[`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 及 Wave 11B `bai-2026-unconditional-forcing-goldbach`、`bai-2026-super-sqrt-parity-reweighting-iii`）的核心外部解析输入；须严守其适用尺度窗口：$0 \le \alpha < 1/7$ 严胜 CS+Weil，而在失衡盒或哥猜大移位 $|\vartheta| \asymp N$ 处会撞 `B13` 退化）
- **核心假设**：无条件（`unconditional`）；含非显式 $O_\varepsilon$ 常数（`constants_effective: false`）
- **关联本仓障碍与模块**：`B13-kloosterman-fractions-and-level-gt-half`、`B05-pan-double-moebius-region-Q` · `KloostermanDispersionKit`、`WeilDispersionKit`、`CrtKloostermanPhaseKit`、`DIProposition3Kit`

## 2. 核心问题与一页导读

在色散法（[`fouvry-1984-bombieri-vinogradov`](./fouvry-1984-bombieri-vinogradov.md)、[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)）、移位除数和与黎曼 $\zeta$ 函数高阶矩研究中，经过 Poisson 求和与互反变换后，核心误差项反复收敛为如下含**Kloosterman 分式** $\frac{\overline{m}}{n}$ 的三线性振荡和：
$$\mathcal{B}(M, N, A) := \sum_{a \sim A} \sum_{m \sim M} \sum_{\substack{n \sim N \\ (m, n) = 1}} \alpha_m \beta_n \nu_a \, e\!\left(\vartheta\,\frac{a\overline{m}}{n}\right),$$
其中 $\alpha_m, \beta_n, \nu_a$ 均为**任意复系数**（无平滑结构！），$\overline{m}$ 为 $m \pmod n$ 的乘法逆元。

若对 $(m, n)$ 直接施 Cauchy–Schwarz 再对内层 $m$ 调 Weil / Pólya–Vinogradov 界，对角线 $a_1 = a_2$ 立刻锁死在 $\|\alpha\|_2\|\beta\|_2\|\nu\|_2 (MN)^{1/2}$——当第三变量长度 $A$ 很小时（如 $A = 1$ 或 $A = X^\alpha$ 很小），这比平凡界 $(AMN)^{1/2}$ 几乎毫无节省！1997 年 Duke、Friedlander 与 Iwaniec（DFI 1997）突破了 $A = 1$ 的双线性壁垒，在 $M = N = X$ 时省出 $(MN)^{1/48}$。2018 年（预印本 2015），Sandro Bettin 与 Vorrapan Chandee 在 *Advances in Mathematics* 全面攻克一般三线性情形：不仅在 $A = 1$ 双线性端点将节省从 $1/24$ 提高到 $1/20$，更对一般 $A \ge 1$ 榨出超越 DFI 与小 $A$ 区间 Cauchy–Schwarz + Weil 的统一幂次节省！

## 3. 核心定理、边界与定量结果

- **主定理（Theorem 1，Bettin–Chandee 2018）**：设 $\vartheta \neq 0$，$\alpha_m, \beta_n, \nu_a$ 分别为支撑在二进区间 $m \sim M, n \sim N, a \sim A$ 上的任意复序列。则对任意 $\varepsilon > 0$，无条件成立
  $$\mathcal{B}(M, N, A) \ll_\varepsilon \|\alpha\|_2 \|\beta\|_2 \|\nu\|_2 \left(1 + \frac{|\vartheta| A}{M N}\right)^{1/2} \Bigl((A M N)^{7/20 + \varepsilon} (M + N)^{1/4} + (A M N)^{3/8 + \varepsilon} (A M + A N)^{1/8}\Bigr).$$
- **平衡情形 $M = N = X,\; A = X^\alpha$（$|\vartheta| = 1, 0 \le \alpha \le 2$）的精确有理指数比较**（抽出乘在 $\|\alpha\|_2 \|\beta\|_2 \|\nu\|_2$ 后的有效指数）：
  - 平凡界：$(AMN)^{1/2} \longmapsto 1 + \frac{1}{2}\alpha$；
  - DFI (1997) 逐 $a$ 平凡求和：$(AMN)^{1/2}(MN)^{-1/48} \longmapsto \frac{23}{24} + \frac{1}{2}\alpha$；
  - Cauchy–Schwarz over $(m,n)$ + Weil：$(MN)^{1/2} + A^{1/2} N^{3/4} \longmapsto \max\!\left(1,\; \frac{3}{4} + \frac{1}{2}\alpha\right)$；
  - **Bettin–Chandee (2018)**：$\max\!\left(\frac{19}{20} + \frac{7}{20}\alpha,\; \frac{7}{8} + \frac{1}{2}\alpha\right)$！
  - **精确胜出窗口**：
    1. 对**一切 $\alpha \ge 0$**，Bettin–Chandee 严格优于 DFI (1997)（在双线性端点 $\alpha = 0$ 处 $\frac{19}{20} < \frac{23}{24}$，净省 $\frac{1}{120}$）；
    2. 在**整个小到中等 $A$ 区间 $0 \le \alpha < \frac{1}{7}$** 上，Bettin–Chandee 严格击败 Cauchy–Schwarz + Weil（精确交点位于 $\alpha = \frac{1}{7}$，此处 $\frac{19}{20} + \frac{7}{20}\cdot\frac{1}{7} = 1$）；两项自身在 $\alpha = \frac{1}{2}$ 处交汇于 $\frac{9}{8}$。
- **典型下游应用**：行列式方程 $ad - bc = h$ 的计数改进、线性同余方程解的均匀分布、黎曼 $\zeta$ 函数与 Dirichlet 多项式乘积的二阶矩，以及当代 2026 色散/除数重加权预印本（[`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 及 Wave 11B `bai-2026-unconditional-forcing-goldbach`、`bai-2026-super-sqrt-parity-reweighting-iii`）的直接外部输入。

## 4. 关键方法机制与本仓工具库衔接

1. **互反律 + 放大器/移位 + 完整 Kloosterman 和谱理论**：
   - 借助 Kloosterman 分式互反恒等式 $\frac{\overline{m}}{n} + \frac{\overline{n}}{m} \equiv \frac{1}{mn} \pmod 1$（$(m, n) = 1$）灵活交换模长与分子位置，吸收非对称尺度；
   - 在剥离一个或两个任意系数序列时，联用 Cauchy–Schwarz、Voronoi / Poisson 求和、双变量移位（amplification / $q$-van der Corput）与 [`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) 的 Kloosterman 和谱均值估计（Kuznetsov 迹公式 + Maass 形式特征值界），同时避免让 $a_1 = a_2$ 对角线退化回平凡界；
   - 通过平衡互反两侧与放大器长度参数，锁定指数 $7/20$ 与 $3/8$ 的最优权衡。
2. **与本仓 Lean 4 工具库的衔接**：
   - `KloostermanDispersionKit`、`WeilDispersionKit`、`CrtKloostermanPhaseKit` 与 `DIProposition3Kit` 分别在纯 Mathlib 层形式化了色散骨架、Weil 分支、CRT Kloosterman 相位拆解与 Deshouillers–Iwaniec 命题 3 装配框架，为检验三线性分式和的代数互反与尺度边界提供了精确支撑。

## 5. 已知勘误、边界局限与排雷警示

- **【定量尺度切换警示】大 $A$ 切换回 CS+Weil、极端失衡盒须换用 Pascadi (2026)**：经精确有理核算，在平衡盒 $M = N = X$ 下，当 $\alpha \ge 1/7$ 时简单的 Cauchy–Schwarz + Weil 反而优于 Theorem 1；此外当 $M \ll N$ 严重失衡且 $A$ 很小时，第一项 $(AMN)^{7/20} N^{1/4}$ 可能失去相对平凡界 $(AMN)^{1/2}$ 的节省——这正是 [`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 针对非平衡分式和与光滑模展开新突破的直接动因。
- **【二元哥猜排雷红线（`B13` / `B05`）】增长移位因子 $(1 + |\vartheta|A/(MN))^{1/2}$**：在二元哥猜中若移位参数 $|\vartheta|$ 随主尺度 $N$ 同步增长，Theorem 1 前导因子 $(1 + |\vartheta|A/(MN))^{1/2}$ 将迅速膨胀并吞噬全部节省；同时如 [`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 审校所警示，即便借助现代 Kloosterman 分式和界，二元哥猜仍受制于平衡四变量 $\mathrm{SL}(2, \mathbb{Z})$ 秩-1 扭转与奇偶壁垒（`B13`、`B05`）。
- **非显式常数**：Theorem 1 含非显式 $O_\varepsilon$ 隐含常数（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.1016/j.aim.2018.01.026` · `arXiv:1502.00769` · `OpenAlex: W1633102314` + 与 [`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 交叉校对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §10 精确指数比较与直接复算）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex/arXiv 三源实时核验书目与摘要（`W1633102314` 被引 50 次、`arXiv:1502.00769v1`、Elsevier `Adv. Math. 328, 1234–1262`）、对 Theorem 1 指数在全参数域与 DFI (1997) 及 CS+Weil 的独立纸笔比较，以及纯标准库 Python 对有理指数交点、Kloosterman 互反恒等式和有限盒 $\mathcal{B}(25, 25, 10)$ 真实相消比的直接复算；未对全文 29 页 PDF 执行逐行重证。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 10]`）**：
  - **Theorem 1 精确有理指数对比断言**：在 $M = N = X, A = X^\alpha$ 上严格验证：（1）双线性端点 $\alpha = 0$ 处 Bettin–Chandee `19/20 < DFI 23/24 < CS+Weil 1`（净胜 DFI 精确为 `1/120`）；（2）对全部采样 $\alpha \in [0, 1]$ 均严格优于 DFI 与平凡界；（3）在 $0 \le \alpha < 1/7$ 上严格击败 CS+Weil，精确交点为 $\alpha = 1/7$（`exp_bc(1/7) == 1`），Theorem 1 两项精确交点为 $\alpha = 1/2$（共值 `9/8`）；
  - **Kloosterman 互反恒等式全量验证**：对 $1 \le m, n \le 30$ 的全部 `555` 个互素对精确验证 $\frac{\overline{m}}{n} + \frac{\overline{n}}{m} \equiv \frac{1}{mn} \pmod 1$（误差 `< 1e-12`）；
  - **有限三线性盒直接相消实测**：在 $(A, M, N) = (10, 25, 25)$ 互素盒上以三组完全不同权重（常权、Möbius 权、振荡权）直接精确求和 $\mathcal{B}(25, 25, 10)$，实测相对平凡互素质量之比分别为 `{'unit': 0.0190, 'mobius': 0.0412, 'oscillatory': 0.0362}`，全部呈现强相消（比平凡界低 24 倍至 52 倍！）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 任意复系数 $L^2$ 范数与非零参数 $\vartheta \neq 0$ 量化严格清晰；
  - `log_and_boundary_terms`: `PASS` — 前导因子 $(1 + |\vartheta|A/(MN))^{1/2}$ 与 $(AMN)^{7/20+\varepsilon}, (AMN)^{3/8+\varepsilon}$ 齐次量纲核验无误；
  - `sign_and_parity`: `PASS` — 互反恒等式相位符号与复指数和相消验证无误；
  - `effectiveness_clarity`: `CAVEAT` — 含非显式 $O_\varepsilon$ 隐含常数；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件自守谱 + 互反估计，无循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 精确界定 $0 \le \alpha < 1/7$ 严胜 CS+Weil 窗口、大 $A$ 切换点及失衡盒/大 $|\vartheta|$ 退化边界（`B13`）；
  - `citation_and_errata`: `PASS` — DOI、arXiv 与 OpenAlex 三源精确交叉核验无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 10]` 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 开放预印本：`https://arxiv.org/abs/1502.00769`
- 官方 DOI（Elsevier *Advances in Mathematics* Open Archive）：`https://doi.org/10.1016/j.aim.2018.01.026`
- OpenAlex 书目记录：`https://openalex.org/W1633102314`
- 关联色散与 Kloosterman 谱系：[`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) · [`fouvry-1984-bombieri-vinogradov`](./fouvry-1984-bombieri-vinogradov.md) · [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) · [`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md)（另参见 Wave 11B 外部输入引用 `bai-2026-unconditional-forcing-goldbach` 与 `bai-2026-super-sqrt-parity-reweighting-iii`）
- 版权提示：arXiv 与 Elsevier Open Archive 开放获取论文；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方指针，绝不镜像原 PDF。
