# Primes in arithmetic progressions to large moduli, and Goldbach beyond the square-root barrier (`lichtman-2023-primes-ap-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`lichtman-2023-primes-ap-goldbach`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Jared Duker Lichtman（附录与 Sary Drappeau 合写），`arXiv:2309.08522v1`（2023-08-30，预印本）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（大模数等差数列素数分布与二元哥猜上界的突破性预印本；核查精确区分了小剩余类 $66/107$ 与增长剩余类 $153/256$ 两档分布水平，并标注其为未评审 v1、非有效常数且属上界筛法未破奇偶屏障）
- **核心假设**：$66/107$、$153/256$ 及定理 1.1–1.2 均无条件成立（`unconditional`，使用 Kim–Sarnak 界 $\theta \le 7/32$）；$5/8$ 扩展条件依赖于 Selberg 特征值猜想 / Ramanujan–Petersson 猜想 $\theta = 0$（`conditional-other`）；常数非有效（`constants_effective: false`）
- **关联障碍与模块**：障碍 `B13-kloosterman-fractions-and-level-gt-half`、`B04-eh-parity-shrink`；模块 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean)、[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)、[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)

## 2. 核心问题与一页导读

自 Bombieri–Vinogradov (1965) 确立素数等差数列 $1/2$ 分布水平以来，固定剩余类下的双/三可分解权分布水平先后由 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)（$4/7 \approx 0.5714$）与 Maynard（2025 Part I/II，$3/5 = 0.600$）推进；然而在**二元哥德巴赫问题**中，目标剩余类 $a = N$ 随规模同步增长，此前全部上界（直至 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 的 $3.9104\,\Pi_a(a)$）都仍停留在 $1/2$ 水平。Lichtman 通过优化 Deshouillers–Iwaniec（1982）谱大筛在例外特征值谱与剩余类 $a$ 一致性上的估计（Theorem 1.8 五线性 Kloosterman 形式），一方面将小剩余类三可分解分布水平推进至无条件新纪录 **$66/107 \approx 0.616822$**（Selberg 特征值猜想下达 **$5/8 = 0.625$**），另一方面首次对增长剩余类 $|a| < x^{1+\varepsilon}$ 突破平方根壁垒达 **$153/256 \approx 0.597656$**，由此将二元哥猜渐近上界一口气改善约 $13.29\%$ 至 **$3.3907\,\Pi_a(a)$**。

## 3. 核心定理、边界与定量结果

记 $\Pi_a(x) := \frac{2\mathfrak{S}_a x}{(\log x)^2}$，其中 $\mathfrak{S}_a := \prod_{p>2}\frac{1-2/p}{(1-1/p)^2}\prod_{2<p\mid a}\frac{1-1/p}{1-2/p}$（对应 Hardy–Littlewood 预测 $G(a) \sim \Pi_a(a)$）；记 $\theta = \sup_q \max(0, \sqrt{1 - 4\lambda_1(q)})$ 为 $\Gamma_0(q)$ 例外特征值指数（Kim–Sarnak 给出 $\theta \le 7/32$，Selberg 特征值猜想断言 $\theta = 0$）：

- **Theorem 1.7 & Corollary 1.5（三可分解权分布水平）**：对任意三可分解权 $\lambda_q$（Definition 1.4），
  1. 小剩余类 $0 < |a| < x^\varepsilon$ 上一致达到分布水平
     $$\boldsymbol{\vartheta} = \frac{5 - 4\theta}{8 - 6\theta} - \varepsilon \;\xrightarrow{\;\theta = 7/32\;}\; \frac{66}{107} - \varepsilon \approx 0.616822 - \varepsilon \quad (\theta = 0 \text{ 时为 } \tfrac{5}{8} = 0.625);$$
  2. 增长剩余类 $0 < |a| < x^{1+\varepsilon}$ 上一致达到分布水平（需 Ramanujan–Petersson 界 $\theta \le 7/32$）
     $$\boldsymbol{\vartheta}_1 = \frac{5 - \theta}{8} - \varepsilon \;\xrightarrow{\;\theta = 7/32\;}\; \frac{153}{256} - \varepsilon \approx 0.597656 - \varepsilon \quad (\theta = 0 \text{ 时为 } \tfrac{5}{8}).$$
- **Theorems 1.1 & 1.2（孪生素数与二元哥猜新上界）**：对充分大 $x$ 及充分大偶数 $a$，
  $$\pi_2(x) \lesssim 3.2290\,\Pi_2(x), \qquad G(a) \lesssim 3.3907\,\Pi_a(a) \;\;(= 6.7814\,\Theta(a)).$$
  相较 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 的 $3.9104\,\Pi_a(a)$（即 $7.8208\,\Theta(a)$）相对收紧约 $13.29\%$（论文导言写作 $13.25\%$），为 1966 年 Bombieri–Davenport ($4$) 以来二元哥猜上界最大幅度改进。

## 4. 关键方法机制与本仓工具库衔接

- **五线性 Kloosterman 形式与谱大筛优化（Theorem 1.8 & §§8–10）**：在色散法后得到形如 $\sum b_{n,r,s}\sum g(c,d,n,r,s)\,e(an\overline{rd}/(sc))$ 的五线性 Kloosterman 分数和，经由优化例外特征值对 Hecke 系数因子分解（§9.3）与对 $|a|$ 的精细追踪（式 1.9 中 $(an'')^\theta$ 仅挂在主项），同时改进了 Drappeau–Pratt–Radziwiłł 与 Assing–Blomer–Li 的谱大筛界，并与作者 2022/2025 改良线性筛结合导入双素数问题。
- **与本仓模块的衔接**：本仓 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 形式化了素模离散双线性色散突破 $X^{1/2}$ 至 $X^{4/7}$ 的初等核，[`DIHybridLargeSieveKit`](../../../lean/GoldbachCircleToolkit/DIHybridLargeSieveKit.lean) 与 [`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md) 梳理了 DI 混合大筛与 Kuznetsov 通道，[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 与 [`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean) 对应上界筛法与因子分解接口；另见 `ATTRIBUTION.md` 第 8 条（$C_1 = 6.7814$）。

## 5. 已知勘误、边界局限与排雷警示

1. **严禁混淆 $66/107$ 与 $153/256$ 两档水平**：二元哥猜应用 $a = N$ 落在 $|a| < x^{1+\varepsilon}$ 范围，实际使用的是 $\boldsymbol{\vartheta}_1 = 153/256 \approx 0.597656$（略低于 Maynard 的 $3/5$，但仍大幅超越 BFI 的 $4/7$ 与 BV 的 $1/2$），而非仅适用于小剩余类 $|a| < x^\varepsilon$ 的 $66/107$。
2. **因子 2 归一化核对**：本文 $\Pi_a(a) = 2\mathfrak{S}_a a / (\log a)^2$ 已含因子 $2$，故 $3.3907\,\Pi_a(a)$ 换算至 Wu (2004) 不含因子 $2$ 的 $\Theta(a)$ 口径为 $6.7814\,\Theta(a)$；此外论文导言写「相对 Wu 改进 $13.25\%$」，按表中 $3.9104 \to 3.3907$ 直接计算为 $(3.9104 - 3.3907)/3.9104 = 13.2902\%$（微小四舍五入差异）。
3. **上界筛法与奇偶屏障（`B04` / `B13`）**：本文只压缩 $G(a)$ 的**上界**常数（从 $3.9104$ 降至 $3.3907$），不能产生任何正下界 $G(a) \ge 1$；同时要求三可分解权（无法处理未分解大素模），阈值亦为非有效（`constants_effective: false`），且当前核查文本为未同行评审的 `arXiv:2309.08522v1`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（`arXiv:2309.08522v1` HTML Theorems 1.1–1.8 核查 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确有理数验算）
- **核查范围声明**：本次核查直接读取了 `arXiv:2309.08522v1` HTML 摘要与 §1 全部主定理 1.1–1.8 及历史对比表，并用精确有理算术验证了水平阶梯、Kim–Sarnak 代入公式与相对增益；**未逐行审计 §§3–10 及附录 A 的全部谱大筛与色散细节**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分 $|a| < x^\varepsilon$ 与 $|a| < x^{1+\varepsilon}$ 两组一致范围及三可分解权定义；
  - `log_and_boundary_terms`: `PASS` — $\Pi_a(a)$ 与 $\mathfrak{S}_a$ 定义含显式因子 $2$，与历史表口径一致；
  - `sign_and_parity`: `PASS` — 上界方向清晰，不越界宣称下界；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数与充分大阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件结果与 Selberg/Ramanujan–Petersson 条件结果（$\theta = 0 \implies 5/8$）清楚分离，脚注 4 明确点出 $|a| < x^{1+\varepsilon}$ 所需为 Ramanujan–Petersson 界；
  - `scaling_edge_cases`: `PASS` — 精确阶梯 $1/2 < 4/7 < 153/256 < 3/5 < 66/107 < 5/8$ 严格单调；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 `v1` 预印本，须持续跟踪正式发表版；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 以精确 `Fraction` 验算：代入 $\theta = 7/32$ 精确得 $(5 - 4\theta)/(8 - 6\theta) = 66/107$（超 $3/5$ 达 $9/535$，距 $5/8$ 差 $7/856$）、$(5 - \theta)/8 = 153/256$（超 $1/2$ 达 $25/256$），以及 $2 \times 3.3907 = 6.7814$、$(3.9104 - 3.3907)/3.9104 = 13.2902\%$。

## 7. L3 正文与源码获取指引

- arXiv 主页：`https://arxiv.org/abs/2309.08522`（PDF: `https://arxiv.org/pdf/2309.08522.pdf`，LaTeX 源码: `https://arxiv.org/e-print/2309.08522`）
- 关联基线文献：[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) · [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) · [`maynard-2025-primes-large-moduli-iii`](./maynard-2025-primes-large-moduli-iii.md)
- **版权红线说明**：arXiv 开放获取预印本；本仓严格遵守非营利公益学术边界与 MIT/Apache-2.0 兼容原则，绝不镜像原文 PDF/TeX，仅保存官方索引与独立中文核查摘要。
