# The Polynomial $X^2 + Y^4$ Captures Its Primes (`friedlander-iwaniec-1998-x2-plus-y4`)

## 1. 元信息与适用定位

- **规范 ID**：`friedlander-iwaniec-1998-x2-plus-y4`（L1 索引：[`friedlander-iwaniec-1998-x2-plus-y4.json`](../index.d/friedlander-iwaniec-1998-x2-plus-y4.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（96 页破奇偶壁垒史诗级长文）
- **作者与出处**：John Friedlander, Henryk Iwaniec，*Annals of Mathematics* (2) 148 (1998), no. 3, 945–1040（`DOI: 10.2307/121034` · `OpenAlex: W2431007515`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（二十世纪攻克 Selberg 奇偶壁垒最具标志性的成就，首次在密度为零（$X^{3/4}$）的多项式序列上建立精确素数渐近公式；面向二元哥猜须清醒认识其破奇偶依赖 $\mathbb{Z}[i]$ 乘法范数分解与 Jacobi 自旋符号双振荡，而该机制在二元哥猜 `B05`/`B07`/`B14` 中并不存在）
- **核心假设**：无条件（`unconditional`）；相对误差 $O(\log\log X / \log X)$ 且隐含常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B05-pan-double-moebius-region-Q`、`B07-third-variable-double-type2`、`B14-frey-curves-redei-theta3-walsh` · `QuadraticNormPrimeKit`、`QuarticFiberKit`、`BilinearDNNDualKit`

## 2. 核心问题与一页导读

Fermat 二平方和定理与 Dirichlet/Hecke 素数定理早已告诉我们 $X^2 + Y^2$ 能表出全部 $p \equiv 1 \pmod 4$ 的素数（个数 $\asymp X / \log X$）；而在另一极端，单变量二次多项式 $X^2 + 1$（元素密度 $X^{1/2}$）受 Selberg 奇偶壁垒（[`selberg-1950-general-sieve-parity`](./selberg-1950-general-sieve-parity.md)）死死封锁，历经 [`iwaniec-1978-almost-primes-quadratic`](./iwaniec-1978-almost-primes-quadratic.md) 的 $P_2$ 后至今无人能证其含无穷多素数。长久以来，解析数论界甚至无法对**任何一个自然密度为零的多项式序列**（表出值总数 $o(X)$）证明其包含无穷多素数！

1998 年，John Friedlander 与 Henryk Iwaniec 在 *Annals of Mathematics* 发表了这篇震动数学界的 96 页巨著，证明稀疏度仅为 $X^{3/4}$ 的二元多项式 $X^2 + Y^4$ 不仅捕获无穷多素数，而且满足精确渐近公式！其核心突破在于将全新的**渐近筛（asymptotic sieve）**（完整理论载于二人合著专著 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)）与高斯整数环 $\mathbb{Z}[i]$ 中**自旋符号（spin symbol）的双线性 Type-II 相消**相结合，硬生生在稀疏序列上击穿了统治筛法半个世纪的奇偶性壁垒！

## 3. 核心定理、边界与定量结果

- **主定理（$X^2 + Y^4$ 素数渐近公式）**：对一切充分大 $X$，无条件成立
  $$\sum_{\substack{a \ge 1,\; b \ge 1 \\ a^2 + b^4 \le X}} \Lambda(a^2 + b^4) = \frac{4}{\pi}\,\kappa\,X^{3/4}\left(1 + O\!\left(\frac{\log\log X}{\log X}\right)\right),$$
  其中几何面积常数 $\kappa$ 与算术奇异乘积 $\frac{4}{\pi}$ 分别由精确闭式给出：
  $$\kappa = \int_0^1 (1 - t^4)^{1/2}\,dt = \frac{\Gamma(1/4)^2}{6\sqrt{2\pi}} \approx 0.874019184764, \qquad \frac{4}{\pi} = \frac{1}{L(1, \chi_4)} = \prod_{p \ge 3}\left(1 - \frac{\chi_4(p)}{p}\right) \approx 1.273239544735.$$
- **无权重素数计数推论**：由分部求和立得形如 $p = a^2 + b^4 \le X$（$a, b \ge 1$；每个 $p \equiv 1 \pmod 4$ 的表示唯一）的素数个数满足
  $$\#\bigl\{(a, b) \in \mathbb{Z}_{\ge 1}^2 : a^2 + b^4 \le X \text{ 为素数}\bigr\} \sim \frac{4}{\pi}\,\kappa\,\frac{X^{3/4}}{\log X} \approx 1.112836\,\frac{X^{3/4}}{\log X}.$$
- **算术局部密度来源（纸笔精确推导）**：对奇素数 $p \equiv 3 \pmod 4$，同余方程 $a^2 + b^4 \equiv 0 \pmod p$ 仅有 $(0, 0)$ 一解，故互素概率相对一般整数放大 $(1 - 1/p^2)/(1 - 1/p) = 1 + 1/p$；对 $p \equiv 1 \pmod 4$ 恰有 $2p - 1$ 解，互素概率相对一般整数缩小 $(1 - 1/p)^2/(1 - 1/p) = 1 - 1/p$；二者跨全体奇素数连乘恰精确等于 $\prod_{p \ge 3}(1 - \chi_4(p)/p) = 1/L(1, \chi_4) = 4/\pi$！

## 4. 关键方法机制与本仓工具库衔接

1. **渐近筛 + $\mathbb{Z}[i]$ 自旋符号双线性相消**：
   - **Friedlander–Iwaniec 渐近筛**：与只能给出上/下界的经典线性筛不同，渐近筛在序列 $a_n$ 同时具备（i）充分宽的 Type-I 同余分布水平，与（ii）带莫比乌斯或一般系数的 **Type-II 双线性相消估计** $\sum_{m, n} \alpha_m \beta_n a_{mn}$ 时，直接打破奇偶壁垒并输出 $\sum a_n \Lambda(n)$ 的精确渐近主项；
   - **高斯整数分解与自旋符号**：利用 $a^2 + b^4 = (a + i b^2)(a - i b^2)$ 将 $a_n$ 视作高斯整数范数上受限于「虚部为平方数」的指示函数；展开双线性卷积 $\mathfrak{w}\mathfrak{z}$ 后，借助二次互反律把「$\operatorname{Im}(\mathfrak{w}\mathfrak{z}) = \square$」探测为带有 **Jacobi 自旋符号** $[\mathfrak{w}, \bar{\mathfrak{w}}] = \left(\frac{\operatorname{Re}\mathfrak{w}}{\operatorname{Im}\mathfrak{w}}\right)$ 的双线性特征和；
   - **双振荡（double oscillation）**：自旋符号对两个独立变量 $\mathfrak{w}$ 与 $\mathfrak{z}$ 同时剧烈振荡，经 Cauchy–Schwarz 与二次特征大筛法（Heath-Brown / Friedlander–Iwaniec 变体）榨出超越奇偶墙的真实幂次节省！
2. **与本仓 Lean 4 工具库和二元哥猜障碍的衔接**：
   - `QuadraticNormPrimeKit`、`QuarticFiberKit` 与 `BilinearDNNDualKit` 分别承载二次范数素数结构、四次纤维计数与双线性对偶骨架；
   - 本文作为「成功破奇偶」的正向黄金参照，恰好与本仓障碍账本中的 `B01`、`B05`、`B07`、`B14` 形成决定性的反差对照。

## 5. 已知勘误、边界局限与排雷警示

- **【二元哥猜核心警示（`B05` / `B07` / `B14`）】为何渐近筛不能直接攻克强哥猜？**：在二元哥猜 $N = p_1 + p_2$ 中，将 $a_n = \Lambda(N - n)$ 或潘承洞双 Möbius 展开送入渐近筛时，双大因子区域 $Q$（`B05-pan-double-moebius-region-Q`）恰对应欠缺的 Type-II 双线性相消；与 $X^2 + Y^4$ 拥有 $\mathbb{Z}[i]$ 乘法范数结构不同，加法移位 $N - p$ 既无全局数域范数分解，又在尝试借二次互反/Frey 根数制造符号振荡时遭遇 $a$ 与 $N - a$ 间的精确对消（`B14-frey-curves-redei-theta3-walsh`）。因此本文不能直接移植至强哥猜。
- **仍未触及单变量 $X^2 + 1$**：虽然本文与后续 Heath-Brown (2001) 的 $X^3 + 2Y^3$（密度 $X^{2/3}$）及 Maynard (2020) 的缺位三元范数型共同构成稀疏多项式素数皇冠，但全部依赖多变量带来的双线性自由度，单变量 $n^2 + 1$ 仍止步于 [`iwaniec-1978-almost-primes-quadratic`](./iwaniec-1978-almost-primes-quadratic.md) 的 $P_2$。
- **缓慢的对数误差阶与非有效常数**：主定理余项仅省 $O(\log\log X / \log X)$ 且常数非有效（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.2307/121034` · `OpenAlex: W2431007515` + 与 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) 交叉校对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §8 独立积分与 $X = 10^5$ 全量枚举）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W2431007515`，被引 186 次）、对局部欧拉乘积 $\prod_{p\ge 3}(1-\chi_4(p)/p) = 4/\pi$ 的独立纸笔推导，以及纯标准库 Python 对光滑换元辛普森求积 $\kappa$ 与 $a^2 + b^4 \le 10^5$ 全部格点的全量素性及 $\Omega$-奇偶统计；未对 96 页付费原 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 8]`）**：
  - **常数 $\kappa$ 与 $\frac{4}{\pi}\kappa$ 机器精度核验**：经光滑换元 $t = 1 - u^2$ 消除 $t = 1$ 处导数奇性，1000 区间复合辛普森求积得 $\kappa = 0.874019184764$，与闭式 $\frac{\Gamma(1/4)^2}{6\sqrt{2\pi}}$ 误差仅 `2.2e-16`（1 ULP 机器精度！）；验证奇素数局部乘积收向 $4/\pi$，精确算得主常数 $\frac{4}{\pi}\kappa = 1.112836$；
  - **$a^2 + b^4 \le 10^5$ 全量枚举实测**：共枚举 `4,741` 个正整数对 $(a, b)$（占 $\kappa X^{3/4}$ 的 `0.9646`）；精确测得 $\sum_{a^2+b^4 \le 10^5} \Lambda(a^2+b^4) = 6{,}152.8$，与 Friedlander–Iwaniec 主项 $\frac{4}{\pi}\kappa X^{3/4} = 6{,}257.9$ 之比高达 **`0.9832`**！精确素数个数为 `615`（相对主项 $\frac{4}{\pi}\kappa X^{3/4}/\log X = 543.6$ 比值为 `1.1314`，符合有限尺度 $\operatorname{li}$ 修正）；
  - **$\Omega$-奇偶平衡实测**：在全部 `4,741` 个序列值中，奇数个素因子（$\Omega$ 为奇）占比精确为 **`0.5111`**，直证该序列在奇偶性上高度均衡（约 50/50），直观解释为何纯筛法必撞奇偶墙、非借自旋双线性相消不可破局。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $a, b \ge 1$ 计数范围与精确渐近主项定义严谨一致；
  - `log_and_boundary_terms`: `PASS` — 几何常数 $\kappa$、算术常数 $4/\pi$ 与 $O(\log\log X/\log X)$ 误差阶无误；
  - `sign_and_parity`: `PASS` — 以渐近筛 + 自旋符号真正突破奇偶壁垒，且序列 $\Omega$-奇偶平衡经实测验证；
  - `effectiveness_clarity`: `CAVEAT` — 相对误差项隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，无循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 破奇偶机制严格依赖二元范数分解 $X^2 + Y^4$，不可退化至单变量 $X^2 + 1$ 或二元哥猜；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 8]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（*Annals of Mathematics* / JSTOR）：`https://doi.org/10.2307/121034`
- OpenAlex 书目记录：`https://openalex.org/W2431007515`
- 关联筛法与破奇偶谱系：[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) · [`iwaniec-1978-almost-primes-quadratic`](./iwaniec-1978-almost-primes-quadratic.md) · [`selberg-1950-general-sieve-parity`](./selberg-1950-general-sieve-parity.md) · [`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md)
- 版权提示：1998 年 *Annals of Mathematics* 版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
