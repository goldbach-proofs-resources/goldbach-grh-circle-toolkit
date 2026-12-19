# Autour du théorème de Bombieri-Vinogradov (`fouvry-1984-bombieri-vinogradov`)

## 1. 元信息与适用定位

- **规范 ID**：`fouvry-1984-bombieri-vinogradov`
- **轨道 / 类型**：`classic` / `journal_paper`（法文经典里程碑长文）
- **作者与出处**：Étienne Fouvry，*Acta Mathematica* 152 (1984), 219–244（`DOI: 10.1007/bf02392198` · `OpenAlex: W2317319582`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（将固定非零剩余类 $a \neq 0$ 的 Bombieri–Vinogradov 分布水平推过 $1/2$、无条件证出 $P^+(p-1) > x^{0.6687}$（越过 $2/3$ 门槛）并携手 Adleman–Heath-Brown 拿下费马大定理第一情形无穷多素数的历史丰碑；面向二元哥猜须严守红线——全部超 $1/2$ 色散估计要求固定 $a \neq 0$，在哥猜增长移位 $a = N$ 处撞 `B13` 退化）
- **核心假设**：无条件（`unconditional`）；因小模区间沿用 Siegel–Walfisz 定理，隐含常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B13-kloosterman-fractions-and-level-gt-half` · `KloostermanDispersionKit`、`WeilDispersionKit`、`DWellFactorizationKit`

## 2. 核心问题与一页导读

1983 年 Fouvry 与 Iwaniec 在 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) 中联用 Linnik 色散法、Iwaniec (1980) 良因子化筛权与 Deshouillers–Iwaniec (1982) 克鲁斯特曼和谱估计，历史上首次无条件把固定非零剩余类 $a \neq 0$ 中素数等差数列的平均分布水平推过 Bombieri–Vinogradov 的 $Q = x^{1/2}$ 平方根壁垒。紧随其后，Étienne Fouvry 于 1984 年在 *Acta Mathematica* 发表了这篇 26 页的里程碑法文论文，把这一超 $1/2$ 分布理论大幅深化并交付了一个轰动整个数论界的丢番图应用：

在 Brun–Titchmarsh 上界平均与超 $1/2$ 素数等差数列估计的合力之下，Fouvry 证明了对充分大的 $x$，存在正比例（$\gg x / \log x$）的素数 $p \le x$ 满足 $p - 1$ 的最大素因子满足
$$P^+(p - 1) > x^{0.6687} > x^{2/3}!$$
因为 Adleman 与 Heath-Brown (1985) 恰巧证明了只要指数严格跨过 $2/3$，Sophie Germain–Krasner 判别法即可推出**费马大定理第一情形（FLT1：$x^p + y^p = z^p$ 在 $p \nmid xyz$ 时无非平凡整数解）对无穷多个素数 $p$ 成立**，Fouvry 1984 以 $+61/30000 \approx +0.00203$ 的决定性余量越过 $2/3$，从而成就了费马大定理被彻底解决之前最辉煌的解析数论突破之一！

## 3. 核心定理、边界与定量结果

- **固定非零剩余类 $a \neq 0$ 的超 $1/2$ 分布水平定理（*Théorème* 主框架）**：对固定非零整数 $a \neq 0$、双线性/可分解模权重或加权平均，借助 Linnik 色散法与 [`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) 的 Kloosterman 和谱均值界，将素数在等差数列 $p \equiv a \pmod q$ 中的 Bombieri–Vinogradov 误差控制与平均 Brun–Titchmarsh 上界无条件推过 $Q = x^{1/2}$（代表性超 $1/2$ 基准如 $17/32 = 0.53125 > 1/2$，后续经 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 推进至良因子化 $4/7 - \varepsilon \approx 0.5714$）。
- **移位素数最大素因子突破 $2/3$ 定理（*Corollaire* 核心突破）**：无条件存在绝对常数 $c > 0$，使对一切充分大 $x$ 成立
  $$\#\bigl\{p \le x : P^+(p - 1) > x^{0.6687}\bigr\} \ge c\,\frac{x}{\log x}.$$
  与此前 Goldfeld (1969, $1/2 + \delta$) 及 Motohashi / Hooley 仅靠 Bombieri–Vinogradov + 标准 Brun–Titchmarsh 只能触及 $< 2/3$ 形成鲜明对比，本文精确越过 Adleman–Heath-Brown 门槛 $2/3$：
  $$\frac{6687}{10000} - \frac{2}{3} = \frac{61}{30000} \approx +0.002033 > 0.$$
- **Chebyshev–Hooley 对数恒等式引擎**：把 $P^+(p - 1)$ 下界化归为等差数列 $\pi(x; q, 1)$ 上界的核心恒等式为
  $$\sum_{3 \le p \le x} \log(p - 1) = \sum_{q^k \le x} \pi(x; q^k, 1)\log q.$$
  当右侧把 $q \le x^{1/2}$ 用 Bombieri–Vinogradov 精确替换主项、再把 $q \in (x^{1/2}, x^{\theta_0}]$ 的平均 $\pi(x; q, 1)$ 用超 $1/2$ 的 Fouvry–Iwaniec / Deshouillers–Iwaniec 锐利 Brun–Titchmarsh 平均界压低后，剩余的总对数质量必然由 $q > x^{0.6687}$ 的大素因子承担！

## 4. 关键方法机制与本仓工具库衔接

1. **色散法 + Kloosterman 谱估计 + 线性筛的三位一体**：
   - 将 $a \neq 0$ 固定的双线性素数卷积误差项用 Cauchy–Schwarz 展开（Linnik 色散法），使同余条件 $mn \equiv a \pmod q$ 转化为对变量 $n$ 的 Poisson 求和，进而产生形如 $\sum \gamma_c S(a \bar{m}_1, h; c)$ 的不完整/完整 Kloosterman 和多变量平均；
   - 调用 [`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) 基于 Kuznetsov 迹公式与 Maass 尖点形式特征值下界的 Kloosterman 谱和估计，获得超越 Weil 逐点界（[`weil-1948-exponential-sums`](./weil-1948-exponential-sums.md)）的额外抵消，击穿 $x^{1/2}$ 屏障；
   - 与 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) 互为姊妹，直接铺就了 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)（$\theta = 4/7 - \varepsilon$）乃至当代 [`maynard-2025-primes-large-moduli-i`](./maynard-2025-primes-large-moduli-i.md)（$\theta = 3/5 - \varepsilon$）的整个超 $1/2$ 谱系。
2. **与本仓 Lean 4 模块和障碍账本的衔接**：
   - `KloostermanDispersionKit` 与 `WeilDispersionKit` 形式化了色散法与 Kloosterman/Weil 和代数消去骨架；
   - `DWellFactorizationKit` 形式化了超 $1/2$ 线性筛必需的良因子化贪心拆分；
   - `B13-kloosterman-fractions-and-level-gt-half` 专门标定了本谱系方法在二元哥猜上的根本适用界限。

## 5. 已知勘误、边界局限与排雷警示

- **【二元哥猜致命红线 `B13`】固定剩余类 $a \neq 0$ 不可替换为增长移位 $a = N$**：本文及全部 Fouvry–Iwaniec / BFI / Maynard 超 $1/2$ 色散估计均**严格要求剩余类 $a \neq 0$ 固定**（例如 $p - 1$ 对应 $a = 1$），隐含常数依赖 $|a|$ 且 Kloosterman 分数 $a \bar{m} / c$ 的频率结构要求 $|a|$ 远小于色散尺度；在二元哥德巴赫问题中，$p_1 + p_2 = 2N$ 要求 $p_1 \equiv 2N \pmod q$，剩余类 $a = 2N$ 随主尺度同步增长，直接导致色散谱界塌缩（`B13-kloosterman-fractions-and-level-gt-half`），严禁将本文超 $1/2$ 定理错误移植至强哥猜。
- **后续历史刷新**：在本文（1984）与 Fouvry (1985) 之后，[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 将良因子化素数分布推进至 $4/7 - \varepsilon$，Baker–Harman (1996) 将 $P^+(p-1)$ 指数进一步推高至 $0.677$，而费马大定理本身亦已由 Wiles (1995) 经模块化定理完全证明。
- **非有效常数**：与所有无条件 Bombieri–Vinogradov 衍生定理一样，小模主项沿用 Siegel–Walfisz（[`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)）导致隐含常数非有效（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1007/bf02392198` · `OpenAlex: W2317319582` + [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) / [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 交叉复核 + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §8 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/Springer 实时核验书目元信息（`W2317319582`，被引 81 次）、与 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) 及 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 指数阶梯的交叉核对，以及纯标准库 Python 对精确有理指数链、$p \le 10{,}000$ 全部素数 $P^+(p-1)$ 分布及 Chebyshev–Hooley 恒等式的独立复算；未对 1984 年法文原 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 9 & 10]`）**：
  - **精确有理指数阶梯断言**：严格验证 `Fraction(1, 2) < Fraction(17, 32) < Fraction(4, 7) < Fraction(2, 3) < Fraction(6687, 10000)`，并精确算得 Fouvry 越过 Adleman–Heath-Brown 门槛 $2/3$ 的净余量为 `Fraction(61, 30000)`（$+0.002033\dots$）；
  - **$P^+(p - 1)$ 有限尺度全量实测**（全部 `1,229` 个素数 $p \le 10{,}000$）：满足 $P^+(p - 1) > p^{2/3}$ 的素数共有 `383 / 1229 = 0.3116`，满足 $P^+(p - 1) > p^{0.6687}$ 的素数共有 `379 / 1229 = 0.3084`（因 $2 \mid (p-1)$ 排除余因子 $k = 1$，有限尺度占比约 `0.31`，略低于渐近 $\log(3/2) \approx 0.4055$，证实稳健正密度）；
  - **Chebyshev–Hooley 恒等式精确验证**：在全部素数 $3 \le p \le 5{,}000$ 上精确复核 $\sum_{3 \le p \le 5000} \log(p - 1) = \sum_{q^k \le 5000} \pi(5000; q^k, 1)\log q$，实测误差仅 `4.5e-12`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 全部超 $1/2$ 结论严格依赖固定剩余类 $a \neq 0$（对增长 $a = N$ 不一致，撞 `B13`）；
  - `log_and_boundary_terms`: `PASS` — Chebyshev–Hooley 素数幂恒等式与 $q > x^{0.6687}$ 截断精确无误；
  - `sign_and_parity`: `PASS` — 指数比较与 $2 \mid (p-1)$ 奇偶效应核验准确；
  - `effectiveness_clarity`: `CAVEAT` — 小模沿用 Siegel–Walfisz 导致隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件色散与自守谱估计，无循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 严格要求 $a \neq 0$ 固定及良因子化/光滑模权重结构；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §8 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（Springer / *Acta Mathematica*）：`https://doi.org/10.1007/bf02392198`
- OpenAlex 书目记录：`https://openalex.org/W2317319582`
- 关联姊妹篇与后续谱系：[`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) · [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) · [`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) · [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) · [`maynard-2025-primes-large-moduli-i`](./maynard-2025-primes-large-moduli-i.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
