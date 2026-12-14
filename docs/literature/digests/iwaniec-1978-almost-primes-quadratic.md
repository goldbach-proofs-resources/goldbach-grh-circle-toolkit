# Almost-primes represented by quadratic polynomials (`iwaniec-1978-almost-primes-quadratic`)

## 1. 元信息与适用定位

- **规范 ID**：`iwaniec-1978-almost-primes-quadratic`（L1 索引：[`iwaniec-1978-almost-primes-quadratic.json`](../index.d/iwaniec-1978-almost-primes-quadratic.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（筛法双线性余项实战破局的传世名篇）
- **作者与出处**：Henryk Iwaniec，*Inventiones Mathematicae* 47 (1978), no. 2, 171–188（`DOI: 10.1007/bf01578070` · `OpenAlex: W2109655006`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次无条件证明 $n^2 + 1 = P_2$ 对无穷多个整数 $n$ 成立，将单变量二次多项式筛法从 Richert 1969 的 $P_3$ 历史性推进至 $P_2$；须牢记奇偶壁垒仍封锁 $P_2 \to P_1$（`B01`/`B04`），且固定二次根参数化不能直接移植到增长移位二元哥猜（`B13`））
- **核心假设**：无条件（`unconditional`）；双线性剖分与加权筛常数非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B04-eh-parity-shrink`、`B13-kloosterman-fractions-and-level-gt-half` · `DWellFactorizationKit`、`KloostermanDispersionKit`、`PolynomialSquareCongruenceKit`

## 2. 核心问题与一页导读

Landau 第四问题（是否存在无穷多个形如 $n^2 + 1$ 的素数）是数论史上最著名也最顽固的未决猜想之一。序列 $\mathcal{A} = \{n^2 + 1 : 1 \le n \le x\}$ 的元素规模高达 $x^2$，但逐模取余的平凡计数误差仅允许筛法水平到达 $D = x^{1-\varepsilon}$，即相对于元素尺度 $x^2$ 恰好卡在分布水平 $\theta = 1/2$。在 [`richert-1969-selberg-sieve-weights`](./richert-1969-selberg-sieve-weights.md) 中，Richert 用对数加权线性筛证明了 $\theta = 1/2$ 处临界门槛为 $2 + \frac{\log 4}{\log 3} \approx 3.2619 \in (3, 4)$，从而得到 $n^2 + 1 = P_3$——但距 $P_2$（素数或两素数之积）仅一步之遥却似乎无可逾越！

1978 年，Henryk Iwaniec 在这篇 18 页的杰作中首次将**线性筛余项的双线性良因子化形式**（两年后在其 [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) 中完整公理化）投入实战：把余项 $\sum_{d < D} \lambda_d r(\mathcal{A}, d)$ 拆写为双线性结构 $\sum_{m < M} \sum_{n < N} \alpha_m \beta_n r(\mathcal{A}, mn)$，随后利用二次同余 $\nu^2 + 1 \equiv 0 \pmod d$ 的根与高斯二元二次型 $d = r^2 + s^2$ 之间的精确参数化，把双线性余项化为不完全/完整 Kloosterman 指数和并调用 Weil 界获得额外抵消，一举将 $n^2 + 1$ 的有效分布水平冲破平方根壁垒 $D = x$ 推进至 $D = x^{1 + 1/15 - \varepsilon}$（相对 $x^2$ 达 $\theta = 8/15 > 1/2$），彻底拿下 $n^2 + 1 = P_2$！近半个世纪过去，这依然是 Landau 第四问题迄今最强的无条件殆素数定理。

## 3. 核心定理、边界与定量结果

- **二次多项式 $P_2$ 定理（主定理）**：设 $f(n) = a n^2 + b n + c \in \mathbb{Z}[n]$ 为不可约二次多项式，满足 $a > 0$、$c$ 为奇数且 $2 \nmid (a + b)$ 或等价地 $f(n)$ 无固定素因子（特别地包括 $f(n) = n^2 + 1$）。则存在绝对常数 $c_f > 0$，使对一切充分大 $x$ 成立
  $$\#\bigl\{n \le x : f(n) = P_2\bigr\} \ge c_f \frac{x}{\log x},$$
  其中 $P_2$ 表示至多含两个素因子（计重数，即 $\Omega(f(n)) \le 2$）的正整数。
- **突破 $\theta = 1/2$ 的双线性分布水平**：通过将线性筛余项拆解为良因子化双线性盒并结合二次根的 Kloosterman 抵消，将有效筛分水平从平凡界 $D = x^{1-\varepsilon}$（$\theta = 1/2$）推进至 $D = x^{1 + 1/15 - \varepsilon}$（相对 $x^2$ 的有效水平 $\theta = \frac{1 + 1/15}{2} = \frac{8}{15} \approx 0.5333 > \frac{1}{2}$），配合优化后的加权线性筛严格跨过 $P_2$ 门槛。
- **局部同余结构（以 $n^2 + 1$ 为例）**：对任意整数 $n$，恒有 $4 \nmid (n^2 + 1)$，且一切整除 $n^2 + 1$ 的奇素数必满足 $p \equiv 1 \pmod 4$（无任何 $p \equiv 3 \pmod 4$ 的素因子）；这一强局部滤除使 $n^2 + 1$ 的素数与 $P_2$ 密度显著高于同规模随机整数（Hardy–Littlewood 常数 $C_{\mathrm{HL}}/2 \approx 0.6864$）。

## 4. 关键方法机制与本仓工具库衔接

1. **双线性余项 + 二次根参数化 + Weil/Kloosterman 相消**：
   - 借助 Rosser–Iwaniec 线性筛的双线性余项分解（[`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md)），对任意分解 $D = MN$ 将余项重写为 $\sum_{m < M}\sum_{n < N} \alpha_m \beta_n r(\mathcal{A}, mn)$；
   - 通过 Poisson 求和把 $r(\mathcal{A}, d)$ 展开为对同余根 $\nu^2 + 1 \equiv 0 \pmod d$ 的指数和 $\sum_{h} e(h\nu/d)$；
   - 利用 Gauss 关于 $\nu^2 \equiv -1 \pmod d$ 对应 $d = r^2 + s^2$ 与有理分数 $\nu/d \approx \bar{r}/s$ 的互反关系，把二次根指数和转化为标准 Kloosterman 分式结构，借 Cauchy–Schwarz 与 Weil 界（[`weil-1948-exponential-sums`](./weil-1948-exponential-sums.md)）在 $D = x^{1 + 1/15 - \varepsilon}$ 榨出非平凡抵消。
2. **与本仓 Lean 4 工具库和经典谱系的衔接**：
   - `DWellFactorizationKit` 形式化了 Iwaniec 双线性线性筛核心的良因子化贪心拆分；
   - `PolynomialSquareCongruenceKit` 与 `KloostermanDispersionKit` 分别对接多项式二次同余根结构与 Kloosterman 色散骨架；
   - 本文开启的超 $1/2$ 双线性余项思想直接催生了 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md)、[`fouvry-1984-bombieri-vinogradov`](./fouvry-1984-bombieri-vinogradov.md) 与 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)，并与同作者破奇偶杰作 [`friedlander-iwaniec-1998-x2-plus-y4`](./friedlander-iwaniec-1998-x2-plus-y4.md) 形成鲜明对照。

## 5. 已知勘误、边界局限与排雷警示

- **【奇偶壁垒不可逾越（`B01` / `B04`）】**：即便将 $n^2 + 1$ 的分布水平进一步推高（例如假设至完整 $D = x^{2-\varepsilon}$，即 $\theta \to 1$），纯加权线性筛仍受 Selberg 奇偶壁垒（[`selberg-1950-general-sieve-parity`](./selberg-1950-general-sieve-parity.md)）封锁而永远停留在 $P_2$，无法证出无穷多素数 $n^2 + 1$；破除奇偶必须引入额外双线性自旋/非筛法抵消（参见 [`friedlander-iwaniec-1998-x2-plus-y4`](./friedlander-iwaniec-1998-x2-plus-y4.md)）。
- **【二元哥猜结构差异（`B13`）】**：$n^2 + 1$ 的超 $1/2$ 水平依赖固定二次型判别式的根参数化，与二元哥猜中随模增长的移位 $2N$ 存在本质鸿沟（`B13-kloosterman-fractions-and-level-gt-half`），不可机械套用。
- **非显式常数与固定素因子前提**：一般二次多项式 $a n^2 + b n + c$ 必须检验局部可解性（无固定素因子），且文中下界常数 $c_f$ 非显式（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.1007/bf01578070` · `OpenAlex: W2109655006` + 与 [`richert-1969-selberg-sieve-weights`](./richert-1969-selberg-sieve-weights.md) / [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) 交叉校对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §4 独立全量分解实测）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W2109655006`，被引 153 次）、与 Friedlander–Iwaniec *Opera de Cribro* 及 [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) 方法链的交叉核对，以及纯标准库 Python 对全部 $1 \le n \le 5{,}000$ 的 $n^2 + 1$ 精确素因子分解与局部同余检验；未对 1978 年 Springer 原 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 4]`）**：
  - **局部同余铁律全量零例外验证**：对全部 $5{,}000$ 个值 $n^2 + 1$（$1 \le n \le 5{,}000$，最大至 $25{,}000{,}001$）执行 100% 精确素因子分解，确认**零个** $p \equiv 3 \pmod 4$ 的素因子出现，且**零个**值被 $4$ 整除；
  - **$P_1$ 与 $P_2$ 精确计数**：测得素数个数 `#P_1 = 472`（即 `0.804 * x/log x`，与 Hardy–Littlewood 渐近密度 $C_{\mathrm{HL}}/2 = 0.685$ 吻合，有限尺度略高因 $\operatorname{li}$ 修正）；精确半素数 `#(Omega=2) = 1,487`（其中仅偶数 $n$ 对应的奇数半素数就有 `986` 个）；总计 `#P_2 = 1,959`（达 `3.337 * x/log x`，超过素数个数的 4 倍）；
  - **门槛跃迁核对**：精确核验 Richert $\theta = 1/2$ 临界值 $2 + \log 4 / \log 3 = 3.2619 > 3$（困于 $P_3$），而 Iwaniec 双线性超额 $1/15$ 给出相对 $x^2$ 的水平 `Fraction(8, 15) > Fraction(1, 2)`，成功跨越 $P_2$ 边界。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 不可约二次多项式无固定素因子前提清晰完备；
  - `log_and_boundary_terms`: `PASS` — $x / \log x$ 主阶与 $D = x^{1+1/15-\varepsilon}$ 水平换算准确无误；
  - `sign_and_parity`: `CAVEAT` — 加权线性筛仍受 Selberg 奇偶壁垒制约，只能停在 $P_2$ 而非 $P_1$（`B01`/`B04`）；
  - `effectiveness_clarity`: `CAVEAT` — 原文下界常数与剖分余项均为非显式渐近常数；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件双线性筛 + Weil 指数和估计，无循环假设；
  - `scaling_edge_cases`: `CAVEAT` — 依赖固定二次多项式判别式根结构，不可移植至增长移位二元哥猜（`B13`）；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 4]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（Springer *Inventiones Mathematicae*）：`https://doi.org/10.1007/bf01578070`
- OpenAlex 书目记录：`https://openalex.org/W2109655006`
- 关联筛法与破奇偶谱系：[`richert-1969-selberg-sieve-weights`](./richert-1969-selberg-sieve-weights.md) · [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) · [`friedlander-iwaniec-1998-x2-plus-y4`](./friedlander-iwaniec-1998-x2-plus-y4.md) · [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) · [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md)
- 版权提示：1978 年 *Inventiones Mathematicae* 版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
