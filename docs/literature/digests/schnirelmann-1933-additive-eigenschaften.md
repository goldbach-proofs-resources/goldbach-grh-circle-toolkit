# Über additive Eigenschaften von Zahlen (`schnirelmann-1933-additive-eigenschaften`)

## 1. 元信息与适用定位

- **规范 ID**：`schnirelmann-1933-additive-eigenschaften`
- **轨道 / 类型**：`classic` / `journal_paper`（德文）
- **作者与出处**：Lev Schnirelmann，*Mathematische Annalen* 107(1) (1933), 649–690（`DOI: 10.1007/bf01448914` · `Zbl 59.0198.01` · `EuDML 159613`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（加性数论与哥德巴赫问题历史上首个无条件全局定理；密度机制严谨可靠，但原文常数 $S$ 极大且非显式，定量上已被 [`ramare-1995-snirelman-constant`](./ramare-1995-snirelman-constant.md)、[`tao-2014-five-primes`](./tao-2014-five-primes.md) 与 [`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md) 全面超越）
- **核心假设**：完全无条件（`unconditional`），原论文未给实用显式小常数（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json) · [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`GreedyHittingSet`](../../../lean/GoldbachCircleToolkit/GreedyHittingSet.lean)

## 2. 核心问题与一页导读

在 1930 年以前，哥德巴赫问题仅在 GRH 下由 Hardy–Littlewood (1923) 推进至大奇数三素数和，无条件方向甚至不知每个整数是否能表为**有界个数**的素数之和。Schnirelmann（1930 年俄文快报、1933 年 *Math. Ann.* 完整德文论文）创造性地将**筛法上界**与**集合加性密度**嫁接起来：他定义集合 $A \subseteq \mathbb{N}_{\ge 0}$ 的施尼勒尔曼密度 $\sigma(A) = \inf_{n \ge 1} A(n)/n$，证明了非负和集密度增长律 $\sigma(A+B) \ge \sigma(A) + \sigma(B) - \sigma(A)\sigma(B)$（从而任何正密度含 $0$ 集合经过有限次自加必覆盖全部正整数），再借助 Brun 上界筛给出的 $r_2(n)$ 上界与 Cauchy–Schwarz 不等式，证明 $\mathcal{P} + \mathcal{P}$（添入 $0, 1$ 后）具有正施尼勒尔曼密度。由此首次无条件证明存在绝对常数 $S$，使得每个整数 $n \ge 2$ 都是至多 $S$ 个素数之和。

## 3. 可复用定理与引理清单

1. **施尼勒尔曼密度定义与和集不等式**：对含 $0$ 的非负整数集 $A, B \subseteq \mathbb{N}_{\ge 0}$，记 $A(n) = |A \cap \{1, \dots, n\}|$、$\sigma(A) = \inf_{n \ge 1} A(n)/n$，则
   $$\sigma(A + B) \ge \sigma(A) + \sigma(B) - \sigma(A)\sigma(B) \quad\Longleftrightarrow\quad 1 - \sigma(A+B) \le (1 - \sigma(A))(1 - \sigma(B)).$$
   （1942 年 H. B. Mann 证明了最优版本 $\sigma(A+B) \ge \min(1, \sigma(A)+\sigma(B))$。）
2. **抽屉覆盖引理（基定理基础）**：若 $0 \in A, B$ 且 $\sigma(A) + \sigma(B) \ge 1$，则 $A + B = \mathbb{N}_{\ge 0}$。由此推得若 $0 \in A$ 且 $\sigma(A) > 0$，则存在 $h \le 2\lceil \frac{\log 2}{-\log(1-\sigma(A))}\rceil$ 使 $hA = \mathbb{N}_{\ge 0}$（$A$ 是有限阶加性基）。
3. **Brun 筛 + Cauchy–Schwarz 正密度引擎**：记 $r_2(n) = \#\{(p, q) \in \mathcal{P}^2 : p + q = n\}$。利用 Chebyshev 下界 $\sum_{n \le N} r_2(n) \gg N^2 / (\log N)^2$ 与 Brun 筛上界
   $$r_2(n) \ll \frac{n}{(\log n)^2} \prod_{\substack{p \mid n \\ p > 2}}\left(1 + \frac{1}{p}\right),$$
   以及算术因子均方有界 $\frac{1}{N}\sum_{n \le N} \prod_{p \mid n, p>2}(1+1/p)^2 \to \prod_{p>2}(1 + \frac{2}{p^2} + \frac{1}{p^3}) \approx 1.52294$，Cauchy–Schwarz 立刻给出
   $$|\{n \le N : r_2(n) > 0\}| \ge \frac{\left(\sum_{n \le N} r_2(n)\right)^2}{\sum_{n \le N} r_2(n)^2} \gg N,$$
   故 $\mathcal{A} = \{0, 1\} \cup (\mathcal{P} + \mathcal{P})$ 满足 $\sigma(\mathcal{A}) > 0$，从而每个整数 $n \ge 2$ 均为至多 $S$ 个素数之和。

## 4. 核心证明思路与形式化切入点

1. **有限集合计数到无限密度**：施尼勒尔曼不等式的证明完全初等，仅用分块计数 $A$ 中相邻元素的间隙 $[a_k + 1, a_{k+1} - 1]$ 并在每段间隙内平移 $B$ 的元素，极其适合在 Lean 4 纯 Mathlib（`Finset` 归纳计数）中零依赖形式化。
2. **从 Brun 上界筛到现代替代**：原文用 Brun 组合筛控 $r_2(n)$；现代工程形式化可直接用本仓 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) / [`SelbergApp`](../../../lean/GoldbachCircleToolkit/SelbergApp.lean) 的 Selberg $\Lambda^2$ 上界筛配合 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) 替代 Brun 筛，获得显式常数（参见 [`ramare-1995-snirelman-constant`](./ramare-1995-snirelman-constant.md)）。

## 5. 已知勘误、边界局限与排雷警示

- **初始元素敏感性陷阱**：施尼勒尔曼密度 $\sigma(A) = \inf_{n \ge 1} A(n)/n$ 在 $1 \notin A$ 时恒等于 $0$！因此在应用密度定理前必须先向 $\mathcal{P} + \mathcal{P}$ 添入 $0, 1$（或用渐近下密度配合小整数校验），切勿错误宣称 $\sigma(\mathcal{P}+\mathcal{P}) > 0$ 本身（因为 $1, 2, 3 \notin \mathcal{P}+\mathcal{P}$）。
- **定量常数的彻底超越**：原文仅证存在有限常数 $S$（极大且未显式化）；随后经 Vinogradov (1937) 证大奇数 $\le 3$、Riesel–Vaughan (1983, $\le 19$)、Ramaré (1995, 偶数 $\le 6$ / 全体 $\le 7$)、Tao (2014, 奇数 $\le 5$) 至 Helfgott (2013, 奇数 $= 3$ / 全体 $\le 4$)。
- **无法突破二元哥猜例外集**：Cauchy–Schwarz 仅由二阶矩导出**正密度**覆盖，即便将上界筛常数优化到奇偶极限（受制于 [`B01-rough-pigeonhole`](../../route_barriers_2026.json) 至少损失因子 $2$），也无法证明对一切充分大偶数 $r_2(2k) > 0$（关联 [`B12-green-tao-and-moments`](../../route_barriers_2026.json)）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.1007/bf01448914` · `Zbl 59.0198.01` · `EuDML 159613` + 纸笔推导 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §1 独立验证）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl / EuDML）、纸笔复核施尼勒尔曼密度不等式与 Brun–Cauchy–Schwarz 主引擎，并在 Python stdlib 中对周期集精确分数密度、Mann 紧界、$N=20{,}000$ 上 $r_2(n)$ Cauchy–Schwarz 下界及 Brun 算术因子均方欧拉积完成非平凡 `assert` 校验；**未**下载或 OCR 1933 年德文期刊原 PDF 逐页文本，亦未形式化编译外部仓库。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 密度下确界对一切 $n \ge 1$ 一致，加性基阶数 $S$ 绝对一致；
  - `log_and_boundary_terms`: `CAVEAT` — 必须显式添入 $\{0, 1\}$ 克服 $\sigma(A)$ 对 $n=1$ 的敏感性；
  - `sign_and_parity`: `PASS` — 计数与平方和非负无符号歧义；
  - `effectiveness_clarity`: `CAVEAT` — 原论文 $S$ 非显式且定量早已被 Ramaré/Tao/Helfgott 取代；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明；
  - `scaling_edge_cases`: `PASS` — 抽屉覆盖临界 $\sigma(A)+\sigma(B) \ge 1$ 精确无误；
  - `citation_and_errata`: `PASS` — 经典原稿逻辑严谨无已知致命勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §1 独立验证输出：
    1. 周期集精确 $\mathbb{Q}$ 密度验证（经 5 周期中位分数不变量校验）：
       - $A = B = \{0\} \cup \{n \equiv 1 \pmod 3\}$：$\sigma(A)=\sigma(B)=1/3$，$\sigma(A+B)=2/3 = \text{Mann}(2/3) > \text{Schnirelmann}(5/9)$；
       - $A = \{0\} \cup (1 \bmod 5),\, B = \{0\} \cup (1,2 \bmod 5)$：$\sigma(A)=1/5, \sigma(B)=2/5, \sigma(A+B)=3/5 = \text{Mann}(3/5) > \text{Schnirelmann}(13/25)$；
       - 抽屉临界 $\sigma(A)=3/5, \sigma(B)=2/5 \implies \sigma(A+B) = 1$（全覆盖）；
    2. $\mathcal{P}+\mathcal{P}$ 在 $[2, 20{,}000]$ 上的 Cauchy–Schwarz 引擎实测：$\sum r_2(n) = 2{,}878{,}955$，$\sum r_2(n)^2 = 1{,}166{,}046{,}265$，Cauchy–Schwarz 下界 $= 7{,}108.11$（密度 `0.355405`）$\le$ 实际可表整数个数 `12,260`（密度 `0.613000`，含 $[4, 20000]$ 全部偶数）；
    3. Brun 算术因子均方在 $[1, 20{,}000]$ 实测为 `1.522493`，严格逼近收敛欧拉积 $\prod_{p>2}(1 + 2/p^2 + 1/p^3) = 1.522942$（严格尾部上界 $< 1.5232$）。

## 7. L3 正文与源码获取指引

- EuDML / GDZ 开放获取入口：`https://eudml.org/doc/159613`
- 官方出版商 DOI：`https://doi.org/10.1007/bf01448914` · zbMATH：`https://zbmath.org/59.0198.01`
- 现代定量后继：[`ramare-1995-snirelman-constant`](./ramare-1995-snirelman-constant.md)、[`tao-2014-five-primes`](./tao-2014-five-primes.md)、[`helfgott-2013-ternary-goldbach`](./helfgott-2013-ternary-goldbach.md)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原始 PDF。
