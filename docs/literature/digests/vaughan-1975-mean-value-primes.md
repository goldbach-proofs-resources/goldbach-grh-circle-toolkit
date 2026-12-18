# Mean Value Theorems in Prime Number Theory (`vaughan-1975-mean-value-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`vaughan-1975-mean-value-primes`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Robert C. Vaughan，*Journal of the London Mathematical Society* (2) 10(2) (1975), 153–162（`DOI: 10.1112/jlms/s2-10.2.153` · `OpenAlex: W2037982437`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Vaughan 恒等式的直接先驱与 Bombieri–Vinogradov 证明革命之作，彻底绕开零点密度定理而以双线性卷积加乘法大筛法给出 10 页短证；注意事项为小模段仍依赖 Siegel–Walfisz 导致隐含常数非有效，且大筛法框架天然止步于 $Q = x^{1/2}$）
- **核心假设**：无条件（`unconditional`）；因小模区间调用 Siegel–Walfisz 定理，隐含常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B13-kloosterman-fractions-and-level-gt-half` · `VaughanSumRegroupKit`、`PrescribedResiduePacketsAC`、`MixedLargeSieveKit`

## 2. 核心问题与一页导读

1965 年 Bombieri（[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)）与 A. I. Vinogradov 首次证明了举世闻名的 Bombieri–Vinogradov 均值定理，将广义黎曼猜想在模 $q \le x^{1/2} (\log x)^{-B}$ 上的平均威力无条件化。然而，1965 年原始证明以及 Gallagher (1968) 的早期简化版本，仍需要相当繁重的 Dirichlet $L$-函数零点密度定理与复围道积分分析。

1975 年，Robert C. Vaughan 在这篇仅 10 页的 JLMS 论文中带来了方法论上的颠覆：他把 Vinogradov 经典的素数双线性分解改写为一条极其简明、基于截断 Möbius 级数的 **Dirichlet 卷积恒等式**（正是两年后 [`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md) 标准四项 Vaughan 恒等式的直接母体！），将 $\Lambda(n)$ 直接拆为 Type-I 线性和与 Type-II 双线性和，再直接喂给乘法大筛法（[`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md)）与小模 Siegel–Walfisz 定理（[`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)、[`walfisz-1936-additive-zahlentheorie`](./walfisz-1936-additive-zahlentheorie.md)），**完全无需任何零点密度估计**即一步证出 Bombieri–Vinogradov 定理！这套初等双线性证明随后被写入 [`davenport-2000-mnt-monograph`](./davenport-2000-mnt-monograph.md)（Ch. 28）与几乎全部现代解析数论教材，成为当今最标准的证明路线。

## 3. 核心定理、边界与定量结果

- **Vaughan 双线性分解（Type-I / Type-II 恒等式）**：设 $U, V \ge 1$，记 $a_U(m) = \sum_{d \mid m,\, d \le U} \mu(d)$。由 Dirichlet 级数恒等式
  $$-\frac{\zeta'}{\zeta} = F\cdot(-\zeta') - (F\cdot G)\cdot\zeta + (1 - F\zeta)\!\left(-\frac{\zeta'}{\zeta} - G\right) + G$$
  （其中 $F(s) = \sum_{d \le U} \mu(d) d^{-s},\; G(s) = \sum_{m \le V} \Lambda(m) m^{-s}$），对**一切**整数 $n > V$ 精确成立点态恒等式：
  $$\Lambda(n) = \underbrace{\sum_{\substack{d \mid n \\ d \le U}} \mu(d)\log\frac{n}{d}}_{\text{Type I}_1} - \underbrace{\sum_{\substack{d m k = n \\ d \le U,\; m \le V}} \mu(d)\Lambda(m)}_{\text{Type I}_2} - \underbrace{\sum_{\substack{m k = n \\ m > U,\; k > V}} a_U(m)\Lambda(k)}_{\text{Type II}}.$$
  （在 $1 \le n \le V$ 上单独保留头段 $\sum_{n \le V} \Lambda(n)$。）
- **Bombieri–Vinogradov 均值定理（Vaughan 1975 极简无零点密度证明）**：对任意常数 $A > 0$，存在 $B = B(A)$，使当 $Q \le x^{1/2} (\log x)^{-B}$ 时成立
  $$\sum_{q \le Q} \max_{y \le x} \max_{(a, q) = 1} \left|\psi(y; q, a) - \frac{y}{\varphi(q)}\right| \ll_A \frac{x}{(\log x)^A}.$$
  同时文中给出相关的素数均值与 Barban–Davenport–Halberstam 方差估计。
- **乘法大筛法与双线性平衡机制**：取本原特征和 $\sum_{q \le Q} \frac{q}{\varphi(q)} \sum_{\chi^* \bmod q} \max_{y \le x} |\sum_{n \le y} \Lambda(n)\chi(n)|$，经 Vaughan 拆分后：
  - Type-I 和（$d \le U$ 或 $dm \le UV$）仅对小导子出现，经 Pólya–Vinogradov 与大筛法控制；
  - Type-II 双线性和 $\sum_{m \sim M} \sum_{k \sim K} a_U(m) \Lambda(k) \chi(mk)$（$MK \asymp x,\; M > U,\; K > V$）经 Cauchy–Schwarz 与乘法大筛法给出界 $(M^{1/2} + Q)(K^{1/2} + Q) x^{1/2} \approx x + Q x^{1/2}(M^{-1/2} + K^{-1/2}) + Q^2 x^{1/2}$——最后一项 $Q^2 x^{1/2} \ll x (\log x)^{-A}$ 精确锁定了 $Q \le x^{1/2} (\log x)^{-B}$ 的平方根天花板！

## 4. 关键方法机制与本仓工具库衔接

1. **素数双线性拆分的演进谱系**：
   - 本文（1975, JLMS）首先提出面向特征和与等差数列均值的双线性拆分原型，彻底革除了 Bombieri–Vinogradov 对零点密度的依赖；
   - 两年后 [`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md) 将恒等式精炼为 3 页标准版并用于 Vinogradov 三角和次弧估计；
   - 1982 年 [`heath-brown-1982-generalized-vaughan`](./heath-brown-1982-generalized-vaughan.md) 将一阶截断 $(1 - F\zeta)$ 推广为 $k$ 阶幂 $(1 - F\zeta)^k$，提供更灵活的多变量素数拆分。
2. **与本仓 Lean 4 模块的直接衔接**：
   - `VaughanSumRegroupKit` 直接对应 Vaughan Type-I / Type-II 和的分组重组框架；
   - `PrescribedResiduePacketsAC` 已在纯 Mathlib 中形式化了点态 Vaughan 恒等式 `vaughan_identity_pointwise`；
   - `MixedLargeSieveKit` 提供与本文乘法大筛法双线性界对接的 Lean 工具基础。

## 5. 已知勘误、边界局限与排雷警示

- **小模 Siegel–Walfisz 非有效性**：虽然本文彻底剔除了零点密度定理，但模 $q \le Q_0 = (\log x)^C$ 的主项控制仍须调用 Siegel–Walfisz 定理（[`siegel-1935-classenzahl`](./siegel-1935-classenzahl.md)），故最终隐含常数 $\ll_A$ 依然是非有效的（`constants_effective: false`）；若需有效常数，必须额外显式隔离可能存在的单个 Siegel 例外模 $q_1$。
- **点态恒等式头段边界（$1 \le n \le V$）**：Vaughan 分解式右侧仅在 $n > V$ 上等于 $\Lambda(n)$；求和时绝不可忘记单独保留头段 $\sum_{n \le V} \Lambda(n)$（且参数需满足 $U, V \ll x^{1/3}$ 以在 Type-I 与 Type-II 之间达到最优平衡）。
- **$Q = x^{1/2}$ 平方根壁垒**：纯靠本文的乘法大筛法无法突破 $Q = x^{1/2}$ 门槛（因为 Type-II 大筛法交叉项含 $Q^2 x^{1/2}$）；要对固定剩余类 $a \neq 0$ 突破 $1/2$，必须改用 Kloosterman 色散法（见 [`fouvry-iwaniec-1983-primes-ap`](./fouvry-iwaniec-1983-primes-ap.md) 与 [`fouvry-1984-bombieri-vinogradov`](./fouvry-1984-bombieri-vinogradov.md)，并在哥猜中严防 `B13` 退化）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1112/jlms/s2-10.2.153` · `OpenAlex: W2037982437` + [`davenport-2000-mnt-monograph`](./davenport-2000-mnt-monograph.md) Ch. 24/28 交叉复核 + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §8 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/JLMS 实时核验书目元信息（`W2037982437`，被引 72 次）、[`davenport-2000-mnt-monograph`](./davenport-2000-mnt-monograph.md) 与 [`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md) 对 Vaughan 1975/1977 双线性分解与 Bombieri–Vinogradov 论证的交叉复核，以及纯标准库 Python 对 $\Lambda(n)$ 全量点态拆分与总和分组的精确复算；未对 1975 年印刷 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 9 & 10]`）**：
  - 取 $(U, V) = (15, 20)$，在**全部**整数 $1 \le n \le 500$ 上独立计算 $\Lambda(n)$ 及 Vaughan Type-I$_1$、Type-I$_2$ 与 Type-II 三项（对 $n > 20$），逐点断言精确恒等式 $\Lambda(n) = \mathrm{I}_1(n) + \mathrm{I}_2(n) + \mathrm{II}(n)$，实测最大逐点误差仅 `3.6e-15`（机器双精度零误差）；
  - 同时断言总和恒等式 $\sum_{n \le 20} \Lambda(n) + \sum_{20 < n \le 500} (\mathrm{I}_1 + \mathrm{I}_2 + \mathrm{II}) = \sum_{n \le 500} \Lambda(n)$（误差 `< 1e-10`），确认头段与双线性主体无缝衔接。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $Q \le x^{1/2}(\log x)^{-B(A)}$ 一致性与最大子区间 $\max_{y \le x}$ 处理严密；
  - `log_and_boundary_terms`: `PASS` — $n \le V$ 头段与 $m > U,\; k > V$ 双线性截断边界清晰精确；
  - `sign_and_parity`: `PASS` — Type-I$_1$、Type-I$_2$、Type-II 各项符号在全部 $n \le 500$ 上机器精度验证无误；
  - `effectiveness_clarity`: `CAVEAT` — 小模主项调用 Siegel–Walfisz 导致隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件，不依赖零点密度假设；
  - `scaling_edge_cases`: `PASS` — $(U, V)$ 参数平衡与 $Q \le x^{1/2}$ 大筛法尺度天花板核算准确；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误，清晰标注与 1977 短报的承继关系；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §8 全部 Vaughan 恒等式断言高精通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / *Journal of the London Mathematical Society*）：`https://doi.org/10.1112/jlms/s2-10.2.153`
- OpenAlex 书目记录：`https://openalex.org/W2037982437`
- 关联上下游文献：[`vaughan-1977-trigonometric-sums`](./vaughan-1977-trigonometric-sums.md) · [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md) · [`heath-brown-1982-generalized-vaughan`](./heath-brown-1982-generalized-vaughan.md) · [`davenport-2000-mnt-monograph`](./davenport-2000-mnt-monograph.md) · [`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
