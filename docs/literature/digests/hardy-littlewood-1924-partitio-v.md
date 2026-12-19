# Some Problems of “Partitio Numerorum”(V): A Further Contribution to the Study of Goldbach's Problem (`hardy-littlewood-1924-partitio-v`)

## 1. 元信息与适用定位

- **规范 ID**：`hardy-littlewood-1924-partitio-v`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：G. H. Hardy & J. E. Littlewood，*Proceedings of the London Mathematical Society* (Series 2) 22(1) (1924), 46–56（[`DOI: 10.1112/plms/s2-22.1.46`](https://doi.org/10.1112/plms/s2-22.1.46)，OpenAlex `W1965564252`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（GRH 下二元哥德巴赫例外集 $E(X) \ll_\varepsilon X^{1/2+\varepsilon}$ 的百年基准奠基之作；严格条件依赖于 Dirichlet GRH、常数非显式，且在 GRH 下已被 Goldston 1992 与 2026 非纯 $L^2$ 路线定量改进）
- **核心假设**：Dirichlet 广义黎曼猜想（`grh`），常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap` · `MajorArcGRH`、`TwistedPrimeSumGRH`、`FareySobolevKit`、`CongruenceVarianceCircleKit`

## 2. 核心问题与一页导读

在 1923 年 *Partitio Numerorum III*（[`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md)）中，Hardy 与 Littlewood 用圆法在 GRH（实则拟 GRH $\Theta < 3/4$）下证明了充分大奇数的三素数定理，但二元哥德巴赫猜想因少了一个素数指数和因子，无法借次弧逐点估计抵消主项，只能将二元渐近公式列为未证的 Conjecture A。次年，他们在短短 11 页的 *Partitio Numerorum V* 中转向**几乎所有偶数（almost-all）**的均方问题：通过把二元加权表法数与奇异级数主项之差在单位圆上应用 Parseval/Bessel 恒等式，结合 GRH 对全部 Dirichlet $L$-函数零点的控制，首次证明了 $E(X) \ll_\varepsilon X^{1/2+\varepsilon}$——由此开创了延续整整一个世纪的「哥德巴赫例外集」研究主线。

## 3. 核心定理、边界与定量结果

- **主定理（GRH 下二元哥德巴赫例外集界）**：记 $E(X) = \#\{4 \le 2n \le X : 2n \neq p_1 + p_2\}$。假设全体 Dirichlet $L$-函数满足 GRH，则对任意 $\varepsilon > 0$ 有
  $$E(X) \ll_\varepsilon X^{1/2 + \varepsilon}.$$
  由此特别推出几乎所有偶数均可表为两素数之和（$E(X)/X \to 0$），且例外集密度不仅为零，更至少节省了 $1/2 - \varepsilon$ 的幂次。
- **均方 $L^2$ 圆法范式**：记加权表法数 $G(n) = \sum_{p+q=n} (\log p)(\log q)$ 与二元奇异级数 $\mathfrak{S}_2(n) = 2 C_2 \prod_{p \mid n,\, p>2} \frac{p-1}{p-2}$（$C_2 = \prod_{p>2}(1 - (p-1)^{-2}) \approx 0.6601618$）。因为每个例外偶数至少贡献 $(n \mathfrak{S}_2(n))^2 \gg n^2$ 的平方偏差，由 Parseval 恒等式得
  $$E(X) \ll \frac{1}{X^2} \sum_{X/2 < 2n \le X} \left|G(2n) - 2n\,\mathfrak{S}_2(2n)\right|^2 \ll \frac{1}{X^2} \int_0^1 \left|S(\alpha)^2 - M(\alpha)\right|^2 d\alpha \ll_\varepsilon X^{1/2+\varepsilon}.$$
- **历史演进标尺**：
  $$1 > 0.99\ (\text{Chen–Pan 1980}) > 0.914\ (\text{Li 2000}) > 0.879\ (\text{Lu 2010}) > 0.72\ (\text{Pintz 2018}) > \frac{7}{12}\ (\text{拟 GRH 2026}) > \mathbf{\frac{1}{2}}\ (\text{本文 GRH 1924}) > 0.345\ (\text{GRH 2026}).$$

## 4. 关键方法机制与本仓工具库衔接

1. **为什么纯 $L^2$ 圆法在 GRH 下天然停在 $1/2$**：在现代有限截断表述中，将圆周按参数 $Q$ 划分为主弧 $\mathfrak{M}(Q)$ 与次弧 $\mathfrak{m}(Q)$。在 GRH 下，主弧误差在 $L^2$ 中随 $Q$ 增大（约 $\sim Q X^2 (\log X)^c$），而次弧贡献受 $\sup_{\alpha \in \mathfrak{m}} |S(\alpha)|^2 \cdot \int_0^1 |S(\alpha)|^2\,d\alpha \approx (X^2 / Q) \cdot (X \log X)$ 控制；平衡 $Q X^2$ 与 $X^3 / Q$ 取 $Q \approx X^{1/2}$，总 $L^2$ 方差恰为 $X^{5/2} (\log X)^c$，除以 $X^2$ 即锁定 $E(X) \ll X^{1/2}(\log X)^c$。
2. **与本仓工具库与后续文献的衔接**：
   - `MajorArcGRH` 与 `TwistedPrimeSumGRH` 形式化了 GRH 下主弧扭曲素数和的核心控制；
   - `FareySobolevKit` 与 `CongruenceVarianceCircleKit` 对应 Farey 剖分与圆法均方方差的抽象框架；
   - 直接下游包括 [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md)（将 $X^{1/2+\varepsilon}$ 精炼为 $X^{1/2}(\log X)^3$）、[`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md)（短区间版本）、[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)（无条件幂次节省）与 [`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)（绕开纯 $L^2$ 打破 GRH $1/2$ 地板）。

## 5. 已知勘误、边界局限与排雷警示

- **严格条件依赖 GRH**：本文结论不可作为无条件定理引用；无条件几乎所有偶数定理须援引 [`van-der-corput-1937-goldbach-presque-tous`](./van-der-corput-1937-goldbach-presque-tous.md)、[`estermann-1938-goldbach-almost-all`](./estermann-1938-goldbach-almost-all.md)、[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) 或 [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)。
- **定量超越关系**：在 GRH 下，对数因子早已被 [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) 压至 $X^{1/2}(\log X)^3$；2026 年格点堆积与标记比较路线更把 GRH 例外集指数推进至 $69/200 = 0.345$（[`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)）。
- **逐点单对数屏障（`B09-grh-pointwise-single-log-gap`）**：不论纯 $L^2$ 还是 2026 的 $0.345$ 例外集路线，均无法借平均意义上的误差取消排除每一个充分大偶数的反例可能性，距离逐点二元强哥猜仍有本质障碍。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（DOI `10.1112/plms/s2-22.1.46` / OpenAlex `W1965564252` + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §3 独立断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 一手书目元数据、Goldston (1992) 与 Vaughan *The Hardy–Littlewood Method* 对 Partitio Numerorum V 主定理与 $L^2$ 机制的权威复述，以及纯标准库 Python 对哥德巴赫例外集指数阶梯、$4 \le 2n \le 20{,}000$ 零例外计数与全局加权 $L^2$ 方差的独立复算，未获取 1924 PLMS 付费 PDF 原件。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 3, 7 & 10]`）**：
  - **8 级精确有理指数阶梯核验**：以精确 `Fraction` 与 `Decimal` 断言 $1 > 99/100 > 914/1000 > 879/1000 > 72/100 > 7/12 > 1/2 > 69/200$ 严格递减；
  - **全体 9,999 个偶数 $4 \le 2n \le 20{,}000$ 精确表法检验**：测得 $E(20{,}000) = 0$（零例外），$r_2(1000) = 28$，在 $[1000, 20{,}000]$ 上最小无序素数对数为 `16`（于 $2n = 1112$ 取得）；
  - **全局 $L^2$ 方差对标 GRH 包络**：测得真实方差 $\sum_{4 \le 2n \le 20000} (G(2n) - 2n\mathfrak{S}_2(2n))^2$ 仅为 GRH 理论包络 $X^{5/2}(\log X)^3$ 的 `1.365e-04` 倍，直观印证了真实涨落与纯 $L^2$ 次弧上界间的巨大余量。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\forall \varepsilon > 0$ 渐近上界与例外偶数计数口径明确；
  - `log_and_boundary_terms`: `PASS` — $X^{\varepsilon}$ 吸收全部对数因子，偶数下限 $2n \ge 4$ 无歧义；
  - `sign_and_parity`: `PASS` — 奇异级数 $\mathfrak{S}_2(2n) \ge 2 C_2 > 1.32$ 严格为正，奇数自然排除；
  - `effectiveness_clarity`: `CAVEAT` — $O_\varepsilon$ 隐含常数非有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — 严格条件依赖于 Dirichlet GRH；
  - `scaling_edge_cases`: `PASS` — 主弧/次弧平衡点 $Q = X^{1/2}$ 标度与 $X^{1/2}$ 指数完全自洽；
  - `citation_and_errata`: `PASS` — DOI `10.1112/plms/s2-22.1.46`、卷期页码（s2-22(1), 46–56）与 OpenAlex `W1965564252` 完全核实；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §3 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方出版商 DOI 落地页：`https://doi.org/10.1112/plms/s2-22.1.46`（*Proc. London Math. Soc.* (2) 22(1), 46–56）
- 关联经典与前沿衔接：[`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md) · [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) · [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) · [`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)
