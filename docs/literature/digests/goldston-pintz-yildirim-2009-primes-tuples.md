# Primes in Tuples I (`goldston-pintz-yildirim-2009-primes-tuples`)

## 1. 元信息与适用定位

- **规范 ID**：`goldston-pintz-yildirim-2009-primes-tuples`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Daniel A. Goldston, János Pintz, Cem Y. Yıldırım，*Annals of Mathematics* (2) 170(2) (2009), 819–862（[`DOI: 10.4007/annals.2009.170.819`](https://doi.org/10.4007/annals.2009.170.819) · [`arXiv:math/0508185`](https://arxiv.org/abs/math/0508185)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代有界素数间隙革命的开创性论文，我们已用精确有理数算术与带严格尾界认证的 Bessel 零点括界完整复证了 GPY 一维变分天花板 $M_{\mathrm{GPY}} < 4$、$k=6$ 线性组合 $188/93 > 2$ 及可容许 6-元组直径 $16$；核心排雷为 `B03` 非负性在单点哥猜上崩塌，且其一维筛权已被 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 多维筛全面超越）
- **核心假设**：无条件（`unconditional`，仅用 Bombieri–Vinogradov $\theta = 1/2$）及 Elliott–Halberstam 条件分支（`elliott-halberstam`，$\theta > 1/2$ 与 $\theta = 1$），阈值常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)、[`B04-eh-parity-shrink`](../../route_barriers_2026.json) · [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)

## 2. 核心问题与一页导读

自 1940 年 Erdős 首证 $\liminf (p_{n+1} - p_n)/\log p_n < 1$ 以来，经过 Bombieri–Davenport、Huxley 与 Maier 的艰苦推进，素数间隙相对平均间隔 $\log p_n$ 的无条件上界仍停留在 $0.2484\dots$。Goldston、Pintz 与 Yıldırım 在这篇载入史册的论文中，对经典的 Selberg 截断除数和 $\Lambda_R(n; \mathcal{H}, \ell) = \frac{1}{(k+\ell)!} \sum_{d \mid P_{\mathcal{H}}(n),\, d \le R} \mu(d)\bigl(\log \frac{R}{d}\bigr)^{k+\ell}$ 引入了**高阶移位参数 $\ell$**（以及不同 $\ell$ 的线性组合），奇迹般地实现了双重突破：（1）**无条件地**一举将小间隙比值压至零：$\liminf_{n\to\infty}\frac{p_{n+1}-p_n}{\log p_n} = 0$；（2）**证明了只要素数具有任意超过 $1/2$ 的分布水平 $\theta > 1/2$，立刻蕴含无穷多有界素数间隙**——特别在 Elliott–Halberstam 猜想（$\theta = 1$）下导出 $\liminf_{n\to\infty}(p_{n+1} - p_n) \le 16$！与此同时，GPY 距离无条件有界间隙仅仅「差一根头发丝」（一维比率极限 $4$ 乘以 $\theta/2 = 1/4$ 恰巧停在 $1$ 而无法严格超过 $1$），直接催生了张益唐（2014，突破 $\theta > 1/2$）与 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)（多维筛权打破天花板 $4$）两大世纪突破。

## 3. 可复用定理与引理清单

- **无条件任意小素数间隙（Theorem 1）**：仅凭 [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md) 的 $\theta = 1/2$，
  $$\liminf_{n \to \infty} \frac{p_{n+1} - p_n}{\log p_n} = 0.$$
- **超 $1/2$ 水平即得有界间隙与 EH 下的 $\le 16$（Theorem 2 & Corollary）**：
  - 若素数在等差数列中具有任意分布水平 $\theta > 1/2$，则存在显式有限常数 $C(\theta)$ 使 $\liminf_{n\to\infty}(p_{n+1} - p_n) \le C(\theta)$（GPY 筛下需要元组规模 $k \gtrsim (\theta - 1/2)^{-2}$）；
  - 假定 Elliott–Halberstam 猜想（$\theta = 1$，更一般地 $\theta > 0.971$），取最小可容许 6-元组 $\mathcal{H}_6 = (0, 4, 6, 10, 12, 16)$（直径 $H(6) = 16$）与一维多项式线性组合筛权，即得
    $$\liminf_{n \to \infty} (p_{n+1} - p_n) \le 16.$$
- **GPY 一维对称截断的精确变分比率与天花板（`B03` 根源之一）**：在 Maynard 归一化下（有界素数对判据为 $\frac{\theta}{2} M_k > 1 \iff M_k > 2/\theta$），对一维对称权 $F(t_1, \dots, t_k) = P(1 - \sum_{i=1}^k t_i)$：
  - 单幂权 $P(u) = u^\ell$（原论文单一移位 $\ell \ge 0$）给出精确有理数比率
    $$M_{\mathrm{GPY}}(k, \ell) = \frac{2k(2\ell + 1)}{(\ell + 1)(k + 2\ell + 1)} < \frac{4k}{k + 1} < 4 \qquad (\forall k \ge 1,\; \ell \ge 0),$$
    当 $\ell \sim \sqrt{k}/2$ 时渐近趋于 $4 - 8/\sqrt{k} \to 4$；
  - 任意一维光滑权 $P \in C^1[0, 1]$（Soundararajan 2007 变分特征值定理）均受限于精确 Bessel 零点天花板：
    $$\sup_{P} M_k^{\text{1D}}(P) = \frac{4k(k - 1)}{j_{k-2, 1}^2} < 4 \qquad (\forall k \ge 2),$$
    其中 $j_{\nu, 1}$ 为 Bessel 函数 $J_\nu$ 的首个正零点。

## 4. 核心证明思路与形式化切入点

1. **为什么 $k = 6$ 需要线性组合而 $k = 5$ 彻底无解**：
   - 在 EH（$\theta = 1$）下，需要严格满足 $M_k^{\text{1D}} > 2$；
   - 对 $k = 6$，单幂权 $\ell = 1$ 恰好给出精确平局 $M_{\mathrm{GPY}}(6, 1) = \frac{12 \cdot 3}{2 \cdot 9} = 2$（功亏一篑！），而只需取两项线性组合 $P(u) = 1 + 5u$ 即得精确有理数 $M_6^{\text{1D}}(1 + 5u) = \frac{188}{93} \approx 2.021505 > 2$（一维极限达 $\frac{120}{j_{4,1}^2} \approx 2.08395 > 2$），从而配合 $(0, 4, 6, 10, 12, 16)$ 证得 $\liminf(p_{n+1} - p_n) \le 16$；
   - 相反，对 $k = 5$（最小可容许直径 $12$），即便穷尽全部一维函数空间，其 Bessel 天花板仍卡在 $\frac{80}{j_{3,1}^2} \approx 1.96529 < 2$，必须等待 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 引入多维权方能突破至 $M_5 > 2.0027 > 2$。
2. **为什么 $\theta = 1/2$ 差最后一丝而任意 $\theta > 1/2$ 立即成功**：
   - 在 Bombieri–Vinogradov 水平 $\theta = 1/2$ 下，判据要求 $M_k^{\text{1D}} > 2/(1/2) = 4$，但全部一维权重恒严格 $< 4$，故无法直接导出有界间隙（但令 $k \to \infty$ 使比率任意逼近 $4$，辅以短区间加权和仍能证得 $\liminf(p_{n+1}-p_n)/\log p_n = 0$）；
   - 一旦 $\theta = 1/2 + \delta > 1/2$，所需阈值降至 $2/\theta = 4 - 8\delta + O(\delta^2) < 4$，取 $k \gtrsim \delta^{-2}$ 即可让 $4 - 8/\sqrt{k} > 2/\theta$ 严格成立！
3. **本仓 Lean 4 基础设施**：[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) 与 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 为有限 Selberg 二次型优化与 $k$ 维对筛提供了纯 Mathlib 骨架。

## 5. 已知勘误、边界局限与排雷警示

- **二元哥德巴赫排雷红线（[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json) & [`B04-eh-parity-shrink`](../../route_barriers_2026.json)）**：
  - GPY 筛法的成败命门在于外层采用**平方非负权重** $\Lambda_R(n; \mathcal{H}, \ell)^2 \ge 0$ 并在滑动区间 $[N, 2N]$ 上仅要求存在某个 $n$ 命中元组内至少 $2$ 个素数；
  - 若试图把 GPY 对称截断 $\Lambda = \Lambda_R + \rho$ 套用于**固定单个大偶数 $N$ 的二元哥德巴赫和 $G(N) = \sum_{n < N} \Lambda(n)\Lambda(N - n)$**，交叉余项 $\sum_{n < N} \rho(n)\rho(N - n)$ 是**反射卷积而非平方和**，符号剧烈振荡，非负性论证彻底崩盘（`B03`），即便假定 Elliott–Halberstam（`B04`）亦无法将奇偶性壁垒压至 $1+1$！
- **被多维筛法超越**：在无条件有界素数间隙与 EH 小间隙两项主赛道上，GPY 一维筛已被 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)（无条件 $\le 600$、EH $\le 12$）及后续 Polymath8b（2014，无条件 $\le 246$、GEH $\le 6$）全面超越。
- **非有效性**：因调用 Bombieri–Vinogradov 定理，小间隙素数对的起始阈值非有效。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`DOI 10.4007/annals.2009.170.819` + `arXiv:math/0508185` + `B03`/`B04` 对照 + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §11）
- **核查范围声明**：本次核查基于 `DOI 10.4007/annals.2009.170.819` / `arXiv:math/0508185` 书目信息、Soundararajan (2007) 变分分析与本仓 [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) 对照，以及 Python `verify_batch_6a.py` 对 GPY 精确有理单纯形比率、Bessel 零点严格括界与 6-元组可容许性的全套独立验证，未对 `math/0508185` 全部 44 页技术引理逐行复读。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 11]`）**：
  - **精确有理数验证一维单幂天花板**：对全体 $1 \le k \le 200$ 与 $0 \le \ell \le 100$，用 `fractions.Fraction` 精确验证 $M_{\mathrm{GPY}}(k, \ell) = \frac{2k(2\ell+1)}{(\ell+1)(k+2\ell+1)} < \frac{4k}{k+1} < 4$，且在 $\theta = 1/2$ 下恒有 $\frac{1}{4} M_{\mathrm{GPY}}(k, \ell) < 1$；
  - **$k \asymp \delta^{-2}$ 跨越阈值验证（$\theta = 1/2 + 1/1000 = 0.501$）**：精确验证 $k = 10^6, \ell = 500$ 时 $M_{\mathrm{GPY}} \approx 3.99202$ 仍以微小差距未破阈值（$\frac{\theta}{2} M < 1$），而 $k = 2 \times 10^6, \ell = 707$ 时 $M_{\mathrm{GPY}} = 3.994349$ 严格跨过阈值（$\frac{\theta}{2} M > 1$）；
  - **$k = 6$ 精确有理突破（EH $\theta = 1$）**：单幂 $\ell = 1$ 精确打平 $M_{\mathrm{GPY}}(6, 1) = 2$；两项线性组合 $P(u) = 1 + 5u$ 精确给出 $M_6^{\text{1D}} = \frac{188}{93} = 2.021505 > 2$（$P(u) = 1 + 6u$ 给出 $\frac{57}{28} = 2.035714 > 2$）；
  - **带认证交替级数尾界（$< 10^{-20}$）的 Bessel 零点天花板**：
    - 认证 $j_{3, 1} \in (6.38016, 6.38017) \implies M_5^{\text{1D, opt}} = 80/j_{3,1}^2 < 1.965291 < 2$（一维无解）；
    - 认证 $j_{4, 1} \in (7.58834, 7.58835) \implies M_6^{\text{1D, opt}} = 120/j_{4,1}^2 > 2.083946 > 2$（一维可解）；
  - **6-元组 $\mathcal{H}_6 = (0, 4, 6, 10, 12, 16)$ 可容许性验证**：直径精确为 $16$，对全部素数 $p \in \{2, 3, 5, 7, 11, 13, 17\}$ 均严格不覆盖全剩余系（$p > 6$ 亦平凡成立）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 可容许元组、截断高度 $R = N^{\theta/2-\varepsilon}$ 与分布水平量词精准无误；
  - `log_and_boundary_terms`: `PASS` — 积分变量缩放精确给出 $\theta/2$ 因子；
  - `sign_and_parity`: `CAVEAT` — 滑动窗口平方权重合法绕开奇偶性，但严禁移用于固定单点二元哥猜（`B03`/`B04`）；
  - `effectiveness_clarity`: `CAVEAT` — 底层调用 Bombieri–Vinogradov 致使起始阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件结果与 EH 条件结果严格隔离；
  - `scaling_edge_cases`: `PASS` — 精准核对 $k = 6$ 单幂平局（$= 2$）与线性组合突破（$188/93 > 2$）及 $k \asymp \delta^{-2}$ 尺度律；
  - `citation_and_errata`: `PASS` — *Annals of Math.* 170(2) 正式版与 `arXiv:math/0508185` 信息一致无勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §11 精确 $\mathbb{Q}$ 算术与认证 Bessel 括界全部零误差通过。

## 7. L3 正文与源码获取指引

- 拉取原生 arXiv LaTeX 源码：
  ```bash
  python scripts/lit_fetch.py --id goldston-pintz-yildirim-2009-primes-tuples --source-kind latex_src --out .cache/literature --download
  ```
- 官方出版商页面：`https://doi.org/10.4007/annals.2009.170.819` · arXiv 页面：`https://arxiv.org/abs/math/0508185`。
- 紧邻多维筛超越文献：[`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)。
