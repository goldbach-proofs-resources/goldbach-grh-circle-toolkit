# Bounded gaps between primes (`zhang-2014-bounded-gaps`)

## 1. 元信息与适用定位

- **规范 ID**：`zhang-2014-bounded-gaps`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Yitang Zhang（张益唐），*Annals of Mathematics* (2) 179(3) (2014), 1121–1174（`DOI: 10.4007/annals.2014.179.3.7` · `Zbl 1290.11128`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（21 世纪解析数论最具震撼力的无条件突破，首次证得素数间隙有界 $< 7 \times 10^7$；光滑模指数 $293/584 > 1/2$、可容许素数移位元组与 $7 \times 10^7$ 见证均已独立复算；注意事项在于间隔常数已由 Polymath8a / [`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md) / Polymath8b 降至 $246$，且二元哥猜方向受阻于 [`B03`](../../route_barriers_2026.json) 与 [`B13`](../../route_barriers_2026.json)）
- **核心假设**：完全无条件（`unconditional`），间隔上界 $7\times 10^7$ 显式但无穷多素数对起点非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)

## 2. 核心问题与一页导读

自 Goldston–Pintz–Yıldırım (GPY, 2009) 证明「只要素数在等差数列中的分布水平 $\theta$ 严格超过 $1/2$（哪怕只多出 $\delta > 0$），即可推出 $\liminf (p_{n+1} - p_n) < \infty$」以来，如何无条件跨越 Bombieri–Vinogradov 的 $\theta = 1/2$ 屏障成为数论界最耀眼的难关。张益唐 (2013/2014) 做出两项相辅相成的历史性洞察：（1）注意到在 GPY 筛法中，完全可以把约数支撑限制在**光滑模（smooth moduli）** $P^+(d) \le x^{\varpi}$ 上而不损失一维变分极限 $4$（Motohashi–Pintz 机制）；（2）在光滑模上利用极度灵活的因子分解性（可任意配平出三变量与双变量因子），结合改良的 Bombieri–Friedlander–Iwaniec (BFI) Type I / II / III 色散估计与 Deligne 关于高维指数和的 Weil 猜想界，首次无条件证明光滑模分布水平突破至
$$\theta = \frac{1}{2} + 2\varpi = \frac{1}{2} + \frac{2}{1168} = \frac{293}{584} \approx 0.50171233 > \frac{1}{2},$$
从而选取 $k_0 = 3.5 \times 10^6$ 个大于 $k_0$ 的连续素数构成可容许元组，一次性无条件证得 $\liminf_{n\to\infty}(p_{n+1} - p_n) < 7 \times 10^7$！

## 3. 可复用定理与引理清单

1. **Theorem 1（素数有界间隙定理）**：
   $$\liminf_{n \to \infty} (p_{n+1} - p_n) < 7 \times 10^7.$$
2. **Theorem 2（光滑模超 $1/2$ Bombieri–Vinogradov 型分布定理）**：取 $\varpi = \frac{1}{1168}$、$D = x^{\frac{1}{2} + 2\varpi} = x^{293/584}$，设 $c$ 为满足特定组合条件的给定非零剩余类族，$P(x) = \prod_{p < x^{\varpi}} p$。则对任意固定 $A > 0$，
   $$\sum_{\substack{d < D \\ d \mid P(x)}} \left|\sum_{\substack{x \le n < 2x \\ n \equiv c_d \pmod d}} \Lambda(n) - \frac{1}{\varphi(d)}\sum_{x \le n < 2x} \Lambda(n)\right| \ll_A \frac{x}{(\log x)^A}$$
   （按原文组合权与固定可容许移位剩余类一致平均；随后由 Polymath8a 优化至 $\theta \approx 1/2 + 7/300$，并由 [`pascadi-2025-exponents-distribution-primes-smooth`](./pascadi-2025-exponents-distribution-primes-smooth.md) 与 Maynard 2025 进一步推进）。
3. **可容许 $k_0$-元组与 $7\times 10^7$ 见证构造**：取 $k_0 = 3.5 \times 10^6$，令 $\mathcal{H}$ 为大于 $k_0$ 的前 $k_0$ 个素数：
   - **自动可容许性**：对一切素数 $p \le k_0$，$\mathcal{H}$ 中无元素被 $p$ 整除，故至少漏掉剩余类 $0 \bmod p$；对一切素数 $p > k_0$，$|\mathcal{H}| = k_0 < p$，不可能覆盖模 $p$ 全部 $p$ 个剩余类；
   - **直径上界**：由素数计数下界 $\pi(7\times 10^7) - \pi(3.5\times 10^6) \ge 3{,}834{,}232 > 3{,}500{,}000 = k_0$，此 $k_0$ 个素数全落在 $(3.5\times 10^6, 7\times 10^7)$ 内，直径严格小于 $7\times 10^7$。

## 4. 核心证明思路与形式化切入点

1. **光滑模柔性分解 $\to$ Type I / II / III 色散 + Deligne 界**：
   - 将 $\Lambda(n)$ 经 Heath-Brown / Vaughan 恒等式拆为多线性卷积，并利用光滑模 $d \mid P(x^\varpi)$ 可按任意预设尺度灵活劈分为 $d = q r$（甚至三因子 $q r s$）的强组合特性（类似 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 的多桶分解），避开一般模长最坏的素模瓶颈；
   - 对 Type I / II 应用 Linnik–BFI 色散与 Weil / Kloosterman 界（对接本仓 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 与 [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)）；对 Type III 三因子项归约为有限域上三维超曲面指数和，调入 Deligne 界（Birch–Bombieri 形式）完成幂次节省。
2. **与 Maynard (2015) 的方法论分工**：若仅追求素数有界间隙本身，[`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)（多维 Selberg 筛）无需突破 $\theta = 1/2$ 即可直接给 $600$（Polymath8b 给 $246$），形式化门槛远低于本文；但本文开创的**光滑模超 $1/2$ 分布与多因子色散引擎**则是无法被 Maynard 多维筛替代的独立解析重器！

## 5. 已知勘误、边界局限与排雷警示

- **面向二元哥猜的双重排雷（[`B03`](../../route_barriers_2026.json) & [`B13`](../../route_barriers_2026.json)）**：
  1. GPY / 光滑模 GPY 筛在滑动区间上依赖平方权重 $(\sum \lambda_d)^2 \ge 0$ 绕过单点奇偶壁垒，但用于固定大偶数 $N$ 的二元哥猜 $G(N)$ 时反射余项不再非负，直接受阻于 [`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)；
  2. Theorem 2 的光滑模超 $1/2$ 分布同样严格要求固定非零剩余类（或有限可容许移位集），在二元哥猜中目标剩余类 $a = N$ 随模数增长导致色散界失效，受阻于 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)。
- **起点非有效与 Deligne 深度依赖**：小模段沿用 Siegel–Walfisz 致使无穷多素数对的起始阈值非有效；同时 Type III 依赖 Deligne 深刻代数几何定理（在 Lean 4 中短期难以直接形式化，故形式化有界素数间隙应优先走 Maynard 路线）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`DOI: 10.4007/annals.2014.179.3.7` · `Zbl 1290.11128` + 纸笔核查 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §11 独立校验）
- **核查范围声明**：已核验官方书目标识符（DOI / Zbl）、纸笔复核光滑模分布指数、可容许素数移位元组证明与 `B03`/`B13` 障碍定位，并在 Python stdlib 中完成精确有理指数检验、程序化可容许元组校验及 $7\times 10^7$ 素数个数下界双路验证（20,000 段 Simpson 积分 $\operatorname{Li}$ + 严格 Rosser–Schoenfeld 显式界）；**未**下载或逐节审校 54 页原文的 Type I/II/III 全部指数和引理。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 光滑模条件 $P^+(d) \le x^\varpi$ 与可容许元组量词清晰严谨；
  - `log_and_boundary_terms`: `PASS` — 任意固定 $(\log x)^{-A}$ 误差界与 $k_0 = 3.5\times 10^6$ 素数移位边界精确无误；
  - `sign_and_parity`: `CAVEAT` — 依赖滑动窗口平方非负性，不可直接移植至固定单点二元哥猜（`B03`）；
  - `effectiveness_clarity`: `CAVEAT` — 间距 $7\times 10^7$ 显式，但底层 Siegel–Walfisz 导致起始阈值 $N_0$ 非有效；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明（底层调用已证 Deligne 界）；
  - `scaling_edge_cases`: `CAVEAT` — 仅对固定非零剩余类与光滑模成立，二元哥猜大移位 $a = N$ 下触碰 `B13`；
  - `citation_and_errata`: `PASS` — *Annals of Mathematics* 179 正式版经 Polymath8a 独立逐行重构验证无致命错误（定量记录由 Polymath8a/Maynard/Polymath8b 刷新）；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §11 独立校验结果：
    1. 光滑模分布指数精确分数：$\varpi = \frac{1}{1168} \implies \frac{1}{2} + 2\varpi = \frac{293}{584} = 0.50171233 > \frac{1}{2}$；
    2. 程序化可容许性检验：验证最优小元组 `(0,2)`, `(0,2,6)`, `(0,2,6,8)`, `(0,2,6,8,12)` 可容许及反例 `(0,2,4)` 模 3 不可容许；验证张益唐素数移位构造在 $k=10$（`[11..43]`，直径 `32`）、$k=50$（`[53..313]`，直径 `260`）、$k=200$（`[211..1559]`，直径 `1348`）均严格可容许；
    3. $7\times 10^7$ 间隔见证双路验证（$k_0 = 3{,}500{,}000$）：
       - 20,000 段复合 Simpson 积分：$\operatorname{Li}(7\times 10^7) - \operatorname{Li}(3.5\times 10^6) = 3{,}868{,}265.57 > 3{,}500{,}000$；
       - 严格无条件 Rosser–Schoenfeld (1962) 显式上下界：$\pi(7\times 10^7) - \pi(3.5\times 10^6) \ge 3{,}834{,}232.04 > 3{,}500{,}000$。

## 7. L3 正文与源码获取指引

- 官方开放获取出版商页面（*Annals of Mathematics* DOI）：`https://doi.org/10.4007/annals.2014.179.3.7`
- zbMATH 书目索引：`https://zbmath.org/1290.11128`
- 关联后继与现代发展：[`maynard-2015-small-gaps-primes`](./maynard-2015-small-gaps-primes.md)、[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)、[`pascadi-2025-exponents-distribution-primes-smooth`](./pascadi-2025-exponents-distribution-primes-smooth.md)。
- 版权提示：本仓仅提供严格非营利公益学术摘要、纸笔核查记录与官方书目指针，绝不镜像原 PDF。
