# On an elementary method in the theory of primes (`selberg-1947-elementary-sieve`)

## 1. 元信息与适用定位

- **规范 ID**：`selberg-1947-elementary-sieve`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Atle Selberg，*Kongelige Norske Videnskabers Selskabs Forhandlinger, Trondheim* 19(18) (1947), 64–67（`Zbl 0041.01903`；**严禁与 Selberg 1949 年素数定理初等证明混淆！**）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代筛法理论的代数革命之作；精确有理数验证了 Möbius 对角化、$|\lambda_d^*| \le 1$ 及严格二次型极小值 $Q(\lambda^*) = 1/G(D)$；注意事项在于防文献混淆及上界筛受制于奇偶性障碍 [`B01`–`B03`](../../route_barriers_2026.json)）
- **核心假设**：完全无条件（`unconditional`），代数恒等式与权重**完全显式有效**（`constants_effective: true`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B02-chebyshev-product-log`](../../route_barriers_2026.json)、[`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json) · [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`SelbergApp`](../../../lean/GoldbachCircleToolkit/SelbergApp.lean)、[`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)

## 2. 核心问题与一页导读

在 1947 年之前，Viggo Brun 的组合筛通过截断 Möbius 容斥展开来逼近示性函数 $\mathbf{1}_{(n, P(z))=1}$，其组合误差分析繁复且常数较松。Atle Selberg 在这篇仅 4 页的 Trondheim 简报中提出了一个颠覆性的极简洞察：对任意满足 $\lambda_1 = 1$ 的实数序列 $\{\lambda_d\}_{d \le D}$，恒有逐点非负优控
$$\mathbf{1}_{(n, P(z)) = 1} \le \left(\sum_{d \mid n} \lambda_d\right)^2.$$
展开平方后，筛法主项成为关于 $\{\lambda_d\}$ 的正定二次型 $Q(\lambda) = \sum_{d_1, d_2} \frac{\lambda_{d_1}\lambda_{d_2}}{f(\operatorname{lcm}(d_1, d_2))}$。Selberg 通过约数偏序集上的 Möbius 变换将 $Q(\lambda)$ 精确对角化，一次性求得全局精确极小值 $1/G(D)$ 与解析闭式最优权重 $\lambda_d^*$，将 Brun 筛的复杂组合估计转化为简洁优雅的线性代数与二阶优化问题，并奠定了随后 Brun–Titchmarsh 紧界、陈氏定理、GPY 与 Maynard 多维筛的共同代数骨架。

## 3. 可复用定理与引理清单

1. **Selberg $\Lambda^2$ 非负优控与二次型对角化**：设 $\mathcal{D} = \{d \le D : \mu(d)^2 = 1,\, d \mid P(z)\}$，局部密度为 $1/f(d)$（$f$ 乘性且 $f(p) > 1$），定义 $g = f * \mu$（即无平方 $r$ 上 $g(r) = \prod_{p \mid r}(f(p)-1)$）与 $G(D) = \sum_{r \in \mathcal{D}} 1/g(r)$。作变量替换 $u_r = g(r) \sum_{d \in \mathcal{D},\, r \mid d} \frac{\lambda_d}{f(d)}$，则
   $$Q(\lambda) = \sum_{d_1, d_2 \in \mathcal{D}} \frac{\lambda_{d_1}\lambda_{d_2}}{f(\operatorname{lcm}(d_1, d_2))} = \sum_{r \in \mathcal{D}} \frac{u_r^2}{g(r)}, \qquad \lambda_1 = \sum_{r \in \mathcal{D}} \frac{\mu(r) u_r}{g(r)} = 1.$$
2. **精确极小值与闭式最优权重**：由 Cauchy–Schwarz，$Q(\lambda) \ge 1/G(D)$，唯一取等点为 $u_r^* = \mu(r)/G(D)$，反演即得
   $$\lambda_d^* = \mu(d) \prod_{p \mid d}\frac{f(p)}{f(p)-1} \cdot \frac{G_d(D/d)}{G(D)}, \qquad G_d(x) = \sum_{\substack{m \le x,\, (m, d)=1 \\ md \in \mathcal{D}}} \frac{\mu(m)^2}{g(m)},$$
   且对一切满足 $\delta_1 = 0$ 的扰动 $\delta$ 满足严格正交分解 $Q(\lambda^* + \delta) = Q(\lambda^*) + Q(\delta) > Q(\lambda^*)$。
3. **权重幅值界与显式应用**：当 $f(d) = d$（$g(r) = \varphi(r)$）时，由 $\frac{d}{\varphi(d)} G_d(D/d) = \sum_{a \mid d}\sum_{m \le D/d, (m,d)=1} \frac{1}{\varphi(am)} \le G(D)$ 立得 $|\lambda_d^*| \le 1$，从而余项因子 $(\sum_{d \in \mathcal{D}} |\lambda_d^*|)^2 \le D^2$，直接导出显式 Brun–Titchmarsh 上界及孪生素数/哥德巴赫表示数上界。

## 4. 核心证明思路与形式化切入点

1. **与本仓 5 个纯 Mathlib Lean 4 模块的直接映射**：
   - [`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)：在有限独立局部筛事件空间上形式化了正交基展开 `orthogonal`、能量 `energy`、精确极小值 `minimum_energy` 与最优核 `optimal_kernel`；
   - [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 与 [`SelbergApp`](../../../lean/GoldbachCircleToolkit/SelbergApp.lean)：实例化 `Mathlib.NumberTheory.SelbergSieve`，证明主项恒等式 `mainSum (lambdaSquared w) = 1/G`、`selberg_sieve_bound`、`errSum_lambdaSquared_le` 与显式 Chebyshev 型上界；
   - [`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)：无平方轮模上的 Selberg 权重绝对值恒等式与二幂移位桥；
   - [`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)：小素数 $\{3, 5, 7\}$ 模 $105$ 周期筛的显式孪生素数计数上界 $N/7 + 15$（可与完整二维 Selberg 主项衔接）。

## 5. 已知勘误、边界局限与排雷警示

- **⛔ 严防与 Selberg (1949) 混淆**：Selberg 1947（Trondheim, 4 页）是**$\Lambda^2$ 上界筛法**；Selberg 1949（*Annals of Mathematics* 50, 305–313）才是**素数定理初等证明**（Selberg 对称公式）。两者主题、年份、出处截然不同，文献引用与索引切勿张冠李戴！
- **单侧上界与奇偶性壁垒（`B01`–`B03`）**：由于平方和恒非负，Selberg $\Lambda^2$ 筛本质上是**上界筛**；单纯依靠它在二元哥猜或孪生素数中会产生至少因子 $2$ 的上界冗余（见 [`B01-rough-pigeonhole`](../../route_barriers_2026.json)、[`B02-chebyshev-product-log`](../../route_barriers_2026.json)），而将其推广为 GPY/Maynard 变分筛时，在固定单点偶数 $N$ 上又会因反射余项丧失平方非负性而受阻于 [`B03-gpy-symmetric-truncation`](../../route_barriers_2026.json)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5A 经典支柱审计（`Zbl 0041.01903` + 纸笔推导 + 本仓 5 个 Selberg Lean 模块源码审阅 + [`verify_batch_5a.py`](../checks/verify_batch_5a.py) §5 精确有理数验证）
- **核查范围声明**：已核验 zbMATH 书目信息（`Zbl 0041.01903`）、审阅本仓 `SelbergSieveKit.lean`、`SelbergApp.lean` 与 `TwinBound.lean` 源码头及定理陈述、纸笔重推 Möbius 对角化与 $|\lambda_d^*| \le 1$ 证明，并在 Python stdlib `Fraction` 中对 $z=13, D=30$ 完成全精确有理数校验及 $[1, 1000]$ 实筛验证；**未**获取 1947 年 Trondheim 印刷原件扫描件，亦未本地重新编译 Lean 工程。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 二次型对角化对任意向下封闭无平方支撑集 $\mathcal{D}$ 精确成立；
  - `log_and_boundary_terms`: `PASS` — 边界条件 $\lambda_1 = 1$ 与余项 $(\sum |\lambda_d^*|)^2$ 清晰严谨；
  - `sign_and_parity`: `CAVEAT` — 非负平方权保证有效上界，但决定其单侧属性并直面奇偶性壁垒；
  - `effectiveness_clarity`: `PASS` — 全部权重与主项 $1/G(D)$ 完全代数显式；
  - `circularity_hidden_assumptions`: `PASS` — 纯初等无条件；
  - `scaling_edge_cases`: `PASS` — 核验 $D=30$ 含 3 素因子合数 $30 = 2\cdot 3\cdot 5$ 的非平凡偏序集反演；
  - `citation_and_errata`: `CAVEAT` — 强烈标注与 Selberg (1949) 素数定理初等证明的区别；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_5a.py` §5 精确 `Fraction` 实测（$z = 13,\, D = 30,\, |\mathcal{D}| = 15$）：
    - $G(30) = \sum_{r \in \mathcal{D}} 1/\varphi(r) = \frac{68}{15} = 4.53333333\dots$；
    - 精确最优权满足 $\lambda_1^* = 1$、全部 $|\lambda_d^*| \le 1$、且精确二次型值 $Q(\lambda^*) == \frac{15}{68} = 0.22058824\dots == 1/G(30)$；
    - 3 组非零扰动（$\delta_1 = 0$，扰动 $d=2$、$(6,15)$、$30$）全部精确满足 $Q(\lambda^* + \delta) == Q(\lambda^*) + Q(\delta) > Q(\lambda^*)$；
    - 实筛 $[1, 1000]$ 互素于 $P(13) = 30{,}030$：精确残余数 `190` $\le$ Selberg $\Lambda^2$ 逐点总和 `219.5838`（主项近似 $1000/G(30) = 220.5882$）。

## 7. L3 正文与源码获取指引

- zbMATH 权威书目索引：`https://zbmath.org/0041.01903`（收录于 *Atle Selberg Collected Papers*, Vol. I, Springer 1989）
- 本仓直接可复用 Lean 4 模块：[`FiniteSelbergKernelKit`](../../../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean)、[`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`SelbergApp`](../../../lean/GoldbachCircleToolkit/SelbergApp.lean)。
- 现代系统专著导读：[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md)、[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)、[`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md)（Ch. 3）。
- 版权提示：本仓仅提供严格非营利公益学术摘要与独立核查记录，绝不镜像版权原件。
