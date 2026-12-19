# Selberg's sieve with weights (`richert-1969-selberg-sieve-weights`)

## 1. 元信息与适用定位

- **规范 ID**：`richert-1969-selberg-sieve-weights`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Hans-Egon Richert，*Mathematika* 16(1) (1969), 1–22（`DOI: 10.1112/s0025579300004563` · `OpenAlex: W2031967080`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（Richert 对数加权筛奠基之作，精确证出 $n^2 + 1 = P_3$ 与 $2N = p + P_3$，并铸就陈景润 1973 年 $1+2$ 证明的核心权重工具；注意事项为纯 Richert 权重在 $\theta = 1/2$ 下临界阈值为 $2 + \frac{\log 4}{\log 3} \approx 3.2619 > 3$，必须叠加陈氏转换才能跨入 $P_2$，且引用 Bombieri–Vinogradov 导致常数非有效）
- **核心假设**：无条件（`unconditional`）；因调用 Bombieri–Vinogradov，隐含常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B04-eh-parity-shrink` · `SelbergSieveKit`、`SelbergSieveWheelKit`、`FiniteSelbergKernelKit`、`BuchstabLevelKit`、`PARITY_BARRIERS_AND_2026_ROUTES`

## 2. 核心问题与一页导读

为了在筛法奇偶性障碍（[`selberg-1950-general-sieve-parity`](./selberg-1950-general-sieve-parity.md)）的刚性限制下尽可能压缩殆素数 $P_r$（素因子重数之和 $\Omega(n) \le r$）的阶数 $r$，Kuhn (1941) 首先在 Brun 筛中引入了分步阶梯权重，而王元、潘承洞与 Buchstab 等人逐步将其与 Selberg 筛和 Bombieri–Vinogradov 定理结合。1969 年，Hans-Egon Richert 在 *Mathematika* 发表这篇 22 页经典论文，提出了极具优雅性与威力的新型**对数加权筛（Richert logarithmic weighted sieve）**：不再对落在区间 $[z, y)$ 内的素因子给予生硬的常数惩罚，而是按素因子对数大小线性递减地扣分：
$$w(n) = 1 - \frac{1}{\Lambda} \sum_{\substack{p \mid n \\ z \le p < y}} \left(1 - \frac{\log p}{\log y}\right).$$

这一光滑对数权把「待筛数 $n \le x$ 的素因子个数控制」直接转化为一条一行即证的代数不等式 $\Omega(n) < \Lambda + \frac{\log x}{\log y}$，极大地简化并强化了殆素数下界证明：Richert 一步无条件证出 $n^2 + 1 = P_3$（无穷多次）、$p + 2 = P_3$（无穷多次）与 $2N = p + P_3$（充分大偶数），并为陈景润 (1973) 借助转换原理一举攻克哥德巴赫 $1+2$（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）提供了直接可用的加权筛引擎。

## 3. 核心定理、边界与定量结果

- **Richert 对数权重与 $P_r$ 认证不等式**：设 $1 < z < y \le x$（记 $z = x^{1/v},\; y = x^{1/u}$，$u < v$）且 $\Lambda > 0$。对任意无平方因子（或不含 $p^2 \mid n,\; p \ge z$）且 $z$-粗糙（所有素因子 $p \ge z$）的整数 $n \le x$，定义
  $$w(n) = 1 - \frac{1}{\Lambda} \sum_{\substack{p \mid n \\ z \le p < y}} \left(1 - \frac{\log p}{\log y}\right).$$
  由于当 $p \ge y$ 时 $1 - \frac{\log p}{\log y} \le 0$，故
  $$\sum_{\substack{p \mid n \\ z \le p < y}} \left(1 - \frac{\log p}{\log y}\right) \ge \sum_{p \mid n} \left(1 - \frac{\log p}{\log y}\right) = \Omega(n) - \frac{\log n}{\log y} \ge \Omega(n) - u.$$
  因此，只要 $w(n) > 0$，必有
  $$\Omega(n) < u + \Lambda.$$
  特别地，取 $\Lambda = 1$ 时，$u = 3$（$y = x^{1/3}$）强制一切 $w(n) > 0$ 的无平方 $z$-粗糙数皆为 $P_3$；$u = 2$（$y = x^{1/2}$）则强制其皆为 $P_2$。
- **线性筛加权下界与临界阈值（Richert 1969 Theorem 1 & 2）**：对分布水平 $D = x^\theta$ 的一维线性筛，记 $y = D^{1/u_0},\; z = D^{1/v_0}$（故 $u = u_0 / \theta$）。结合 Jurkat–Richert 线性筛主项函数 $f(s), F(s)$，加权筛和 $W(\mathcal{A}, \mathcal{P}, z, y) = \sum_{n \in \mathcal{A},\, (n, P(z))=1} w(n)$ 的正下界化归为
  $$f(v_0) - \frac{1}{\Lambda} \int_{u_0}^{v_0} F\!\left(v_0 - \frac{v_0}{t}\right) \left(1 - \frac{u_0}{t}\right) \frac{dt}{t} > 0.$$
  取经典最优基准 $v_0 = 4,\; u_0 = 1$（即 $y = D,\; z = D^{1/4}$），利用 $f(4) = \frac{e^\gamma \log 3}{2}$ 与 $F(4 - 4/t) = \frac{2e^\gamma t}{4(t-1)}$（$t \in (1, 4]$），被积函数精确化简为 $\frac{1}{t}$，积分恰为 $\int_1^4 \frac{dt}{t} = \log 4$，导出临界条件：
  $$\Lambda > \frac{\log 4}{\log 3} \approx 1.261860, \qquad \Omega(n) < \frac{1}{\theta} + \frac{\log 4}{\log 3}.$$
  - **在 $\theta = 1/2$ 处**（$n^2 + 1$ 的 $D = X^{1-\varepsilon} = (X^2)^{1/2-\varepsilon/2}$，以及 $N - p$ 与 $p + 2$ 的 Bombieri–Vinogradov $\theta = 1/2$）：临界值精确为
    $$2 + \frac{\log 4}{\log 3} \approx 3.261860 < 4 \implies P_3!$$
    由此无条件证明 $n^2 + 1 = P_3$（无穷多 $n$）、$p + 2 = P_3$（无穷多素数 $p$）及 $2N = p + P_3$（所有充分大偶数）。
  - **在全强度 Elliott–Halberstam（$\theta = 1$）处**：临界值降至 $1 + \frac{\log 4}{\log 3} \approx 2.261860 < 3 \implies P_2$，仍严格大于 $2$ 而无法触及 $P_1$（再次印证奇偶壁垒）。

## 4. 关键方法机制与本仓工具库衔接

1. **从 Richert 1969 到陈景润 1973（$1+2$）的精确接力**：上述 $3.26186 > 3$ 清晰量化了纯 Richert 权在 $\theta = 1/2$ 下距离 $P_2$ 仅差最后 `0.2619`！陈景润（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）正是沿用 Richert 对数加权筛（并调整权系数与双区间参数），把多余的三素数乘积 $p_1 p_2 p_3$（位于特定中段区间）通过**转换原理（switching）**反转为对素数变量 $p = 2N - p_1 p_2 p_3$ 的上界筛，一举把损耗压到 $0$ 以下，实现 $2N = p + P_2$（$1+2$）。之后 [`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) 第 9–11 章将本文完整体系化为标准教材，而 Greaves 与 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 则发展出更精细的非线性加权筛。
2. **与本仓工具模块的衔接**：
   - `SelbergSieveKit`、`SelbergSieveWheelKit`、`FiniteSelbergKernelKit` 提供底层 Selberg 上界筛核；
   - `BuchstabLevelKit` 形式化了 Buchstab 迭代与筛水平分配，与 Richert 对数权中的 $(u_0, v_0)$ 积分核算直接对应；
   - `PARITY_BARRIERS_AND_2026_ROUTES` 与 `B01-rough-pigeonhole`、`B04-eh-parity-shrink` 记录了加权筛在 $\theta = 1/2$ 与 $\theta = 1$ 处的奇偶边界。

## 5. 已知勘误、边界局限与排雷警示

- **勿将 Richert (1969) 与 Chen (1973) 成果混为一谈**：Richert (1969) 靠纯对数加权筛无条件证出的是 $n^2 + 1 = P_3$、$p + 2 = P_3$ 与 $2N = p + P_3$（因 $2 + \frac{\log 4}{\log 3} \approx 3.2619 > 3$）；将 $2N = p + P_2$（$1+2$）与 $p + 2 = P_2$ 推向成功的决定性额外一步是陈景润的转换原理（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)），而 $n^2 + 1 = P_2$ 则由 Iwaniec (1978) 借助双线性余项完成。
- **平方因子例外项必须单独剔除**：不等式 $\sum_{p \mid n,\, p \ge z}(1 - \frac{\log p}{\log y}) \ge \Omega(n) - u$ 严格假设 $n$ 不含 $p^2$（$p \ge z$）因子；若 $p^2 \mid n$，因为对数权仅按**互异**素因子 $p \mid n$ 求和，会漏扣重数，因此必须在筛和外单独扣减 $\sum_{p \ge z} |\mathcal{A}_{p^2}| = O(x / z)$（这要求 $z$ 不能过小）。
- **非有效性**：面向 $N - p$ 与 $p + 2$ 的应用依赖 Bombieri–Vinogradov 定理（经 Siegel–Walfisz 带来非有效常数）；显式化的陈氏定理需参考 [`yamada-2015-explicit-chen`](./yamada-2015-explicit-chen.md) 与 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1112/s0025579300004563` · `OpenAlex: W2031967080` + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §4 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/Mathematika 实时核验书目元信息（`W2031967080`，被引 85 次）、[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) Ch. 9 对 Richert 权重体系的交叉核对，以及纯标准库 Python 对 Richert 对数权重 $w(n)$ 在 $n \le 2{,}000$ 上的全量无平方数校验与临界积分的精确复算；未对 1969 年印刷 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 4]`）**：
  - **权重 $P_3$ 认证检验**：在 $n \le 2{,}000$ 上取 $(z, y) = (x^{1/10}, x^{1/3})$（$v = 10, u = 3, \Lambda = 1$），对全部无平方 $z$-粗糙整数计算 $w(n) = 1 - \sum_{p \mid n,\, z \le p < y}(1 - \frac{\log p}{\log y})$，共筛得 `805` 个 $w(n) > 0$ 的整数，其素因子重数最大值精确为 $\max \Omega(n) = 3$（100% 为 $P_3$，零反例）；
  - **权重 $P_2$ 认证检验**：改取 $(z, y) = (x^{1/8}, x^{1/2})$（$v = 8, u = 2, \Lambda = 1$），共筛得 `693` 个 $w(n) > 0$ 的无平方 $z$-粗糙整数，其素因子重数最大值精确为 $\max \Omega(n) = 2$（100% 为 $P_2$，零反例）；
  - **解析临界阈值核验**：复化 Simpson 积分校验 $\int_1^4 \frac{dt}{t} = \log 4$（误差 $< 10^{-11}$）及一般 $u_0 = 1.5$ 部分分式闭式积分 $u_0\log(4/u_0) + (1-u_0)\log(3/(u_0-1))$（误差 $< 10^{-10}$），精确确认 $\theta = 1/2$ 处临界值 $2 + \frac{\log 4}{\log 3} = 3.2619 \in (3, 4)$（证得 $P_3$、需陈氏转换才能下探 $P_2$），而 $\theta = 1$（EH）处为 $2.2619 \in (2, 3)$（仅达 $P_2$）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 权重不等式对全部无平方 $z$-粗糙整数一致成立；
  - `log_and_boundary_terms`: `PASS` — $z < y \le D$ 与 $p \ge y$ 自动负项截断逻辑严密；
  - `sign_and_parity`: `CAVEAT` — 受限于奇偶壁垒（$\theta=1/2$ 止于 $3.2619 \to P_3$，$\theta=1$ 止于 $2.2619 \to P_2$）；
  - `effectiveness_clarity`: `CAVEAT` — 调用 Bombieri–Vinogradov 导致隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件加权筛理论；
  - `scaling_edge_cases`: `PASS` — 验证 $u_0 = 1.0$ 与 $u_0 = 1.5$ 及 $p^2$ 平方因子剔除边界；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §4 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / *Mathematika*）：`https://doi.org/10.1112/s0025579300004563`
- OpenAlex 书目记录：`https://openalex.org/W2031967080`
- 关联专著与后续文献：[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) · [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) · [`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md) · [`selberg-1950-general-sieve-parity`](./selberg-1950-general-sieve-parity.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
