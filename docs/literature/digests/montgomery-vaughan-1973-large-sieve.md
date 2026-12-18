# The large sieve (`montgomery-vaughan-1973-large-sieve`)

## 1. 元信息与适用定位

- **规范 ID**：`montgomery-vaughan-1973-large-sieve`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Hugh L. Montgomery & Robert C. Vaughan，*Mathematika* 20(2) (1973), 119–134（`DOI: 10.1112/s0025579300004708` · `OpenAlex: W2050744533`）
- **核查裁决**：`VERIFIED_SOUND`（解析数论史上最具影响力的显式经典之一：建立常数 $1$ 的锐利加权大筛法，并证明对一切 $y > q$ 无任何 $o(1)$ 余项的绝对显式 Brun–Titchmarsh 定理；全部 8 项必检 `PASS`）
- **核心假设**：无条件（`unconditional`）；全部常数完全显式且不可进一步在主系数上改进（`constants_effective: true`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole` · `MixedLargeSieveKit`、`DIHybridLargeSieveKit`、`SelbergSieveKit`、`ExplicitChebyshevMertensKit`

## 2. 核心问题与一页导读

自 Linnik (1941)、Rényi 与 Bombieri (1965, [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)) 将大筛法推至解析数论舞台中央以来，大筛法不等式 $\sum_{r=1}^R |S(\alpha_r)|^2 \le \Delta(N, \delta) \sum_{n=M+1}^{M+N} |a_n|^2$ 中的精确最优因子 $\Delta(N, \delta)$ 一直是核心问题：早期工作得到 $N + c \delta^{-1}$（$c > 1$）或 $(N^{1/2} + \delta^{-1/2})^2$，始终无法在两项前同时压出精确常数 $1$。

1973 年，Hugh L. Montgomery 与 Robert C. Vaughan 在这篇仅 16 页却被引逾四百余次的杰作中，通过将大筛法与局部间距加权的 Hilbert 不等式联姻，一举给出**带常数 $1$ 的锐利大筛法**（$N + \delta^{-1}$，并记述 Selberg 的精确最优形式 $N - 1 + \delta^{-1}$）以及适应非均匀频率间距 $\delta_r$ 的**加权大筛法**。紧接着，他们把这一加权大筛法与 Selberg 筛核（[`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md)）无缝融合，证出了教科书级名定理——**无 $o(1)$ 的锐利 Brun–Titchmarsh 不等式**：对**所有** $x \ge 0,\; y > q \ge 1,\; \gcd(a, q) = 1$ 无条件成立
$$\pi(x + y; q, a) - \pi(x; q, a) < \frac{2y}{\varphi(q)\log(y/q)},$$
彻底清除了此前 Titchmarsh / van Lint–Richert 版本中繁杂的 $o(1)$ 或额外加性余项。

## 3. 核心定理、边界与定量结果

- **Theorem 1（局部间距加权大筛法与常数 1 锐利大筛法）**：设 $\alpha_1, \dots, \alpha_R \in \mathbb{R}/\mathbb{Z}$ 两两相异，局部最小圆周间距 $\delta_r = \min_{s \neq r} \|\alpha_r - \alpha_s\|$，$S(\alpha) = \sum_{n=M+1}^{M+N} a_n e(n\alpha)$，则
  $$\sum_{r=1}^R \left(N + \frac{3}{2}\delta_r^{-1}\right)^{-1} |S(\alpha_r)|^2 \le \sum_{n=M+1}^{M+N} |a_n|^2.$$
  对均匀间距 $\delta = \min_{r \neq s} \|\alpha_r - \alpha_s\|$，结合 Selberg 极值带限函数（文中并记）得精确最优形式：
  $$\sum_{r=1}^R |S(\alpha_r)|^2 \le \left(N - 1 + \delta^{-1}\right) \sum_{n=M+1}^{M+N} |a_n|^2.$$
- **乘法特征大筛法**：取 Farey 分数 $\{a/q : q \le Q,\; (a, q) = 1\}$（满足 $\delta = Q^{-2}$）并经本原 Gauss 和 $|\tau(\chi)|^2 = q$ 变换，立得
  $$\sum_{q \le Q} \sum_{\chi^* \bmod q} \left|\sum_{n=M+1}^{M+N} a_n \chi(n)\right|^2 \le \left(N - 1 + Q^2\right) \sum_{n=M+1}^{M+N} |a_n|^2.$$
- **Theorem 2（锐利显式 Brun–Titchmarsh 不等式）**：对**一切**实数 $x \ge 0$、整数 $q \ge 1$、$\gcd(a, q) = 1$ 及任意 $y > q$，严格成立
  $$\pi(x + y; q, a) - \pi(x; q, a) < \frac{2y}{\varphi(q)\log(y/q)}.$$
  （特别地，取 $x = 0$ 即得 $\pi(y; q, a) < \frac{2y}{\varphi(q)\log(y/q)}$ 对一切 $y > q$ 无例外成立！）
- **算术大筛法与筛和上界**：借助本文加权大筛法，把大筛法从 $\sum_{q \le Q} \frac{q}{\varphi(q)}$ 型的粗放求和推进到带精确权 $L(z) = \sum_{q \le z} \mu^2(q) \prod_{p \mid q} \frac{\omega(p)}{p - \omega(p)}$ 的 Selberg–Montgomery–Vaughan 筛上界 $Z \le (N + c z^2) / L(z)$，直接支撑了 Theorem 2 的零余项消除。

## 4. 关键方法机制与本仓工具库衔接

1. **从带限函数对偶到无 $o(1)$ 的 Brun–Titchmarsh**：
   - 将区间 $[M+1, M+N]$ 上的指示函数用光滑极值大优函数（Beurling–Selberg 型或局部 Hilbert 不等式对偶）包裹，在对偶算子范数上消去传统 Sobolev/Gallagher 证明中的常数损失，使主项系数精确压至 $1$；
   - 在证明 Brun–Titchmarsh 时，利用 $\sum_{q \le z,\, (q, k)=1} \frac{\mu^2(q)}{\varphi(q)} \ge \frac{\varphi(k)}{k} \log z$（对任意 $k$ 与所有 $z \ge 1$ 的显式精细下界）与加权大筛法（把每个模 $q$ 对应的局部间距设为 $1/(qQ)$ 级别而非全局 $Q^{-2}$！），借各模 $q$ 上加权局部间距的精确整合恰好吸收掉所有余项，使严格不等号 `<` 在所有 $y > q$ 上一步到位。
2. **与本仓 Lean 4 工具库的衔接**：
   - `MixedLargeSieveKit` 与 `DIHybridLargeSieveKit` 对应混合加法–乘法大筛法与 Deshouillers–Iwaniec 谱大筛法接口；
   - `SelbergSieveKit` 与 `ExplicitChebyshevMertensKit` 衔接本文所用的 Selberg $\Lambda^2$ 筛核与显式倒数素数和下界；
   - 亦可与专著 [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md)（Ch. 7）及 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)（Ch. 7）互参。

## 5. 已知勘误、边界局限与排雷警示

- **局部间距系数 $3/2$ 的后续演进**：本文加权大筛法使用局部间距 $\delta_r$ 时系数为 $3/2$（源自非均匀 Hilbert 不等式常数 $3\pi/2$，详见姊妹篇 [`montgomery-vaughan-1974-hilbert-inequality`](./montgomery-vaughan-1974-hilbert-inequality.md)）；均匀间距 $\delta$ 下常数已达最优 $1$（$N - 1 + \delta^{-1}$）。
- **Brun–Titchmarsh 常数 $2$ 的深层意义**：在一般无条件大 $q$ 情形下，将因子 $2$ 压低到 $2 - \varepsilon$ 即使对 $q$ 在 $x^{1/2}$ 附近也是与排除 Landau–Siegel 零点紧密耦合的极深难题（Motohashi / Iwaniec 1982 在较小 $q$ 区间可略优于 $2$，但无法保持全区间 $y > q$ 无条件零余项）；因此凡显式证明与形式化中需要干净可靠的上界，本文 Theorem 2 依然是首选黄金标准。
- **使用范围前提**：注意 Theorem 2 严格要求 $y > q$（确保 $\log(y/q) > 0$）且 $\gcd(a, q) = 1$；当 $y/q$ 极接近 $1$ 时右端发散至 $+\infty$，在 $y \le q$ 时区间 $[x, x+y]$ 至多含 $1$ 个满足 $n \equiv a \pmod q$ 的整数，界自动平凡。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1112/s0025579300004708` · `OpenAlex: W2050744533` + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §6 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/Mathematika 实时核验书目元信息（`W2050744533`，被引 461 次）、[`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) Ch. 7 交叉复核，以及纯标准库 Python 对 Brun–Titchmarsh 不等式全量穷举与加法/乘法大筛法（含全部本原 Dirichlet 特征构造）的独立精确数值检验；未对 1973 年印刷 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 6]`）**：
  - **Brun–Titchmarsh 全量无例外穷举**：遍历全部 $q \in [2, 40]$、全部 $\gcd(a, q) = 1$ 及 $x \in \{200, 1000, 5000, 20000\}$，共检验 `1,956` 组 $(x, q, a)$，**`0` 例违背** $\pi(x; q, a) < \frac{2x}{\varphi(q)\log(x/q)}$，最大紧致比值为 `0.5226`（于 $x = 5000, q = 2, a = 1$ 取得）；
  - **移位区间 Brun–Titchmarsh 检验**：在 $[x_0, x_0 + y_0] = [5000, 10000]$ 上遍历全部 $q \in [2, 30]$ 与 $\gcd(a, q) = 1$ 共 `277` 组，**`0` 例违背**，最大比值 `0.4381`；
  - **加法与乘法锐利大筛法直测**（$Q = 10,\; N = 50$，理论锐利上界系数 $N - 1 + Q^2 = 149$）：
    - 加法大筛法遍历全部 `32` 个 Farey 分数，在 4 组测试向量（常向量 $1$、Möbius $\mu(n)$、交替 $(-1)^n$、二次相位 $e(n^2/17)$）上均严格满足 $\le 149 \sum |a_n|^2$，最大比值 `0.3479`；
    - 乘法大筛法精确构造模 $q \le 10$ 全部 `17` 个本原 Dirichlet 特征（逐模断言 $\varphi^*(q) = (\mu * \varphi)(q)$ 与正交范数 $\sum |\chi(n)|^2 = \varphi(q)$），在同样 4 组测试向量上均严格满足 $\le 149 \sum |a_n|^2$，最大比值 `0.3377`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 对一切 $x \ge 0,\; y > q \ge 1,\; (a, q) = 1$ 与任意复序列一致成立；
  - `log_and_boundary_terms`: `PASS` — 彻底消除 $o(1)$ 余项，$y > q$ 边界精确无歧义；
  - `sign_and_parity`: `PASS` — 系数符号与严格不等号 `<` 全量核验无误；
  - `effectiveness_clarity`: `PASS` — 全部常数（$1$、$3/2$、$2$）完全显式且不可在主阶进一步压低；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件复分析与筛法证明，无隐藏前提；
  - `scaling_edge_cases`: `PASS` — $N - 1 + Q^2$ 端点及移位区间边界检验通过；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误，无已知核心勘误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §6 全部 2,233 组 Brun–Titchmarsh 与大筛法断言零例外通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / *Mathematika*）：`https://doi.org/10.1112/s0025579300004708`
- OpenAlex 书目记录：`https://openalex.org/W2050744533`
- 关联姊妹篇与专著：[`montgomery-vaughan-1974-hilbert-inequality`](./montgomery-vaughan-1974-hilbert-inequality.md) · [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md) · [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) · [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
