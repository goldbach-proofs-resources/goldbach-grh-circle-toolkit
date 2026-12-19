# Primes and powers of 2 (`gallagher-1975-primes-powers-two`)

## 1. 元信息与适用定位

- **规范 ID**：`gallagher-1975-primes-powers-two`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Patrick X. Gallagher，*Inventiones mathematicae* 29(2) (1975), 125–142（`DOI: 10.1007/bf01390190` · `OpenAlex: W1972958674`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（哥德巴赫–林尼克谱系承上启下的 18 页典范：大幅简化 [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) 的无条件证明，并定量确立奇数表为 $p + 2^{v_1} + \dots + 2^{v_K}$ 的密度随 $K$ 指数逼近 $1$；注意事项为原文仍未计算显式数值 $K$，现代纪录已推进至 $K = 8$ 无条件与 $K = 6$ GRH）
- **核心假设**：无条件（`unconditional`）；存在性常数 $K$ 非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap` · `LINNIK_GRH_ROADMAP`、`LinnikMechanism2Mod3Kit`、`LinnikZeroDiagMajorantKit`、`RieszLinnikGRHKit`、`ROMANOFF_2ADIC_CORE_GRH_BARRIERS`

## 2. 核心问题与一页导读

Romanoff (1934) 证明了形如 $p + 2^k$ 的整数具有正下密度，而 Erdős (1950) 利用覆盖同余系证明了存在正密度的奇数永不可表为 $p + 2^k$；另一方面，Linnik 在 [`linnik-1951-primes-powers-two`](./linnik-1951-primes-powers-two.md)（GRH）与 [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md)（无条件，长达 58 页）中证明了一切充分大偶数可表为两素数加 $K$ 个 $2$ 的幂之和。1975 年，Patrick X. Gallagher 在 *Inventiones mathematicae* 上发表了这篇仅 18 页的明晰杰作，完成了两项里程碑式的推进：

第一，对于单个素数加 $K$ 个 $2$ 的幂 $n = p + 2^{v_1} + \dots + 2^{v_K}$，Gallagher 证明了可表奇数的下密度在 $K \to \infty$ 时以定量指数速率逼近 $1$（把 Romanoff 的正密度定理推广到「几乎所有奇数」，从而彻底规避 Erdős 覆盖系在 $K = 1$ 处的阻塞）；第二，借助自己 1970 年创立的大筛法零点密度与素数和估计（[`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md)），给出了 Linnik 无条件定理（$2N = p_1 + p_2 + 2^{v_1} + \dots + 2^{v_K}$）的一套极大简化且结构透明的新证明，直接架起了通向 [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) 与 [`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md) 显式小 $K$ 革命的桥梁。

## 3. 核心定理、边界与定量结果

- **Theorem 1（奇数表为 $p + 2^{v_1} + \dots + 2^{v_K}$ 的定量密度逼近 $1$）**：记 $d_K$ 为可表为 $p + 2^{v_1} + \dots + 2^{v_K}$（$p$ 为素数，$v_j \ge 1$）的奇数在全体奇数中的渐近下密度，则随着 $K$ 增大，例外奇数的上密度 $1 - d_K$ 快速指数衰减至 $0$：
  $$1 - d_K \ll e^{-c K} \xrightarrow{K \to \infty} 0 \qquad (\text{具体而言 } \lim_{K \to \infty} d_K = 1).$$
  - 与 $K = 1$（Romanoff 情形）对比：全体整数中 $p + 2^k$ 的渐近密度约 $0.434$（偶数除 $2 + 2^k$ 外无法表示，奇数中因 Erdős 覆盖系约留有 $> 10\%$ 例外）；只要增加 $K$，覆盖系阻碍迅速崩解。
- **Theorem 2（Linnik 无条件定理的 Gallagher 极简新证）**：存在绝对常数 $K$，使一切充分大偶数 $2N$ 均可表为
  $$2N = p_1 + p_2 + 2^{v_1} + \dots + 2^{v_K},$$
  且表示数满足预期主项阶 $\gg N (\log N)^{K - 2}$。
- **稀疏指数和 $G(\alpha)$ 的测度与 $L^{2K}$ 指数衰减机制**：对 $G_L(\alpha) = \sum_{v=1}^L e(2^v \alpha)$，Gallagher 建立了大值集合测度的定量上界：对任意 $\lambda \in (0, 1)$，集合 $\{\alpha \in [0, 1] : |G_L(\alpha)| \ge \lambda L\}$ 的测度按 $N^{-c(\lambda)}$ 幂次收缩；进而在任意非零有理频率或次弧上，$|G_L(\alpha)/L|^K$（例如在 $\alpha = 1/3$ 处精确为 $2^{-K}$）随 $K$ 呈严格指数衰减，一举压制圆法次弧误差。

## 4. 关键方法机制与本仓工具库衔接

1. **Gallagher (1970) 零点密度 + 稀疏和测度估计的黄金组合**：
   - 主弧端直接调用 [`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md) 的大筛法零点密度定理与 Deuring–Heilbronn 排斥，免去了 Linnik (1953) 冗长的原初色散构造，把主弧长度扩张到 $Q = N^\delta$ 仍可精确掌控（兼顾可能存在的实 Siegel 零点）；
   - 次弧端把素数和的 $L^2$ Parseval 能量与 $|G_L(\alpha)|^K$ 的大值水平集分解结合，利用指数因子 $\lambda^K$ 吸收主弧扩展和 Siegel 零点带来的全部常数损失。
   - 后续 [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) 正是在 Gallagher 本套框架下引入复矩 $\int |G_L(\alpha)|^\kappa d\alpha$ 精细优化，将无条件 $K$ 猛降至 $13$（GRH $7$）。
2. **与本仓 Linnik 工具链的衔接**：
   - `LINNIK_GRH_ROADMAP` 与 `ROMANOFF_2ADIC_CORE_GRH_BARRIERS` 对应本文的 Romanoff $2$-adic 局部密度与 Linnik 圆法压榨主线；
   - `LinnikMechanism2Mod3Kit`、`LinnikZeroDiagMajorantKit` 与 `RieszLinnikGRHKit` 形式化了小 $K$ 压榨中的模 $3$ 震荡核、对角大优与 Riesz 加权分解。

## 5. 已知勘误、边界局限与排雷警示

- **常数非显式且早已被大幅刷新**：Gallagher (1975) 重在证明结构的极大简化与密度逼近 $1$ 的定量机制，并未计算具体数值 $K$（`constants_effective: false`）；现代显式纪录为无条件 $K = 8$（Pintz–Ruzsa 2020）与 GRH $K = 6$（[`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)）。
- **Siegel 零点导致的非有效性**：由于本文采用无条件零点密度与 Deuring–Heilbronn 排斥处理可能存在的实例外零点，阈值 $N_0$ 与主项下界常数均为非有效。
- **有限尺度经验与渐近覆盖系效应的差异**：在 $n \le 20{,}000$ 的小尺度测试中，由于小整数处素数密度偏高（$\pi(X)/(X/\log X) \approx 1.12$），$K = 1$ 已覆盖 `94.08%` 奇数（全整数占比 `0.4711`）且 $K = 2$ 在 $[1001, 20000]$ 上已零例外；但这并不意味着大 $N$ 下 $K = 2$ 无例外（事实上 Erdős 覆盖系在极大尺度下对 $K = 1$ 留下正密度例外，且大尺度小 $K$ 的全覆盖仍为困难公开问题）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1007/bf01390190` · `OpenAlex: W1972958674` + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §2 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/Springer 实时核验书目元信息（`W1972958674`，被引 82 次）、与 [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) / [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) 谱系的交叉复核，以及纯标准库 Python 对 Romanoff 覆盖密度、$K = 1 \to 2$ 奇数覆盖跃升与 $G_{12}(\alpha)$ 非零频 $L^{2K}$ 指数衰减的独立数值验证；未对 1975 年印刷 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 2 & 8]`）**：
  - **Romanoff $K = 1$ 正密度实测**：在 $n \le 20{,}000$ 上，$p + 2^k$（$k \ge 1$）覆盖全整数比例为 `0.4711`（严格 $> 0.40$，渐近 Romanoff 常数 $\approx 0.434$），奇数覆盖率 `0.9408`；
  - **$K = 1 \to K = 2$ 覆盖跃升**：在奇数区间 $[1001, 20000]$（共 `9,500` 个奇数）上，未覆盖奇数个数从 $K = 1$ 时的 `573` 个（`6.03%`）骤降至 $K = 2$ 时的 **`0` 个**（`100%` 覆盖）；
  - **指数和 $G_L(\alpha)$ 严格指数衰减机制**：对 $L = 12$ 精确验证 $G_{12}(1/3) = -6$，故 $|G_{12}(1/3)/L|^K = 2^{-K}$（对 $K = 1..6$ 误差 `< 1e-12`）；在模 $M = 105 = 3 \times 5 \times 7$ 全部非零频率 $m \in [1, 104]$ 上测得最大幅值比 $\rho_{\max} = 0.5000$，非零频 $L^{2K}$ 均值随 $K = 1 \to 6$ 从 `0.0745` 严格按 $\le \rho_{\max}^2 = 0.25$ 指数衰减至 `3.04e-05`；
  - **Linnik $K = 2$ 偶数全覆盖**：全部 `9,997` 个偶数 $8 \le 2n \le 20{,}000$ 均可表为 $p_1 + p_2 + 2^a + 2^b$（`0` 反例）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 奇数下密度逼近 $1$ 与充分大偶数表示定理的量化陈述严谨；
  - `log_and_boundary_terms`: `PASS` — $L = \lfloor \log_2(N/K) \rfloor$ 与小整数偏移边界清晰；
  - `sign_and_parity`: `PASS` — 奇偶约束与 $G_L(1/3) = -L/2$ 精确符号核验无误；
  - `effectiveness_clarity`: `CAVEAT` — 原文未计算显式数值 $K$，且无条件 Siegel 零点处理含非有效常数；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件证明，依赖自洽的 Gallagher (1970) 大筛法零点密度；
  - `scaling_edge_cases`: `PASS` — $K = 1$ Erdős 例外与小/大 $K$ 衰减尺度边界清楚；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §2 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（Springer *Inventiones mathematicae*）：`https://doi.org/10.1007/bf01390190`
- OpenAlex 书目记录：`https://openalex.org/W1972958674`
- 关联上下游文献：[`linnik-1951-primes-powers-two`](./linnik-1951-primes-powers-two.md) · [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) · [`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md) · [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) · [`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md) · [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
