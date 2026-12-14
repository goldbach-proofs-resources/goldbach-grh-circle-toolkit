# Addition of prime numbers with powers of one and the same number (`linnik-1953-primes-powers-of-two`)

## 1. 元信息与适用定位

- **规范 ID**：`linnik-1953-primes-powers-of-two`
- **轨道 / 类型**：`classic` / `journal_paper`（俄文奠基长文，58 页）
- **作者与出处**：Yuri V. Linnik，*Matematicheskii Sbornik (N.S.)* 32(74), No. 1 (1953), 3–60（俄文题名：*О сложении простых чисел со степенями одного и того же числа*；承接 Linnik 1951 GRH 条件版 *Trudy Mat. Inst. Steklov.* 38, 152–169 · [`Zbl 0050.03001`](https://zbmath.org/0050.03001) · `MR0055767`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（哥德巴赫–林尼克问题的无条件奠基论文，开创了「二元圆法 + 2 的幂指数和 + 零点密度」范式；其未明示的绝对常数 $K$ 已被 [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md)、[`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md) 与 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 压至 $K = 8$ 无条件 / $K = 6$ GRH）
- **核心假设**：无条件（`unconditional`），阈值与 $K$ **非显式**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json) · [`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean)、[`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean)、[`RieszLinnikGRHKit`](../../../lean/GoldbachCircleToolkit/RieszLinnikGRHKit.lean)、[`TruncatedLinnikDirichletKit`](../../../lean/GoldbachCircleToolkit/TruncatedLinnikDirichletKit.lean)、[`LINNIK_GRH_ROADMAP`](../../research/LINNIK_GRH_ROADMAP.md)、[`ROMANOFF_2ADIC_CORE_GRH_BARRIERS`](../../research/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md)

## 2. 核心问题与一页导读

早在 1934 年 Romanoff 证明形如 $p + 2^k$ 的整数具有正下密度，但 Erdős (1950) 用覆盖同余系证明仍存在正密度的奇数无法表为 $p + 2^k$（例如小反例 $127$ 与 $149$）。为了绕开单纯二元哥猜 $N = p_1 + p_2$ 在圆法次弧上难以跨越的单对数缺口（[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)），Linnik 提出用极稀疏的指数级集合 $\{2^k\}$ 替代第三个素数：继 1951 年在 GRH 下首证之后，Linnik 在这篇 1953 年的 58 页巨作中，**完全无条件地证明了存在绝对常数 $K$，使得每个充分大偶数 $N$ 均可表为两素数与 $K$ 个 $2$ 的幂之和**（并推广至任意固定整数底数 $a \ge 2$）。由于 $2^k \le N$ 仅有 $L \asymp \log_2 N$ 个元素，这在密度意义上仅对二元哥猜施加了极微小的「对数维扰动」，却足以压制圆法次弧贡献并产出严格正的下界。

## 3. 可复用定理与引理清单

- **哥德巴赫–林尼克无条件主定理**：存在绝对常数 $K \in \mathbb{N}$，使得对一切充分大偶数 $N$，存在素数 $p_1, p_2$ 与正整数 $k_1, \dots, k_K$ 满足
  $$N = p_1 + p_2 + 2^{k_1} + 2^{k_2} + \cdots + 2^{k_K}.$$
  更一般地，对任意固定整数底数 $a \ge 2$，存在仅依赖于 $a$ 的常数 $K(a)$ 使充分大偶数（满足同余相容条件时）均可表为 $p_1 + p_2 + a^{k_1} + \cdots + a^{k_{K(a)}}$。
- **核心圆法积分与 2 的幂指数和**：记 $S(\alpha) = \sum_{p \le N} (\log p)\,e(p\alpha)$、$G(\alpha) = \sum_{1 \le k \le L} e(2^k \alpha)$（$L = \lfloor \log_2(N/c) \rfloor$），则加权表法数由
  $$R_K(N) = \int_0^1 S(\alpha)^2 G(\alpha)^K e(-N\alpha)\,d\alpha$$
  给出；关键在于借 $|G(\alpha)| \le \lambda L$（$\lambda < 1$）在次弧大水平集外的指数衰减 $\lambda^K L^K$，以及水平集 $\mathcal{E}(\lambda) = \{\alpha : |G(\alpha)| > \lambda L\}$ 的极小测度 $|\mathcal{E}(\lambda)| \ll N^{-E(\lambda)}$（由 $2^k$ 的二进制移位结构决定）吸收次弧的 $\int_0^1 |S(\alpha)|^2 d\alpha \sim N\log N$！
- **七十年 $K$ 值压缩路线图**：
  - Linnik (1953)：无条件存在 $K$ $\to$ Liu–Liu–Wang (1998)：$K = 54000$（无条件）、$K = 200$（GRH）$\to$ [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md)（无条件 $K = 13$，GRH $K = 7$）$\to$ [`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md)（GRH $K = 7$，Part II 无条件 $K = 8$）$\to$ [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)（GRH 突破 **$K = 6$**）。

## 4. 核心证明思路与形式化切入点

1. **为什么 $G(\alpha)^K$ 能打通次弧 `B09` 单对数缺口**：
   - 在单纯二元哥猜（$K = 0$）中，次弧上界 $\int_{\mathfrak{m}} |S(\alpha)|^2 d\alpha \le \int_0^1 |S(\alpha)|^2 d\alpha \sim N \log N$ 恰好比主项 $N\mathfrak{S}_2(N)$ 多一个 $\log N$ 因子；
   - 引入 $G(\alpha)^K$ 后，主项量级变为 $c_K N L^K$，而将次弧拆为「低值域 $|G(\alpha)| \le \lambda L$」与「高值域 $|G(\alpha)| > \lambda L$」：低值域直接节省指数衰减因子 $\lambda^K$，高值域因 $2^k$ 移位测度极小可由 $L^2$/大筛或零点密度控住，当 $K$ 充分大时 $\lambda^K$ 压垮主弧的 $C_1$ 常数损失，证得 $R_K(N) > 0$！
2. **本仓 Lean 4 完整工程生态**：
   - [`LinnikZeroDiagMajorantKit`](../../../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) 形式化了无对角线 Parseval 恒等式与偶/奇二进制指数和 $G_0, G_1$；
   - [`LinnikMechanism2Mod3Kit`](../../../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean) 专门刻画了 $\alpha = 1/3$ 处的精确模 $3$ 振荡（$\gamma_3(1) = -1/2$ 导致 $(-1/2)^K$ 随 $K$ 奇偶变号）；
   - [`RieszLinnikGRHKit`](../../../lean/GoldbachCircleToolkit/RieszLinnikGRHKit.lean)、[`TruncatedLinnikDirichletKit`](../../../lean/GoldbachCircleToolkit/TruncatedLinnikDirichletKit.lean)、[`LINNIK_GRH_ROADMAP`](../../research/LINNIK_GRH_ROADMAP.md) 与 [`ROMANOFF_2ADIC_CORE_GRH_BARRIERS`](../../research/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md) 系统梳理了当前向 $K \le 5$ 及亚幂次移位推进的全部 Lean 4 模块与障碍。

## 5. 已知勘误、边界局限与排雷警示

- **不能压低至 $K = 0$**：随着 $K$ 递减至 $K \le 5$，现有水平集测度界与 Romanoff 二进核障碍（见 [`ROMANOFF_2ADIC_CORE_GRH_BARRIERS`](../../research/ROMANOFF_2ADIC_CORE_GRH_BARRIERS.md)）迅速收紧；特别地，当 $K = 0$ 时完全退化为二元哥猜与 `B09` 单对数缺口。
- **指数下界 $k_i \ge 0$ vs $k_i \ge 1$ 的小偶数边界**：对于 $K = 2$，若要求 $k_i \ge 1$，最小可表数为 $2 + 2 + 2^1 + 2^1 = 8$，故 $2N = 6$ 不在覆盖范围内；若允许 $k_i \ge 0$（即包含 $2^0 = 1$），则 $6 = 2 + 2 + 1 + 1$ 亦被覆盖。形式化小偶数初值区间时须明示 $k_i$ 下界。
- **版权红线**：本仓仅维护非营利学术摘要、核查记录与官方书目指针，不镜像 1953 俄文原刊 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`Zbl 0050.03001` + `MR0055767` + 本仓 `LinnikZeroDiagMajorantKit` / `LINNIK_GRH_ROADMAP` 对照 + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §6）
- **核查范围声明**：本次核查基于 `Zbl 0050.03001` / `MR0055767` 官方书目元信息、后续经典论文（Heath-Brown–Puchta 2002、Pintz–Ruzsa 2003、Li–Liu 2026）与本仓 `LINNIK_GRH_ROADMAP` 对 Linnik 圆法框架的复核，以及 Python `verify_batch_6a.py` 对 Polignac 反例、小偶数 $K=2$ 表法及 $G_L(\alpha)$ 精确 Fourier 结构的独立断言验证，未对 1953 年俄文 58 页原刊执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 6]`）**：
  - **单素数 Romanoff/Polignac 反例验证**：精确验证奇数 $127$ 与 $149$ 对一切 $k \ge 0$ 均不能表为 $p + 2^k$（动机背景）；
  - **小偶数 $K = 2$ 表法验证**：验证全体偶数 $6 \le 2N \le 2000$ 均可表为 $p_1 + p_2 + 2^a + 2^b$（$a, b \ge 0$），且全体偶数 $8 \le 2N \le 2000$ 均可表为 $p_1 + p_2 + 2^a + 2^b$（$a, b \ge 1$），同时验证 $2N = 6$ 为 $k \ge 1$ 时的精确失败边界；
  - **$G_L(\alpha) = \sum_{k=1}^{L} e(2^k \alpha)$ 精确 Fourier 与模 3 机制（$L = 10,\; M = 2^{11} = 2048$）**：
    - 零频峰值 $G_{10}(0) = 10.0$、全网格最大模长 $= 10.0$；
    - 离散 Parseval 精确恒等式 $\frac{1}{M}\sum_{j=0}^{M-1} |G_{10}(j/M)|^2 = 10.000000 = L$（误差 $< 10^{-9}$）；
    - 模 3 频点 $\alpha = 1/3$ 精确求值 $G_{10}(1/3) = -5.0 = -L/2$（实值，虚部 $< 10^{-11}$），对应精确有理变号因子 $\gamma_3(1)^K = (-1/2)^K$：$K = 6 \mapsto +1/64$、$K = 7 \mapsto -1/128$、$K = 8 \mapsto +1/256$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 绝对常数 $K$ 对一切充分大偶数一致有效；
  - `log_and_boundary_terms`: `PASS` — $L \asymp \log_2 N$ 使主项 $N L^K$ 与次弧衰减 $\lambda^K$ 精准配平；
  - `sign_and_parity`: `PASS` — 清晰核对 $\alpha = 1/3$ 处 $(-1/2)^K$ 的奇偶变号效应；
  - `effectiveness_clarity`: `CAVEAT` — 原文未给出显式 $K$ 或阈值 $N_0$；
  - `circularity_hidden_assumptions`: `PASS` — 1953 版完全无条件（去除了 1951 版的 GRH 假设）；
  - `scaling_edge_cases`: `PASS` — 明确区分 $k_i \ge 0$ 与 $k_i \ge 1$ 的小偶数边界 $2N = 6$ vs $8$；
  - `citation_and_errata`: `PASS` — 清晰区分 1951 Steklov GRH 版与 1953 Mat. Sb. 无条件版；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §6 全部 Fourier 与表法断言零误差通过。

## 7. L3 正文与源码获取指引

- 官方书目索引：zbMATH `https://zbmath.org/0050.03001` · MathSciNet `https://mathscinet.ams.org/mathscinet-getitem?mr=0055767`
- 现代核心后续文献与本仓文档：[`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md)、[`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md)、[`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)、[`LINNIK_GRH_ROADMAP`](../../research/LINNIK_GRH_ROADMAP.md)。
- 版权提示：请通过机构图书馆或正版渠道查阅原文，本仓仅提供非营利学术导航。
