# Primes in arithmetic progressions to large moduli III: Uniform residue classes (`maynard-2025-primes-large-moduli-iii`)

## 1. 元信息与适用定位

- **规范 ID**：`maynard-2025-primes-large-moduli-iii`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：James Maynard，*Memoirs of the American Mathematical Society* **306**(1544) (2025)（DOI: `10.1090/memo/1544`，2025-01-24；预印本 `arXiv:2006.08250v1`，2020-06-15，79 页）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（AMS Memoirs 同行评审专论，首次在超 $x^{1/2}$ 模长实现关于全部互素剩余类 $a$ 的完全一致均值估计；须严格注意其便利因子结构限制、微小 $\delta$ 与非有效常数）
- **核心假设**：无条件成立（`unconditional`）；隐含常数因潜在 Siegel 零点而非有效（`constants_effective: false`）
- **关联障碍与模块**：障碍 `B13-kloosterman-fractions-and-level-gt-half`；模块 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)、[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)

## 2. 核心问题与一页导读

经典 Bombieri–Vinogradov 定理（[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)）的一个关键优势是在 $\sup_{(a,q)=1}$ 意义下关于全部互素剩余类完全一致（覆盖约 $\exp(x^{1/2+o(1)})$ 组剩余类选择）。相反，自 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 起依赖自守形式谱理论超越 $x^{1/2}$ 的绝大多数工作（包括 Maynard 本人大模数三部曲 Part I/II，arXiv:2006.06572 / 2006.07088）都不可避免地引入对剩余类 $a$ 的强依赖，本质限制为固定小剩余类 $|a| \ll x^\varepsilon$。作为三部曲第三部，本文回归纯代数几何指数和（Deligne/Weil 型）与 Zhang/Polymath 风格 Type-II 估计，首次在超平方根模数 $q \sim x^{1/2+\delta}$（带便利尺寸因子）上实现与 Bombieri–Vinogradov 同等级别的**全部剩余类完全一致**（覆盖 $\exp(x^{1/2+\delta+o(1)})$ 组剩余类），在 `B13` 方向上走出了脱离固定小剩余类束缚的关键一步。

## 3. 核心定理、边界与定量结果

- **Theorem 1.1（完全一致剩余类、弱误差项）**：对充分大绝对常数 $C > 0$ 与小 $\delta > 0$，若 $Q_1 \le x^{1/10 - 3\delta}/(\log x)^C$ 且 $Q_2 \le x^{4/10 + 4\delta}(\log x)^C$（乘积达 $x^{1/2+\delta}$），则
  $$\sum_{Q_1 \le q_1 \le 2Q_1}\sum_{Q_2 \le q_2 \le 2Q_2}\sup_{(a,q_1q_2)=1}\left|\pi(x; q_1q_2, a) - \frac{\pi(x)}{\phi(q_1q_2)}\right| \ll_C \delta\pi(x) + \frac{x(\log\log x)^2}{(\log x)^2}.$$
  仅当 $\delta$ 充分小时相对 Brun–Titchmarsh 平凡界 $\pi(x)$ 省一个 $O(\delta)$ 因子。
- **Theorem 1.2（几乎完全一致、全对数幂节省）**：对 $0 < \delta < 1/1000$、$A > 0$ 及满足 $Q_1 Q_2 Q_3 = x^{1/2+\delta}$、$x^{40\delta} < Q_2 < x^{1/20 - 7\delta}$ 与 $x^{1/10+12\delta}/Q_2 < Q_3 < x^{1/10 - 4\delta}/Q_2^{3/5}$ 的三因子区间，有
  $$\sum_{q_1 \le Q_1}\sum_{q_2 \le Q_2}\sup_{(b,q_1q_2)=1}\sum_{q_3 \le Q_3}\sup_{\substack{(a,q_1q_2q_3)=1\\ a \equiv b \pmod{q_1q_2}}}\left|\pi(x; q_1q_2q_3, a) - \frac{\pi(x)}{\phi(q_1q_2q_3)}\right| \ll_{A,\delta} \frac{x}{(\log x)^A}.$$
- **Theorem 1.3 & Corollary 1.4（一致等分布素数下优控与几乎所有模的全剩余类素数）**：对充分小 $\delta > 0$，存在素数下优控函数 $\rho \le \mathbf{1}_{\mathbb{P}}$ 满足 $\sum_{n \le x}\rho(n) \ge \pi(x)/8$，在任意 $Q_1 \in [x^{2/5+5\delta}, x^{3/7}]$、$Q_2 = x^{1/2+\delta}/Q_1$ 上对 $\sup_{(a,q_1q_2)=1}$ 取得 $O_{\delta,A}(x/(\log x)^A)$ 误差。推论给出：对除至多 $x^{1/2+\delta}/(\log x)^A$ 个坏模外的任何含 $[x^{2/5+\delta}, x^{3/7}]$ 区间因子的模 $q \le x^{1/2+\delta}$，**每一个**互素剩余类 $a \bmod q$ 都满足 $\pi(x; q, a) \asymp \pi(x)/\phi(q)$。

## 4. 关键方法机制与本仓工具库衔接

- **组合分解 + 多分支 Type-II 估计**：以 Heath-Brown 恒等式分解素数后，对不同卷积形态分别施用三套 Type-II 估计（§11 Main Type II、§12 Second Type II、§13 Zhang-style Type II）及三元除数函数估计（§14），全程回避对 $a$ 敏感的自守谱 Kuznetsov 通道，改用对剩余类天然一致的代数几何完备指数和。
- **与本仓模块的衔接**：本仓 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 与 [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 形式化了完备/不完全 Kloosterman 和及跨模色散核心；[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 覆盖因子区间拆分逻辑；[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md) 对照了自守谱通道（如 [`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md)）与本文代数几何一致通道的根本权衡。

## 5. 已知勘误、边界局限与排雷警示

1. **便利因子结构限制（不覆盖一般素模）**：三条主定理全部要求模数 $q \sim x^{1/2+\delta}$ 含有特定区间内的便利因子（分别接近 $x^{1/10}$、三因子 $(Q_1, Q_2, Q_3)$、或落在 $[x^{2/5+\delta}, x^{3/7}]$），不能覆盖一般素数模。
2. **极小 $\delta$ 与未优化常数**：Theorem 1.2 仅允许 $0 < \delta < 1/1000$，Theorem 1.3 未显式量化「充分小 $\delta$」；Theorem 1.1 则以牺牲对数幂节省（退化为 $O(\delta\pi(x))$ 弱误差）换取两因子完全一致。
3. **非有效常数与对 `B13` 的实际意义**：原文 §1 Remark 明言 Theorems 1.1–1.3 受 Siegel 零点影响而常数非有效（除非剔除一小集坏模）。就 `B13-kloosterman-fractions-and-level-gt-half` 而言，本文证明了「超 $1/2$ 水平 + 增长/任意剩余类一致」并非原则上不可能，但极小 $\delta$ 与便利因子约束尚不足以单独攻克二元哥猜区域 $\mathcal{Q}$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（Crossref DOI `10.1090/memo/1544` + `arXiv:2006.08250v1` HTML §1 全部主定理 1.1–1.3 & Cor 1.4 核查 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 指数代数验算）
- **核查范围声明**：本次核查核实了 Crossref 正式发表元数据（*Memoirs of the AMS* 306(1544), 2025-01-24）与 `arXiv:2006.08250v1` HTML 引言与主定理全陈述，并对三条主定理的因子指数不等式做精确有理代数检验；**未逐页复核长达 79 页的 §§5–14 证明细节**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分 Theorem 1.1 完全一致、Theorem 1.2 固定 $b \bmod q_1 q_2$ 几乎一致与 Theorem 1.3 下优控完全一致三档量词；
  - `log_and_boundary_terms`: `PASS` — Theorem 1.1 明确给出 $(\log x)^C$ 因子调整与 $(\log\log x)^2/(\log x)^2$ 副误差；
  - `sign_and_parity`: `PASS` — 下优控 $\rho(n) \le \mathbf{1}_{\mathbb{P}}(n)$ 与非负总质量 $\ge \pi(x)/8$ 方向严格；
  - `effectiveness_clarity`: `CAVEAT` — §1 Remark 明确承认隐含常数因 Siegel 零点而非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件定理，不依赖 GRH 或未证谱猜想；
  - `scaling_edge_cases`: `PASS` — 因子乘积与非空区间界自洽；
  - `citation_and_errata`: `PASS` — 正式发表于 *Mem. AMS* 306(1544)（2025）；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确验算：Thm 1.1 指数和 $(1/10 - 3\delta) + (4/10 + 4\delta) = 1/2 + \delta$；Thm 1.2 中 $Q_3$ 上下界非空当且仅当 $Q_2^{2/5} > x^{16\delta} \iff Q_2 > x^{40\delta}$（精确还原 Maynard 下界！），且 $Q_2$ 区间非空当且仅当 $47\delta < 1/20 \iff \delta < 1/940$（严格覆盖 $0 < \delta < 1/1000$）；Thm 1.3 区间 $[2/5 + 5\delta, 3/7]$ 非空当且仅当 $\delta < 1/175$。

## 7. L3 正文与源码获取指引

- 正式发表版 DOI：`https://doi.org/10.1090/memo/1544`（*Memoirs of the American Mathematical Society* **306**(1544), 2025）
- 开放预印本：`https://arxiv.org/abs/2006.08250`（PDF: `https://arxiv.org/pdf/2006.08250.pdf`）
- 关联基线文献：[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) · [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md) · [`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md)
- **版权红线说明**：正式出版物归 American Mathematical Society 版权所有；本仓遵循严格非营利公益学术定位与 MIT/Apache-2.0 兼容边界，绝不镜像原 PDF/TeX 或链接非授权站点，仅保存独立核查摘要与官方指针。
