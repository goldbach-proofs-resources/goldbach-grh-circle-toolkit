# Two-point Chowla and multiplicative functions at shifted primes (`hughes-2026-two-point-chowla-shifted-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`hughes-2026-two-point-chowla-shifted-primes`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Scott D. Hughes（Independent Researcher），`arXiv:2612.15815v1`（2026-12-09，45 pp.；配套 Lean 4.35.0 + `nanoda_bin 0.4.24` 独立双核验证归档 `scottdhughes/chowla-shifted-primes-lean` v1.0.0）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（系统重构并大幅简化了 2026 年秋季的行列式-双线性奇偶破壁框架，彻底摒弃幽灵算子、阻尼与奇偶共轭映射，以精确张量寄存器矩论证同时攻下定量两点 Chowla $O(x L^{-1+\eta})$、移位素数一致 Cramér 比较 $O(x L^{-1/2+\eta})$、高阶 Titchmarsh 除数渐近及两平方和移位素数渐近，且主结论全部经 Lean 4 双内核核验；**关键边界**：仅适用于**固定非零移位**、常数非有效、尚未经过期刊同行评审）
- **核心假设**：无条件（`unconditional`；Lean 形式化仅以 Ford 2002 Thm 1、Khale 2024 Thm 1.1、Iwaniec–Kowalski (5.80) 等经典文献定理作为显式假设，**未引用任何未评审 2026 预印本作为黑盒**）；常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B06-marked-unmarked-cancellation`、`C01-cofactor-prime-shifted-and-goldbach`、`P04-fixed-N-moebius-and-reflected-chowla` · `RamareParityIdentityKit`、`KloostermanDilationCorrelationKit`、`ParityDilationObstructionKit`、`ReflectedParityLiterature`；核心对照 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md)、[`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md)、[`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) 及直接将其框架推进至移动哥猜反射的白梦阮 Paper D [`bai-2026-parity-shifted-primes-overlap`](./bai-2026-parity-shifted-primes-overlap.md)

## 2. 核心问题与一页导读

2026 年秋季 OpenAI 数学发布系列（[`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md)、[`openai-2026-weighted-dilation-shifted-primes`](./openai-2026-weighted-dilation-shifted-primes.md)）、[`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) 与 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 引发了关于移位素数与二元 Chowla 奇偶破壁的剧烈浪潮，但原始行列式算子论证冗长繁复（包含幽灵算子、阻尼、秩展开及奇偶共轭映射 $T$），且彼此以未评审稿为前置。

Scott D. Hughes (2026, `arXiv:2612.15815v1`) 以高度自洽、极其凝练的 45 页论文完成了整套方法的彻底重构：引入「精确放大器」把移位和转成双线性形式，并用每个素数一个寄存器的精确正交分解（真空通道 + 存储通道）直接控制无阻尼张量矩，不仅将主结论统一推至**对一切有界（乃至除数函数控制）乘性函数 $f$ 一致成立**，更将全部 15 条核心定理与推论在 Lean 4.35.0 + 独立内核 `nanoda_bin 0.4.24` 下完成了无未评审公理的机械核验。

## 3. 核心定理、边界与定量结果

以下全部定理编号与定量阶均直接核对自 `arXiv:2612.15815v1` HTML 原文（记 $L = \log x$）：

- **Theorem 1 & Theorem 2（一致两点相关性与定量二元 Chowla）**：固定不成比例的整仿射型 $a_1 n + b_1, a_2 n + b_2$（$a_1, a_2 \ge 1,\ a_1 b_2 \ne a_2 b_1$）与 $0 < \eta < 1/2$：
  - 若 $g(p) = -1$ 对一切 $p > \exp(L^{1-\eta})$ 成立，则对**一切**乘性函数 $|f| \le 1$ 一致有 $\sum_{n\le x} g(a_1 n+b_1) f(a_2 n+b_2) \ll x L^{-1/2+\eta}$；
  - 若 $f, g$ 同时满足 $f(p) = g(p) = -1$（$p > \exp(L^{1-\eta})$），指数翻倍为 **$O(x L^{-1+\eta})$**（Corollary 9 推出 $\sum_{n\le x} \lambda(a_1 n+b_1)\lambda(a_2 n+b_2) \ll x L^{-1+\eta}$ 及 $\mu\mu$ 同界，且四象限等分误差均为 $O(x L^{-1+\eta})$）。
- **Theorem 3 & Proposition 4（移位素数与 Cramér 模型的一一致比较及奇偶下界）**：存在绝对常数 $B_0$，对固定 $\mathfrak{a} \ge 1,\ \nu \ne 0$ 及 $L^{B_0} \le w \le \exp(L^{1/2})$，对一切乘性 $|f| \le 1$ 一致成立
  $$\sum_{p\le x} (\log p)\,f(\mathfrak{a}p + \nu) = \sum_{n\le x} \Lambda_w(n)\,f(\mathfrak{a}n + \nu) + O_{\eta,\mathfrak{a},\nu}\bigl(x L^{-1/2+\eta}\bigr), \qquad \Lambda_w(n) = \prod_{q\le w}\frac{q}{q-1}\mathbf{1}_{q\nmid n}.$$
  - **Proposition 4（一致奇偶下界）**：存在依赖 $x$ 的乘性 $f:\mathbb{N}\to\{\pm 1\}$ 使 Theorem 1 误差 $\gg_\nu x/L$、Theorem 3 两端之差 $\gg_\nu x(\log L)/L$，揭示「对任意 $f$ 一致」不可突破 $o(x/L)$！
- **Theorems 5 & 7 与 Corollaries 6, 8, 10, 11（无界乘性函数与经典数论推论）**：
  - 允许 $|f| \le d_C$（误差 $x L^{C(1/2+\eta)-1}$）乃至一般控制函数 $F \le d_C$（误差 $x L^{-1-\delta/2+\eta}\exp(\sum_{q\le x} F(q)/q)$）；
  - **Corollary 6（高阶 Titchmarsh 除数问题）**：$\sum_{p\le x} (\log p) d_k(p+h) = x Q_{k,h}(L) + O_{k,h,\eta}(x L^{k/2-1+\eta})$，确定了 $k-1$ 次多项式 $Q_{k,h}$ 的**前 $\lceil k/2\rceil$ 个最高次系数**；
  - **Corollary 8（两平方和移位素数）**：$\#\{p \le x : p + \nu = u^2+v^2\} = C_\nu x (\log x)^{-3/2}(1 + O_{\nu,\eta}((\log x)^{-1/4+\eta}))$（对一切固定 $\nu \ne 0$ 给出对数幂次相对误差）；
  - **Corollary 10（粗糙移位素数奇偶均分）**：$\sum_{p\le x}\mu(p+\nu), \sum_{p\le x}\lambda(p+\nu) \ll \pi(x) L^{-1/2+\eta}$；对偶 $\nu$ 且 $\log Z_0 \le L^{1/2-2\eta}$，$P^-(p+\nu) > Z_0$ 的无平方因子移位素数中 $\mu = \pm 1$ 频数渐近相等至 $1 + O(L^{-\eta})$。
- **Theorems 12 & 36 与 Corollaries 13 & 37（几乎所有余因子与几乎所有模数最小素数）**：对标准起点 $\exp(L^\kappa)$ 与对数幂起点 $L^{C_\flat}$（§10）均建立 $\sum_h \bigl|\sum_{a\in A_T} \xi(a)(\Lambda - \Lambda_w)(ah-\nu)\bigr| \ll x L^{-A}$；Corollary 37 推出除 $O_{A,b}(H(\log H)^{-A})$ 例外模数外，$h \le H$ 至少有 $(\log h)^{C_\sharp - 3}$ 个素数 $p \equiv b\pmod h$ 落于 $(h, h(\log h)^{C_\sharp}]$（$C_\sharp > 16^{K_0-1},\ K_0 > 180$）。

## 4. 关键方法机制与本仓工具库衔接

1. **七大技术突破与无幽灵寄存器（§1 & Remark 40）**：
   - 将带素数上的任意系数 $\xi(p) \in \mathbb{D}$ 写为两个单位圆点之均值，使算子与 $\xi$ 仅差对角酉共轭（可移至端点向量 $f_\sigma$）；
   - 单侧粗糙度即可支撑双线性形式，且无需奇偶分类或共轭映射 $T$（Lemma 31 直接用 $g E z$ 处理所有固定移位 $\nu$）；
   - 以每个素数单个寄存器精确分解 $\mathbb{E}[1_{\ell_p=\lambda} 1_{\ell_p=\lambda'}] = \frac{1}{(p+1)^2} + \frac{\langle \lambda | Q_p | \lambda' \rangle}{p+1}$（真空通道 + 存储通道）彻底消除 Lü–Wang–Wu 中的幽灵算子、阻尼与秩展开；
   - Lemma 35 仅靠初等四阶矩 Kloosterman 界 $|K_m(h,k)| \ll_\varepsilon m^{3/4+\varepsilon}(h,k,m)^{1/4}$ 完成 $\mathrm{SL}_2(\mathbb{Z}/S\mathbb{Z})$ 根分布传递。
2. **与本仓障碍及白梦阮 Paper D 的直接衔接**：
   - 直接对应本仓 `RamareParityIdentityKit`、`KloostermanDilationCorrelationKit`、`ParityDilationObstructionKit` 及候选路线 `C01` / 开放目标 `P04`；
   - **关键桥梁**：白梦阮 Paper D（[`bai-2026-parity-shifted-primes-overlap`](./bai-2026-parity-shifted-primes-overlap.md)）明确沿用本文 §§4–8 的辅助素数列表、局部直线空间与二维格 Fourier 框架，并试图以纸笔解析推导将其从「固定移位 $\nu$、固定带数 $K_0$」推进至「移动哥猜反射 $H - n$、增长层数 $K \sim \log L/\log\log L$」。

## 5. 已知勘误、边界局限与排雷警示

1. **【未评审状态与超强推论审慎警示】**：作者在 §1（第 198 行）与 Remark 38（第 1442 行）极其诚实地提醒读者：Theorem 12（对仅含 $x^{o(1)}$ 个乘子的集合给出 Hardy–Littlewood 素数对渐近）与 Corollary 37（几乎所有模数在 $h(\log h)^{C_\sharp}$ 内存在素数）远远超越既有无条件结果，在同行评审完成前必须审慎权重。
2. **【Lean 4.35.0 + `nanoda_bin` 核验范围的精确边界】**：双内核严格验证了形式化主声明在经典文献假设（Ford 2002、Khale 2024、IK (5.80)、Pollack 2020 等）下的逻辑推出，不含任何未评审 2026 公理；但「形式化声明是否精确忠实于印刷定理、形式化假设是否无误复述外部文献」仍由人工阅读把关，且论文正文 §§2–10 的散文证明本身未逐行镜像至 Lean。
3. **【固定移位局限与非有效性（Remarks 44 & 46）】**：隐含常数与 $x_0$ 严格依赖固定移位 $\nu$（不覆盖如 $H - p$ 等随 $x$ 增长的移位，从而避免与 Friedlander–Granville–Hildebrand–Maier 振荡定理冲突，但也不直接蕴含哥猜反射奇偶）；且 Siegel–Walfisz / BV 导致全部常数非有效。
4. **【$1/2$ 指数与 $\exp(\sqrt{\log x})$ 混合时间天花板（Remarks 41–43）】**：路径步长 $R L^\vartheta \ll L$ 迫使 $2\vartheta < 1$，无法超越 $\exp(L^{1/2-o(1)})$ 粗糙度；三点及以上相关性因 Cauchy 后出现额外 $a$-耦合仍不可达。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 前沿核查（`arXiv:2612.15815v1` HTML §§1–2、§§8–11 深度精读 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §4 独立复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2612.15815v1` HTML 的 §§1–2、§8 主体、§9–§11（含全部 15 条定理/命题/推论、形式化范围说明、Lemma 31–35 与 Remarks 38–46 及 31 条参考文献），并用纯标准库 Python 验证了寄存器代数恒等式、四阶矩 Kloosterman 界与 $x \le 30000$ 移位素数实测相消；**未逐行审计中间 §§3–7（约 60 KB）的 Type I 与清理/脏部分细目，亦未本地克隆编译 `scottdhughes/chowla-shifted-primes-lean`**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_04_hughes`，28 组断言全过）**：
  - Corollary 6：验证 $k = 1 \dots 12$ 时满足 $j > k/2 - 1$ 的系数个数精确等于 $\lceil k/2\rceil$；
  - Remark 40 精确寄存器分解：对 $p \in \{3, 5, 7, 11\}$ 在 $\mathbb{P}^1(\mathbb{F}_p)$ 上以精确 `Fraction` 验证 $\frac{1}{(p+1)^2} + \frac{\langle a | Q_p | b \rangle}{p+1} = \frac{\delta_{ab}}{p+1}$ 逐元恒成立；
  - Lemma 35 式 (9.1) 四阶矩 Kloosterman 恒等式：对 $m \in \{3, 5, 6, 7\}$ 直接计算 $\sum_{h,k\bmod m}|K_m(h,k)|^4$ 与四元组计数 $T_m$，确证精确等于 $m^2 T_m$ 且 $T_m \le 2 m^2 \tau_3(m)$；
  - 实证相关性扫描（$x = 30000$）：确证 $|\sum_{n\le x}\lambda(n)\lambda(n+2)|/x < 0.05$、$|\sum \mu(n)\mu(n+2)|/x < 0.05$、$|\sum_{p\le x}\lambda(p+2)|/\pi(x) < 0.15$ 与 $|\sum_{p\le x}\mu(p+2)|/\pi(x) < 0.15$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Remark 39 清晰列出全部常数选定次序与无循环依赖链，Remark 44 严格界定固定移位作用域；
  - `log_and_boundary_terms`: `PASS` — 精确追踪 $\gamma_0 = (\vartheta-\kappa)\frac{\log c}{\log(8c)}$ 及 Proposition 4 下界 $x(\log L)/L$；
  - `sign_and_parity`: `PASS` — Proposition 4 准确刻画一致奇偶下界，Remarks 41–42 坦承 $\exp(\sqrt{L})$ 奇偶天花板；
  - `effectiveness_clarity`: `PASS` — Remark 46 透明列出全部非有效来源（Siegel–Walfisz / IK (5.80) / BV）；
  - `circularity_hidden_assumptions`: `PASS` — 独立自洽重构，未将任何未评审 2026 预印本作为黑盒依赖；
  - `scaling_edge_cases`: `PASS` — 含 $w$ 边界反例（Remark 43 证 $w = o(L^{1/2-\eta})$ 失败）及 $t=0$ 非本原项控制；
  - `citation_and_errata`: `CAVEAT` — 2026-12-09 刚发布的未评审预印本，极强推论尚待学术界独立审稿；
  - `empirical_or_formal_check`: `CAVEAT` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §4 全部 28 组断言通过，作者提供了 Lean 4.35.0 + `nanoda_bin` 双核证明，但本仓尚未本地重放该外部仓库且 §§3–7 文本未逐行细审。

## 7. L3 正文与源码获取指引

- arXiv 主页、源码与 PDF：`https://arxiv.org/abs/2612.15815` · `https://arxiv.org/e-print/2612.15815` · `https://arxiv.org/pdf/2612.15815.pdf`
- 配套 Lean 4.35.0 + `nanoda_bin` 验证仓库：`https://github.com/scottdhughes/chowla-shifted-primes-lean`（release `v1.0.0`）
- 本仓 L1 索引与验算脚本：[`hughes-2026-two-point-chowla-shifted-primes.json`](../index.d/hughes-2026-two-point-chowla-shifted-primes.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) · [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) · [`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md) · [`bai-2026-parity-shifted-primes-overlap`](./bai-2026-parity-shifted-primes-overlap.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF/TeX 或第三方 Lean 源码，仅保存官方指针、审校记录与独立复算代码。
