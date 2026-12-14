# Zero density in short strips and short-interval bounds toward Hypothesis S (`ye-2026-zero-density-short-strips-hyp-s`)

## 1. 元信息与适用定位

- **规范 ID**：`ye-2026-zero-density-short-strips-hyp-s`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Yangbo Ye（叶扬波，University of Iowa），`arXiv:2610.15989v2`（2026-10-14；v1 于 2026-10-11；MSC: 11M26, 11L20, 11F66, 11M41）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**无条件**将 Guth–Maynard 大值估计与 Maynard–Pratt Type II 积分论证本地化至短竖直带 $[T, T+T^a]$，严格改进 $\zeta(s)$ 在 $7/10 < \sigma < 4/5$ 上的短带零点密度指数至 $15a(1-\sigma)/(3+5\sigma)$；**关键警示**：Theorem 1.3 与 Corollary 1.1 的 $17/30$ 短区间素数指数和门槛实质依赖**未评审的 OpenAI 准 RH $\operatorname{Re} s > 7/8$**，且本文 `Hypothesis S` 系 Iwaniec–Luo–Sarnak 素数平方根相位假设，绝非 Li–Liu 哥猜谱假设 S！）
- **核心假设**：Theorems 1.1、1.2、1.4、1.5 为**无条件**（`unconditional`，不假定 Ramanujan 猜想亦不用准 RH）；Theorem 1.3 与 Corollary 1.1 依赖外部未评审准 RH $\operatorname{Re} s > 7/8$（`conditional-other`）；全篇常数**非显式有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `ZetaZeroDensityKit`、`LargeValuesRankinSieveKit`、`OscillatoryIntegralSmoothingKit`、`PlancherelMellinPrimeKit`；紧密对照 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)、[`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md) 及（同名排雷）[`li-liu-2026-conditional-goldbach-spectral`](./li-liu-2026-conditional-goldbach-spectral.md)

## 2. 核心问题与一页导读

将全局零点密度估计 $N(\sigma, T)$ 局部化到高度为 $T$、长度为 $H = T^a$（$0 < a \le 1$）的短竖直带 $N_\pi(\sigma; T, T+T^a)$，是将零点理论转化为短区间振荡素数和 $\sum \Lambda(n) e(\alpha n^\beta) \phi((n-K)/L)$（$L = K^\delta$）的关键桥梁。早在 2013 年 Ye–Zhang 建立了自守 $L$-函数的短带零点密度框架，而 2024/2026 年 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 攻破了 Huxley 保持半世纪的 $12/5$ 零点密度壁垒至 $30/13$。

叶扬波 (2026, `arXiv:2610.15989v2`) 在 §2 将 Guth–Maynard 大值估计与 Maynard–Pratt (2024) Type II 积分论证移植至短竖直带，先**无条件**给出一般全局缓增自守表示的矩-密度转换（Theorem 1.1）与 $\zeta(s)$ 短带密度新界（Theorem 1.2）。随后在 §§3–6 结合改进后的显式公式变换估计（同时保留驻相展宽 $K^v$ 与 Fourier 带宽 $K/L$），分别面向 **Iwaniec–Luo–Sarnak (2000, Eq. 1.62) 的 Hypothesis S** 推出三组带显式频率一致性的短区间素数指数和界：$\zeta(s)$ 情形（Theorem 1.3，调用准 RH $\operatorname{Re} s > 7/8$）、自对偶 $\mathrm{GL}(2)$ 扭转尖点形式（Theorem 1.4，无条件）与自对偶 $\mathrm{GL}(3)$ Maass 尖点形式（Theorem 1.5，无条件）。

## 3. 核心定理、边界与定量结果

以下全部定理、分支公式与数值表均核对自 `arXiv:2610.15989v2` 全文 HTML：

- **Theorem 1.1（无条件：短带矩-密度转换）**：对固定全局缓增酉尖点表示 $\pi$（或 $\zeta$），若 $\int_U^{U+U^a} |L(1/2+it,\pi)|^{2\ell}\,\mathrm{d}t \ll_\eta U^{\theta+\eta}$，则对 $3/5 \le \sigma < 1$ 有 $N_\pi(\sigma; T, T+T^a) \ll T^{(1-\sigma)\mathcal{D}+\varepsilon}$，其中
  $$\mathcal{D} = \max\left\{\frac{15a}{3+5\sigma},\ \frac{4\theta}{\ell(2\sigma-1)+4(1-\sigma)}\right\}.$$
- **Theorem 1.2（无条件：$\zeta(s)$ 短竖直带零点密度）**：代入 Heath-Brown/Iwaniec 短区间四阶矩（$\ell = 2,\ \theta = a,\ 2/3 \le a \le 1$），对 $1/2 \le \sigma < 1$ 成立 $N_\zeta(\sigma; T, T+T^a) \ll_{a,\varepsilon} T^{a\mathcal{B}(\sigma)+\varepsilon}$，其中四段连续函数 $\mathcal{B}(\sigma)$ 为：
  $$\mathcal{B}(\sigma) = \begin{cases} \dfrac{3(1-\sigma)}{2-\sigma}, & \tfrac{1}{2} \le \sigma \le \tfrac{7}{10}, \\[4pt] \dfrac{15(1-\sigma)}{3+5\sigma}, & \tfrac{7}{10} \le \sigma \le \tfrac{4}{5}, \\[4pt] \dfrac{3(1-\sigma)}{3\sigma-1}, & \tfrac{4}{5} \le \sigma \le \tfrac{5}{6}, \\[4pt] 2(1-\sigma), & \tfrac{5}{6} \le \sigma < 1. \end{cases}$$
  - 在 $(7/10, 4/5)$ 上严格超越 Ye–Zhang (2013)：例如 $\sigma = 3/4$ 时指数从 $3a/5$ 降至 **$5a/9$**；$a=1, \sigma = 7/10$ 处恢复 Guth–Maynard 的 $\frac{30}{13}(1-\sigma)$。
- **Theorem 1.3 & Corollary 1.1（依赖准 RH $\operatorname{Re} s > 7/8$：$\zeta(s)$ 短区间振荡素数和）**：设 $S_\zeta(m\alpha,\beta;K,K^\delta) = \sum_{n\ge 1}\Lambda(n) e(m\alpha n^\beta)\phi((n-K)/K^\delta)$，在 $\operatorname{Re} s > 7/8$ 无零点下得
  $$S_\zeta(m\alpha, \beta; K, K^\delta) \ll K^{\mathcal{Q}(\nu_m)+\varepsilon}\min\bigl\{K^{\delta-1},\ m^{-1/2}K^{-\beta/2}\bigr\}, \qquad \nu_m = \max\{\beta+\delta-1+u,\ 1-\delta,\ 2(\beta+u)/3\}.$$
  - 对 $0 < \beta < 13/20$，凡 $\max\{17/30, 1-\beta\} < \delta < 1$ 均获严格幂次节省（平方根相位 $\beta = 1/2$ 允许一切 $\delta > 17/30$）；
  - 代表性算例（Table 1）：$\beta = 1/2,\ \delta = 3/5$ 时对 $1 \le m \le K^{1/10}$ 一致无频率损失地成立 $S_\zeta \ll K^{15/26+\varepsilon}$（节省 $\omega = 3/130$）；$\beta = 2/3,\ \delta = 17/25$ 时给 $K^{263/390+\varepsilon}$（$\omega = 11/1950$，旧短带界给出 $K^{41/60}$ 无法节省）；
  - §4 说明改用 Liu (`arXiv:2610.12234v2`) 的 $\vartheta_L = \frac{18\xi+7}{18\xi+9} = 0.874957019420098946\ldots$（$1188\xi^3 - 2160\xi^2 + 171\xi + 190 = 0$）虽微改 $\mathcal{Q}_\vartheta$ 首段，但 $d(\beta)$ 允许范围保持不变。
- **Theorems 1.4–1.5（无条件、免 Ramanujan：$\mathrm{GL}(2)$ 与 $\mathrm{GL}(3)$ 尖点形式）**：
  - $\mathrm{GL}(2)$ 扭转 $g\otimes\chi$：严格节省范围 $0 < \beta < 2/3$ 且 $d_2(\beta) < \delta < 1$，最小门槛 $d_2(1/2) = 3/4$；
  - $\mathrm{GL}(3)$ 自对偶 Maass 形式：严格节省范围 $0 < \beta < 1/2$ 且 $d_3(\beta) < \delta < 1$，最小门槛 $d_3(1/3) = 5/6$（$\beta=1/3, \delta=8/9 \implies E = 77/90, \omega = 1/30$）。

## 4. 关键方法机制与本仓工具库衔接

1. **短带 Type I / Type II 零点平衡（§2）**：借助 Mellin 零点探测器将短带 $[T, T+H]$ 内零点分为 Type I 与 Type II。Type II 由局部化的 Maynard–Pratt 积分法与未扭转短区间 $2\ell$ 阶矩给出 $T^{\theta+\varepsilon} Y^{-\ell(2\sigma-1)}$（Lemma 2.1）；Type I 先用 Fourier 移线至 $\operatorname{Re} s = \sigma$ 并贪心提取 $1$-分离点集，再在 $N \le Z^{v_\sigma}$ 段套用 Guth–Maynard 大值估计、在 $N > Z^{v_\sigma}$ 段套用均值估计，靠恒等式 $q_\sigma - v_\sigma(1-2\sigma) = \frac{250(\sigma-3/4)^2 + 3/8}{15(9-10\sigma)} > 0$（式 (2.15)）完成精确配平。
2. **双宽度变换与有限网格一致性（§3）**：Proposition 3.2 对 Mellin 核 $h(t + i(1/2-\sigma))$ 同时保留了驻相展宽 $K^v$ 与 Fourier 带宽 $K^{1-\delta}$（不要求曲率参数 $P = K^\beta(L/K)^2 \to \infty$），并用紧子区间有限网格避免对连续变化带长指数 $a$ 的隐含常数一致性假设。
3. **与本仓工具库衔接**：Theorem 1.1–1.2 的短带零点密度估计可作为 [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) 的短带扩展索引至 `ZetaZeroDensityKit` 与 `LargeValuesRankinSieveKit`；而 §3 的双宽度光滑振荡积分估计对应 `OscillatoryIntegralSmoothingKit` 与 `PlancherelMellinPrimeKit`。

## 5. 已知勘误、边界局限与排雷警示

1. **【核心排雷：Theorem 1.3 强依赖未评审准 RH】**：在 §4 式 (4.2)–(4.3) 中，为了使 $\mathcal{Q}(\nu) = \max_{1/2 \le s \le \vartheta}\{s + \nu\mathcal{B}(s)\} < 1$，**必须**存在某个严格小于 $1$ 的零点自由半平面 $\vartheta < 1$（原文采用未评审的 [`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md) 的 $\vartheta = 7/8$）。若退回经典无条件 Vinogradov–Korobov 区（$\vartheta \to 1$），$\mathcal{Q}(x)$ 在 $s = 1$ 处恒 $\ge 1$，整个 Corollary 1.1 的 $17/30$ 门槛将不复存在！调用时务必将**无条件的 Theorems 1.1, 1.2, 1.4, 1.5** 与**依赖准 RH 的 Theorem 1.3 / Corollary 1.1** 严格分层。
2. **【同名术语排雷：两个完全不同的 Hypothesis S】**：本文的 `Hypothesis S` 是 Iwaniec–Luo–Sarnak (2000, *Publ. Math. IHÉS* 91, Eq. 1.62) 关于算术级数中平方根相位素数和的猜想 $\sum_{p\le X, p\equiv b(c)} e(2\sqrt{p}/c) \ll_\varepsilon X^{1/2+\varepsilon}$，与山东大学 [`li-liu-2026-conditional-goldbach-spectral`](./li-liu-2026-conditional-goldbach-spectral.md) 中针对二元哥猜奇特征算子 $T_N$ 谱行列式提出的无零点假设 `Hypothesis S` **毫无直接等价关系**。
3. **【生成式 AI 辅助声明与非有效常数】**：原文文末正式声明使用了 OpenAI GPT-6 Astra 协助实施证明策略、计算、文献检索与排版；且全篇所有 $\ll_{a,\varepsilon}$ 隐含常数均非有效。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 前沿核查（`arXiv:2610.15989v2` 全文 HTML §§1–6 逐式核验 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §3 精确有理复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2610.15989v2` 完整 HTML（§§1–6 及 31 条参考文献），并用纯标准库 Python 以精确有理数与二分法验证了全部核心代数恒等式、分段断点、Table 1–3 与 Liu 三次方程根；**未独立审核其引用的外部未评审文献 OpenAI 准 RH (`7/8`) 与 B. Liu (`arXiv:2610.12234v2`) 的证明本身**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_03_ye`，29 组断言全过）**：
  - 式 (2.15) 精确恒等式：在 $\sigma \in [3/5, 4/5]$ 网格上精确验证 $q_\sigma - v_\sigma(1-2\sigma) = \frac{250(\sigma-3/4)^2 + 3/8}{15(9-10\sigma)} > 0$ 与 $2(1-\sigma) - q_\sigma = 2(3+5\sigma)/15$；
  - Theorem 1.2 四段连续性：$\mathcal{B}(7/10) = 9/13$（对应 Guth–Maynard 系数 $30/13$）、$\mathcal{B}(4/5) = 3/7$、$\mathcal{B}(5/6) = 1/3$，且在 $\sigma = 3/4$ 处 $5/9 < 3/5$；
  - $\mathcal{Q}(x)$ 与 Table 1 全部 5 行精确有理核对：断点 $91/230$ 处精确交于 $112/115$；第 5 行 $(\beta,\delta)=(8/9, 7/10)$ 处 $\nu = 16/27 \implies \sqrt{3\nu} = 4/3$ 恰为精确有理数，得 $E = 2/3,\ \omega = 1/30$；并确证局部化优势（全局 $68/65 > 1$ vs 短带 $127/130 < 1$）与相对 Ye–Zhang $\mathcal{Q}_{\mathrm{old}}$ 的优势（$41/60 > 17/25$）；
  - Table 2–3 与 Liu 根核验：$d_2(1/2) = 3/4$，$d_3(1/3) = 5/6$，$\vartheta_L = 0.874957019420098946\ldots < 7/8$ 精确至 $10^{-14}$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 频率 $1 \le m \le K^R$ 一致性与有限网格参数切换清晰完整；
  - `log_and_boundary_terms`: `PASS` — $\mathcal{B}(\sigma)$、$\mathcal{Q}(x)$ 及 $d(\beta)$ 在 $\beta = 13/20$ 处的左极限 $17/30$ 到 $27/40$ 跳跃均交代准确；
  - `sign_and_parity`: `N/A` — 零点密度与振荡指数和上界估计；
  - `effectiveness_clarity`: `PASS` — 明确属于渐近非有效界（含 $T^\varepsilon / K^\varepsilon$ 损失）；
  - `circularity_hidden_assumptions`: `CAVEAT` — Theorem 1.3 与 Corollary 1.1 依赖未同行评审的 OpenAI 准 RH（$\operatorname{Re} s > 7/8$），与无条件部分须严格切割；
  - `scaling_edge_cases`: `PASS` — 已核验 $\beta = 1$ 无节省、$\beta = 13/20$ 跳跃及 $P$ 小曲率退化情形；
  - `citation_and_errata`: `CAVEAT` — 未评审 arXiv 预印本，声明有 GPT-6 Astra 辅助并引用未评审准 RH 文献；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §3 全部 29 组断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页、源码与 PDF：`https://arxiv.org/abs/2610.15989` · `https://arxiv.org/e-print/2610.15989` · `https://arxiv.org/pdf/2610.15989.pdf`
- 本仓 L1 索引与验算脚本：[`ye-2026-zero-density-short-strips-hyp-s.json`](../index.d/ye-2026-zero-density-short-strips-hyp-s.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md) · [`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md) · [`li-liu-2026-conditional-goldbach-spectral`](./li-liu-2026-conditional-goldbach-spectral.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、依赖切割警示与独立复算代码。
