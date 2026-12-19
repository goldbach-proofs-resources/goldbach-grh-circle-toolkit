# Optimal bounds for sums of non-negative arithmetic functions (`chirre-helfgott-2025-optimal-arithmetic-sums`)

## 1. 元信息与适用定位

- **规范 ID**：`chirre-helfgott-2025-optimal-arithmetic-sums`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Andrés Chirre, Harald Andrés Helfgott，`arXiv:2512.15709v1`（2025-12-17，52 pp., 3 figures；姊妹篇 `arXiv:2511.14736v1` 处理有界变号函数）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（以 Wiener–Ikehara 傅里叶框架 + 围道移位 + Graham–Vaaler Beurling–Selberg 极值逼近给出**无需零点自由区**的紧支集最优显式公式，直接得出对**全体 $x \ge 1$ 无条件成立**的超简洁显式素数定理 $|\psi(x)-x| \le \frac{\pi}{3\cdot 10^{12}} x + 113.67\sqrt{x}$；须注意其存在有限高度截断底板 $\frac{\pi}{T}$、依赖非负性 $a_n \ge 0$，且为未评审 v1 预印本）
- **核心假设**：无条件（`unconditional`）+ 有限高度谱/RH 证书（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap` · `ExplicitChebyshevMertensKit`、`MERTENS_PEER_LEARNING`、`MontgomeryExplicitFormulaKit`；紧密关联 [`buthe-2016-partial-rh-pi`](./buthe-2016-partial-rh-pi.md)、[`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)、[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)、[`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) 与 [`kontorovich-tao-2024-pnt-plus`](./kontorovich-tao-2024-pnt-plus.md)

## 2. 核心问题与一页导读

设 $A(s) = \sum_{n=1}^\infty a_n n^{-s}$（$a_n \ge 0$）可亚纯延拓至 $\mathbb{C}$，且通过严格计算已知其在有限高度 $|\Im s| \le T$ 内的全部极点与留数（例如对 $A(s) = -\zeta'(s)/\zeta(s)$，Platt–Trudgian 已验证 $T \approx 3\cdot 10^{12}$ 以内全部非平凡零点位于临界线 $\Re s = 1/2$）。一个根本性的解析数论问题由此提出：**在不引入任何零点自由区、完全不假定高度 $T$ 之上任何信息的前提下，如何以数学上绝对最优的方式利用 $|\Im s| \le T$ 的有限谱信息来估计部分和 $\sum_{n \le x} a_n n^{-\sigma}$？**

Andrés Chirre 与 Harald Andrés Helfgott (2025, `arXiv:2512.15709v1`) 给出了堪称教科书级的终极解答。他们绕开了「Mellin 变换无法在竖直线上紧支集」的传统障碍，转而在傅里叶侧选取支集在 $[-1, 1]$ 且在半区间上与亚纯函数重合的权 $\varphi$，结合 Graham–Vaaler (1981) 针对截断指数 $I_\lambda(u)$ 的单侧 Beurling–Selberg 极值逼近与双边围道移位，推出了一个**带紧支集谱和的精确显式公式（Theorem 1.1）**，并用非负 Fejér 核构造（Proposition 3.1）证明其主导偏移 $\frac{\pi}{T}\coth\frac{\pi}{T}$ 与误差半径 $\frac{\pi}{T}$ **精确到常数系数绝对不可再改进**！代入 Platt–Trudgian 的 $T = 3\cdot 10^{12} + 1 + \frac{\pi}{3}$，立刻得到覆盖全部 $x \ge 1$ 的极简显式 PNT 与 Mertens–von Mangoldt 估计（Corollary 1.3）。

## 3. 核心定理、边界与定量结果

以下全部定理与常数均直接核验自 `arXiv:2512.15709v1` HTML 原文 §§1–3：

- **Theorem 1.1（非负算术函数的最优紧支集显式公式）**：设 $a_n \ge 0$，$A(s) = \sum a_n n^{-s}$ 在 $s=1$ 具单极点且在 $\Re s = 1,\ |\Im s| \le T$ 无其他极点，且 $A(s)T^s$ 在梯形围道 $S$ 与容许路径 $\mathcal{C} \subset R_{1/4}$ 上有界。则对任意 $\sigma \in \mathbb{R}$ 与 $x > T$，
  $$\frac{\sum_{n \le x} a_n n^{-\sigma}}{x^{1-\sigma}} = \frac{\pi}{T}\sum_{\rho \in \mathcal{Z}_{A,\mathbb{R}}\cup\{\sigma\}}\operatorname{Res}_{s=\rho}\coth\!\frac{\pi(s-\sigma)}{T} A(s) x^{s-1} + \frac{2\pi}{T}\Im\!\sum_{\rho \in \mathcal{Z}_A^+(T)} \omega^+_{T,\sigma}(\rho) x^{\rho-1}\operatorname{Res}_{s=\rho} A(s) + O^*\!\left(\cdots\right),$$
  其中最优 Graham–Vaaler 谱权为 $\theta_{T,\sigma}(s) = 1 - \frac{s-\sigma}{iT}$、$\omega^+_{T,\sigma}(s) = -\theta_{T,\sigma}(s)\cot(\pi\theta_{T,\sigma}(s)) + c_{T,\sigma}$，且 $\rho = 1$ 的总贡献精确为
  $$\left(\frac{\pi}{T}\coth\!\frac{\pi(1-\sigma)}{T} + O^*\!\left(\frac{\pi}{T}\right)\right)\operatorname{Res}_{s=1} A(s).$$
- **Proposition 3.1（常数级绝对最优性定理）**：对任意 $T \ge 1$ 与 $\epsilon > 0$，取非负 Fejér 核算术序列 $a_n = F_K(T\log n) = \sum_{|k|\le K}\bigl(1 - \frac{|k|}{K+1}\bigr) n^{ikT} \ge 0$（对应 $A(s) = \sum_{|k|\le K}(1 - \frac{|k|}{K+1})\zeta(s - ikT)$ 在 $s=1$ 留数为 $1$ 且在 $|\Im s| < T$ 内无其他极点），则
  $$\limsup_{x\to\infty}\frac{1}{x}\sum_{n\le x} a_n > \frac{\pi}{T}\coth\!\frac{\pi}{T} + \frac{\pi}{T} - \epsilon, \qquad \liminf_{x\to\infty}\frac{1}{x}\sum_{n\le x} a_n < \frac{\pi}{T}\coth\!\frac{\pi}{T} - \frac{\pi}{T} + \epsilon.$$
  由此证明 Theorem 1.1 的中心偏移 $\frac{\pi}{T}\coth\frac{\pi}{T}$ 与误差半径 $\frac{\pi}{T}$ **「精确到小数点（to the dot）」不可改进**！
- **Corollary 1.2（RH 验证至高度 $T \ge 10^7$ 时的显式 $\psi(x)$ 与 $\sum \Lambda(n)/n$ 界）**：对 $x > \max(T, 10^9)$，
  $$\left|\psi(x) - x\cdot\frac{\pi}{T}\coth\!\frac{\pi}{T}\right| \le \frac{\pi}{T - 1}\,x + \left(\frac{1}{2\pi}\log^2\frac{T}{2\pi} - \frac{1}{6\pi}\log\frac{T}{2\pi}\right)\sqrt{x},$$
  $$\left|\sum_{n\le x}\frac{\Lambda(n)}{n} - (\log x - \gamma)\right| \le \frac{\pi}{T - 1} + \left(\frac{1}{2\pi}\log^2\frac{T}{2\pi} - \frac{1}{6\pi}\log\frac{T}{2\pi}\right)\frac{1}{\sqrt{x}}.$$
- **Corollary 1.3（代入 Platt–Trudgian $T = 3\cdot 10^{12} + 1 + \frac{\pi}{3}$，对一切 $x \ge 1$ 无条件成立！）**：
  $$|\psi(x) - x| \le \frac{\pi}{3\cdot 10^{12}}\,x + 113.67\sqrt{x}, \qquad \sum_{n\le x}\frac{\Lambda(n)}{n} = \log x - \gamma + O^*\!\left(\frac{\pi}{3\cdot 10^{12}} + \frac{113.67}{\sqrt{x}}\right).$$

## 4. 关键方法机制与本仓工具库衔接

1. **Fourier 平滑 Perron 公式 + 单侧 Beurling–Selberg 夹逼 + 接缝围道移位**：
   - Lemma 2.1 与 Proposition 2.3 直接在绝对收敛边界 $\Re s = 1$ 上建立紧支集傅里叶型 Perron 恒等式（作者在 §2.1 特别注记：2025 年 3 月 3 日他们曾联系 [`kontorovich-tao-2024-pnt-plus`](./kontorovich-tao-2024-pnt-plus.md) 项目指出其 Lemma 1 中一条冗余假设，使两者现已逻辑等价！）；
   - 利用 $a_n \ge 0$ 与精确恒等式 $S_\sigma(x) = x^{-\sigma}\sum_n a_n \frac{x}{n} I_\lambda(\frac{T}{2\pi}\log\frac{n}{x})$（$\lambda = 2\pi(\sigma-1)/T$），将非光滑截断和转化为寻找 $\widehat{\varphi_-} \le I_\lambda \le \widehat{\varphi_+}$ 且 $\operatorname{supp}(\varphi_\pm) \subset [-1, 1]$ 的 $L^1(\mathbb{R})$ 极值逼近问题（Proposition 2.4），直接调用 Graham–Vaaler (1981) 最优解；
   - 由于极值权 $\varphi_\pm$ 在 $[-1, 0]$ 与 $[0, 1]$ 上分别等于不同解析函数，§5 将积分拆为上下两半并向左移位，在实轴接缝 $\mathcal{C}$ 处汇总为可显式估计的残差积分 $I_{+,\mathcal{C}}(T)$。
2. **与本仓工具库衔接**：
   - **极佳的 Lean 4 形式化与工程目标**：Corollary 1.3 两条公式无需分片查表即覆盖**全部 $x \ge 1$**，直接服务于本仓 `ExplicitChebyshevMertensKit` 与 `MERTENS_PEER_LEARNING`（尤其是 $\sum_{n\le x}\Lambda(n)/n = \log x - \gamma + O^*(1.048\cdot 10^{-12} + 113.67/\sqrt{x})$ 的极简 Mertens 第一型显式界！）；
   - Theorem 1.1 的紧支集谱公式同样可直接应用于 $\mu^2(n)$（无平方因子数，$A(s) = \zeta(s)/\zeta(2s)$）、$\varphi(n)/n$（$A(s) = \zeta(s)/\zeta(s+1)$）及（经 §10.2.2 高阶极点推广后）$d(n)$ 等哥猜筛法与尾项估计中常见的非负算术函数，与 `MontgomeryExplicitFormulaKit` 形成完美互补。

## 5. 已知勘误、边界局限与排雷警示

1. **【相对误差底板 $\frac{\pi}{T}$ 与超大 $x$ 切换界】**：因为不调用零点自由区，Corollary 1.3 在 $x \to \infty$ 时停留在相对误差底板 $\frac{\pi}{3\cdot 10^{12}} \approx 1.0472 \times 10^{-12}$。在中大范围（覆盖至约 $x \sim e^{2280}$ 乃至更高）它远比旧式显式界简洁尖锐；但在 $x$ 极大、零点自由区衰减项 $C(\log x)^\beta e^{-c\sqrt{\log x}}$ 跌破 $1.047\times 10^{-12}$ 之后，应切换回 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) 或 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md)。
2. **【变号有界函数勿套用本文】**：作者在 §1.2 明确提醒，若对 Möbius 函数 $\mu(n)$ 强行平移为 $\mu(n)+1 \ge 0$ 套用 Theorem 1.1 会白白损失**因子 $2$**；估计 $M(x) = \sum_{n\le x}\mu(n)$ 等有界变号函数请直接使用作者的姊妹篇 `arXiv:2511.14736v1`（*Optimal bounds for sums of bounded arithmetic functions*）。
3. **【预印本元数据与 HTML 排版小注记】**：`arXiv:2512.15709v1` 正式发布日期为 `2025-12-17`（其 arXiv HTML 自动重编译页眉因 `\today` 宏显示后续编译日期，规范引用以 `2025-12-17` 为准）；另 Proposition 2.4 式 (2.12) 末尾在 HTML 渲染中遗留了一处无害的字面 `\begin{comment}` 宏字符。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 前沿核查（`arXiv:2512.15709v1` 全文 HTML §§1–3 逐式审计 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §6 独立复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2512.15709v1` HTML 原文 §§1–3（约 48.7 KB，含 Theorem 1.1、Corollaries 1.2–1.3、Lemmas 2.1–2.2、Propositions 2.3–2.4 与 Proposition 3.1 完整证明），并用纯标准库 Python 复核了 Fejér 核极值恒等式与实证振幅、`113.67` 常数推导及 $x \le 20{,}000$ 上四类非负算术函数；**未读取截断后的 §§4–10 及附录 A–C（含 Graham–Vaaler 核显式估计与 §7–9 对 $\Lambda(n)$ 零点求和及接缝积分的具体界定）**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §6）**：
  - Proposition 3.1 代数极值恒等式验证：对 $T \in \{2, 10, 100\}$ 精确验得 $\frac{2\pi}{T}\frac{e^{2\pi/T}}{e^{2\pi/T}-1} = \frac{\pi}{T}\coth\frac{\pi}{T} + \frac{\pi}{T}$ 与 $\frac{2\pi}{T}\frac{1}{e^{2\pi/T}-1} = \frac{\pi}{T}\coth\frac{\pi}{T} - \frac{\pi}{T}$（误差 $< 10^{-13}$）；在 $T=2, K=40$ 上直接计算非负序列 $a_n = F_{40}(2\log n) \ge 0$ 的真实均值，在 $x_{\mathrm{trough}} = 10935$ 与 $x_{\mathrm{peak}} = 14041$ 处实测峰谷均值 **`2.798` / `0.238`**（剧烈横跨中心 $\frac{\pi}{2}\coth\frac{\pi}{2} = 1.713$，直逼理论边界 $3.284 / 0.142$！）；
  - Corollary 1.2 $\to$ 1.3 常数精确复核：取 $T = 3\cdot 10^{12} + 1 + \frac{\pi}{3}$，算得 $C_T = \frac{1}{2\pi}\log^2\frac{T}{2\pi} - \frac{1}{6\pi}\log\frac{T}{2\pi} = \mathbf{113.6689} < 113.67$（精确吻合原文 5 位有效数字！）；
  - 全量 $1 \le x \le 20{,}000$ 逐点验证 Corollary 1.3 对 $\psi(x)$ 与 $\sum_{n\le x}\Lambda(n)/n$ 的两条显式界全部以大余量通过；
  - 典型非负算术函数 $x = 20{,}000$ 实测偏差：$|\sum \mu^2(n) - \frac{6}{\pi^2}x| = 1.46$，$|\sum d(n) - x(\log x + 2\gamma - 1)| = 18.62$，$|\sum \frac{\varphi(n)}{n} - \frac{6}{\pi^2}x| = 0.25$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Theorem 1.1（$x > T$）、Corollary 1.2（$T \ge 10^7, x > \max(T, 10^9)$）与 Corollary 1.3（全体 $x \ge 1$）量化严密；
  - `log_and_boundary_terms`: `PASS` — 中心偏移 $\frac{\pi}{T}\coth\frac{\pi}{T}$ 与 $\sigma = 1$ 极限均精细处理；
  - `sign_and_parity`: `PASS` — 非负性假设 $a_n \ge 0$ 与单侧夹逼方向无误，且明确区分变号情形；
  - `effectiveness_clarity`: `PASS` — 全常数显式简洁且经 Proposition 3.1 证得主项常数最优；
  - `circularity_hidden_assumptions`: `PASS` — 仅依赖有限高度谱信息（如 Platt–Trudgian 2021），无需零点自由区；
  - `scaling_edge_cases`: `CAVEAT` — 存在固定相对误差底板 $\frac{\pi}{T}$，超大 $x$ 需切回零点自由区 PNT 界；
  - `citation_and_errata`: `CAVEAT` — 未评审 v1 预印本；记录了 HTML 自动编译日期宏与式 (2.12) 末尾 `\begin{comment}` 渲染小瑕疵；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §6 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2512.15709` · `https://arxiv.org/e-print/2512.15709` · `https://arxiv.org/pdf/2512.15709.pdf`
- 姊妹篇（有界变号算术函数与 $M(x)$）：`https://arxiv.org/abs/2511.14736`
- 上下游关联文献：[`buthe-2016-partial-rh-pi`](./buthe-2016-partial-rh-pi.md) · [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) · [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) · [`kontorovich-tao-2024-pnt-plus`](./kontorovich-tao-2024-pnt-plus.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算脚本。
