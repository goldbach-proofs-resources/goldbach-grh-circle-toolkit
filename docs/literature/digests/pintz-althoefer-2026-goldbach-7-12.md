# The Goldbach exceptional set: an exponent of 7/12 and conditional refinements (`pintz-althoefer-2026-goldbach-7-12`)

## 1. 元信息与适用定位

- **规范 ID**：`pintz-althoefer-2026-goldbach-7-12`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：János Pintz, Ingo Althöfer，[`arXiv:2610.15559v1`](https://arxiv.org/abs/2610.15559)（2026-10-11，CC BY 4.0，未同行评审工作稿）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（全文 HTML 6 节逐式核查确认全部解析推导与有理代数均严谨自洽；关键排雷在于**全文并非经典无条件**——Theorem 1 条件于一致无零点半平面 $\mathrm{H}_{\theta_0}$ 与 MPR 2026，Corollary 2 显式以黑盒调用未审 OpenAI 7/8 预印本，Theorem 3 独立于 MPR/OpenAI 但条件于 $\mathrm{H}_\theta$ ($1/2 \le \theta \le 2/3$）；此外 **§6 明确披露 ChatGPT 深度协助且声明本工作稿尚不代表人类作者对每一陈述的最终批准**）
- **核心假设**：条件于一致 Dirichlet 无零点半平面 $\mathrm{H}_{\theta_0}$ / $\mathrm{H}_\theta$（`conditional-other`、`grh`）；隐含常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：障碍 `B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures`；模块 `MajorArcGRH`、`TwistedPrimeSumGRH`、`MontgomeryExplicitFormulaKit`；上下游关联 [`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)、[`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)、[`maynard-pandey-radziwill-2026-exponential-sums-primes`](./maynard-pandey-radziwill-2026-exponential-sums-primes.md)、[`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md) 与 [`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)

## 2. 核心问题与一页导读

记 $E(X) = \#\{4 \le n \le X : 2\mid n,\ n \neq p+q\}$ 为哥德巴赫例外偶数计数函数。无条件记录自 Montgomery–Vaughan (1975) $X^{1-\delta}$ 演进至 Lu (2010) $X^{0.879}$、Pintz (2018) $X^{0.72}$ 及 Zhao (2025) $X^{0.709}$；而在完整 GRH（即 $\mathrm{H}_{1/2}$）下 Hardy–Littlewood (1924) 给出 $X^{1/2+\varepsilon}$。随着 2026 年 8 月 Maynard–Pandey–Radziwiłł（[`maynard-pandey-radziwill-2026-exponential-sums-primes`](./maynard-pandey-radziwill-2026-exponential-sums-primes.md)）突破 Vinogradov $4/5$ 至 $19/24$，以及 2026 年 9 月底 OpenAI Math Release 宣称全部 Dirichlet $L$-函数存在一致无零点半平面 $\operatorname{Re} s > 7/8$（[`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md)），自然问题随之浮现：在任意严格小于 $1$ 的一致零点上界 $\mathrm{H}_{\theta_0}$ 下，哥德巴赫例外集能压到多小？

Pintz 与 Althöfer (2026) 给出极其干净的两段式回答：(1) 只要任意固定 $\theta_0 < 1$（哪怕 $11/12$，不限于 $7/8$），主弧显式公式（Pintz 2023，主弧宽达 $P \sim X^{4/9-\delta}$）的广义例外零点即被完全清空，从而直接受控于 MPR 的次弧 $19/24$ 界，得到 $E(X) \ll_{\theta_0, \varepsilon} X^{7/12 + \varepsilon}$；(2) 若进一步假设 $\mathrm{H}_\theta$（$1/2 \le \theta \le 2/3$），则**完全不依赖 MPR 与 OpenAI**，仅凭经典固定模零点密度估计即可证得严格低于 $7/12$ 的连续曲线 $E(X) \ll_{\theta,\varepsilon} X^{g(\theta)+\varepsilon}$，平滑插值至 GRH 的 $g(1/2) = 1/2$！

## 3. 核心定理、边界与定量结果

对 $1/2 \le \theta < 1$，记 $\mathrm{H}_\theta$ 为「全部本原 Dirichlet $L$-函数（含 $\zeta(s)$）的每个非平凡零点均满足 $\operatorname{Re}\rho \le \theta$」。

- **Theorem 1（任意固定无零点半平面下的 $7/12$ 指数）**：若存在固定 $1/2 \le \theta_0 < 1$ 使 $\mathrm{H}_{\theta_0}$ 成立，则对一切 $\varepsilon > 0$，
  $$E(X) \ll_{\theta_0, \varepsilon} X^{7/12 + \varepsilon} \qquad \left(\frac{7}{12} = 2\cdot\frac{19}{24} - 1 \approx 0.583333\right).$$
  - **Corollary 2**：将 OpenAI Math Release family 003（`commit fd4aeeb2ee4f`）宣称的一致 $\mathrm{H}_{7/8}$ 作为外部黑盒代入，立得 $E(X) \ll_\varepsilon X^{7/12 + \varepsilon}$（作者明示本文不重证该输入，且 $7/8$ 仅影响 $X$ 的下门槛 $\log X > H/(1-\theta_0)$，不影响指数 $7/12$）。
- **Theorem 3（完全经典的条件细化曲线，独立于 MPR 与 OpenAI）**：若 $\mathrm{H}_\theta$ 对某固定 $1/2 \le \theta \le 2/3$ 成立，则对一切 $\varepsilon > 0$，
  $$E(X) \ll_{\theta, \varepsilon} X^{g(\theta) + \varepsilon}, \qquad g(\theta) = 2\theta - \frac{3}{2} + \frac{3(1-\theta)}{2-\theta} = \frac{\theta(5 - 4\theta)}{2(2-\theta)}.$$
  由于 $g'(\theta) = 2 - \frac{3}{(2-\theta)^2} \ge \frac{5}{16} > 0$ 且 $g(2/3) = 7/12$，每一固定 $\theta < 2/3$ 均给出严格低于 $7/12$ 的指数（§4.5 精确有理数表）：

| 零点实部上界 $\theta$ | 精确例外集指数 $g(\theta)$ | 小数值 | 相对 $7/12$ 节省 |
| :--- | :--- | :--- | :--- |
| $2/3$ | $7/12$ | $0.583333\ldots$ | $0$ |
| $13/20$ | $26/45$ | $0.577777\ldots$ | $1/180$ |
| $5/8$ | $25/44$ | $0.568181\ldots$ | $1/66$ |
| $3/5$ | $39/70$ | $0.557142\ldots$ | $11/420$ |
| $7/12$ | $28/51$ | $0.549019\ldots$ | $7/204$ |
| $1/2$（GRH） | $1/2$ | $0.500000$ | $1/12$ |

  压破 $0.55 = 11/20$ 的精确充分门槛为 $\theta < \frac{61 - \sqrt{201}}{80} = 0.5852819140\ldots$。
- **Section 5（Guth–Maynard 零点密度比较诊断）**：$D_{\text{GM}}(\sigma) = \frac{15(1-\sigma)}{3+5\sigma} < \frac{3(1-\sigma)}{2-\sigma} \iff \sigma > \frac{7}{10}$；因 Theorem 3 仅在 $[1/2, 2/3] < 7/10$ 上运作，即便存在同指数的固定模族界亦无法改进 $g(\theta)$。

## 4. 关键方法机制与本仓工具库衔接

1. **Theorem 1 主次弧配平（§§2–3）**：取 $P_0 = X^{4/9-\delta}$（$0 < \delta < 1/72$）使 $P \in [X^{4/9-2\delta}, X^{4/9-\delta}]$；在 $\mathrm{H}_{\theta_0}$ 下当 $\log X > H/(1-\theta_0)$ 时 Pintz 主弧公式 (2.2) 仅剩主项 $\mathfrak{S}(n)n \ge cX$；对下截断 $S_X(\alpha) = \sum_{X_1 < p \le X} (\log p) e(p\alpha)$ 分别在 $Y=X$ 与 $Y=X_1$ 调用 MPR 界并证明无 $X_1$ 平凡损失，得 $\sup_{\mathfrak{m}(P)} |S_X(\alpha)| \ll_\eta X^\eta(X/\sqrt{P} + X^{19/24})$；Bessel 与 Parseval 立即给出 $E(X) - E(X/2) \ll_\eta X^{2\eta}\log X (X/P + X^{7/12})$，因 $5/9 + 2\delta < 7/12$（间隙 $\frac{7}{12} - \frac{5}{9} = \frac{1}{36} = 2\cdot\frac{1}{72}$），立得 $X^{7/12+\varepsilon}$！
2. **Theorem 3 指数光滑法与固定模零点密度（§4）**：改用指数光滑素数和 $F_X(\alpha) = \sum_{m \ge 1} \Lambda(m) e^{-m/X} e(m\alpha)$（绕过尖锐截断，Mellin 变换直接为 $\Gamma(s)$），取主弧 $P = X^{1/3}$ 并调用 Montgomery (1971 Thm 12.1) / Wolke (2005 eq. 2.2.5) 固定模零点密度 $N_q(\sigma, U) \ll (qU)^{3(1-\sigma)/(2-\sigma)}\log^9(qU)$，在 $B \ll \sqrt{X}$ 上得一致误差 $O_{\theta,\eta}(X^{a(\theta)+\eta})$（$a(\theta) = \theta - \frac{1}{4} + \frac{3(1-\theta)}{2(2-\theta)}$），由 Bessel 不等式得 $g(\theta) = 2a(\theta)-1$。相比仅用总零点数 $O(qU\log(qU))$ 所得 $2\theta - 1/2$（需 $\theta < 13/24$ 才胜 $7/12$），固定模密度把门槛大幅放宽至 $\theta < 2/3$！
3. **与本仓工具库衔接**：§4 的指数光滑 $F_X(\alpha)$、主弧模型 $V_X(\alpha)$ 及 Ramanujan 和展开与本仓 `MajorArcGRH`、`TwistedPrimeSumGRH`、`MontgomeryExplicitFormulaKit` 高度同构；在 2026 年末 GRH 形式化推进（[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）及 GRH 例外集 $69/200 = 0.345$（[`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)）之后，本文的长期方法价值在于把「任意准 RH 半平面 $\theta_0 < 1$」与「中等 $\theta \in [1/2, 2/3]$」对哥猜例外集的定量杠杆清晰模块化，但依然受制于 `B09-grh-pointwise-single-log-gap` 与 `B11-beyond-grh-zero-conjectures` 屏障。

## 5. 已知勘误、边界局限与排雷警示

1. **【必读】§6 AI 使用披露与「工作稿未获最终全面背书」声明**：全文 §6 公开声明 ChatGPT（OpenAI）协助提出并推导了条件指数 $g(\theta)$、检查代数与参数范围、展开圆法论证及排版 LaTeX，且末句原文写明 *"The human authors retain responsibility for the final mathematical content, references, and [posting], and **this working draft does not represent their final approval of every statement**."*（作者原稿用词见 arXiv 原文）。尽管我们已独立逐式核查全部 6 节推导并确认未发现数学错误，引用时仍必须标明该工作稿状态！
2. **明确区分三套依赖链，严禁误标为经典无条件**：
   - Theorem 1 依赖 $\mathrm{H}_{\theta_0}$ 与未审预印本 MPR (`arXiv:2608.14777v1`)；
   - Corollary 2 额外以黑盒调用未审 OpenAI Math Release family 003 Quasi-RH（[`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md)）；
   - Theorem 3 仅依赖 $\mathrm{H}_\theta$（$1/2 \le \theta \le 2/3$）与经典 Montgomery/Wolke 文献，完全独立于 MPR 与 OpenAI。
3. **与 2026-11/12 后续进展的坐标关系**：若采纳完整 GRH（$\theta = 1/2$），Theorem 3 仅还原经典 Hardy–Littlewood 的 $1/2$，而已被 [`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md) 压低至 $69/200 = 0.345$；全部隐含常数均为非有效存在性常数（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`arXiv:2610.15559v1` 完整全文 HTML §§1–6 逐式审计 + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §5 精确有理分数验算）
- **核查范围声明**：本次核查**完整无截断通读**了 `arXiv:2610.15559v1` 全部 6 节 HTML 正文（约 41 KB，含引言、主次弧证明、指数光滑 Lemma 4 围道移线、§4.5 数值表、§5 Guth–Maynard 对比、§6 AI 声明与全部 13 条参考文献），并用 Python 精确复验了全部有理恒等式与数值门槛；未独立重证外部引用的 Pintz (2023)、OpenAI family 003 与 MPR (2026)。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §5）**：
  - Theorem 1 主次弧精确检验：$2(19/24)-1 = 7/12$，$1 - 4/9 = 5/9$，间隙 $7/12 - 5/9 = 1/36 = 2(1/72)$（精确吻合 $\delta < 1/72$）；
  - Theorem 3 全部 6 行表格与恒等式校验：$2a(\theta)-1 = 2\theta - 3/2 + \frac{3(1-\theta)}{2-\theta} = \frac{\theta(5-4\theta)}{2(2-\theta)}$ 在 $\theta \in \{2/3, 13/20, 5/8, 3/5, 7/12, 1/2\}$ 上精确产出 $\{7/12, 26/45, 25/44, 39/70, 28/51, 1/2\}$，$h'(\theta) \ge 5/32$、$g'(\theta) \ge 5/16$、$7/12 - 25/44 = 1/66$；
  - 二次方程 $40\theta^2 - 61\theta + 22 = 0$（判别式 $201$）精确根 $\theta_* = \frac{61-\sqrt{201}}{80} = 0.5852819140$，$|g(\theta_*) - 0.55| < 10^{-14}$；朴素计数阈值 $2(13/24) - 1/2 = 7/12$；§5 交点 $D_{\text{GM}}(7/10) = D_{\text{Ing}}(7/10) = 9/13$；
  - 8 阶哥猜例外集梯队严格排序断言：$69/200\ (0.345) < 1/2 < 25/44 < 7/12 < 3/5 < 0.709 < 0.72 < 0.879$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 清晰界定 $\mathrm{H}_{\theta_0}$ 与 $\mathrm{H}_\theta$ 的一致量化及 $\delta, H, X$ 选取顺序；
  - `log_and_boundary_terms`: `PASS` — 显式处理了 $S_X(\alpha)$ 下截断 $X_1$ 与 $R_\Lambda(n)$ 素数幂移除项 $O(\sqrt{X}\log^3 X)$；
  - `sign_and_parity`: `PASS` — 仅统计偶数 $4 \le n \le X$，排除 $n = 2$，奇异级数 $\mathfrak{S}(n) \ge 2C_2 > 0$；
  - `effectiveness_clarity`: `CAVEAT` — 全部隐含常数依赖 $(\theta, \varepsilon)$ 且非有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — Theorem 1 / Corollary 2 显式依赖未审 MPR 2026 与 OpenAI 7/8 预印本，Theorem 3 条件于 $\mathrm{H}_\theta$；
  - `scaling_edge_cases`: `PASS` — $P = X^{4/9-\delta}$、$P = X^{1/3}$ 与 $g(\theta)$ 边界端点 $1/2, 2/3$ 全部精确闭合；
  - `citation_and_errata`: `CAVEAT` — 未同行评审工作稿，§6 声明 ChatGPT 深度协助且不代表人类作者对每一陈述的最终批准；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §5 全部有理恒等式、导数下界与 8 阶梯队断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2610.15559` · `https://arxiv.org/e-print/2610.15559` · `https://arxiv.org/pdf/2610.15559.pdf`（CC BY 4.0）
- 关联文献对照：[`maynard-pandey-radziwill-2026-exponential-sums-primes`](./maynard-pandey-radziwill-2026-exponential-sums-primes.md) · [`openai-2026-quasi-rh-seven-eighths`](./openai-2026-quasi-rh-seven-eighths.md) · [`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)
- **版权红线说明**：CC BY 4.0 开放获取预印本；本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、全文核查摘要与精确有理验算脚本。

---

## Pintz–Althöfer 的 \(7/12\) 例外集界及更强零点假设

### 1. 元信息与适用定位

János Pintz、Ingo Althöfer，arXiv:2610.15559v1，2026-10-11。本文献卡重点核对 Theorems 1、3 的推导接口和 Corollary 2 的上游依赖。数学难度高，完整 Lean 形式化难度很高。优先复用 Bessel–Parseval 的计数归约，解析估计保留独立输入。 [预印本原文](https://arxiv.org/html/2610.15559v1)

### 2. 核心问题与一页导读

记 \(H_\theta\) 为同一个 \(\theta\) 控制所有本原 Dirichlet \(L\)-函数的所有非平凡零点实部，包含导子为 1 的情形。文章有两条推导。第一条用固定零点边界处理主弧，再用新的素数指数和限制次弧。第二条用更强的零点边界直接建立全局近有理点的指数和模型。

### 3. 可复用定理与引理清单

- **Theorem 1 与 (3.2)–(3.3)。** 假定 \(H_{\theta_0}\) 对某个固定 \(\theta_0<1\) 成立，结合 [Maynard–Pandey–Radziwiłł Theorem 1.1](https://arxiv.org/html/2608.14777v1#S1)，得到对每个 \(\varepsilon>0\) 的 \(E(X)\ll_{\theta_0,\varepsilon}X^{7/12+\varepsilon}\)。MPR 的 \(19/24\) 出现在指数和上界中，同时还有依赖有理逼近参数的项。
- **Corollary 2。** 取 \(\theta_0=7/8\)，并调用 [原论文固定版本的 Theorem 1.1](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf)。其 [Lean 范围说明](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/docs/003.md) 报告统一无零区的形式化范围。将该输入与本篇哥猜应用分别核查。
- **Theorem 3 与 (4.1)、(4.5)。** 在 \(1/2\le\theta\le2/3\) 且 \(H_\theta\) 下，得到 \(E(X)\ll_{\theta,\varepsilon}X^{g(\theta)+\varepsilon}\)，其中 \(g(\theta)=\theta(5-4\theta)/(2(2-\theta))\)。这一条调用经典的固定模数零点密度界，无需 MPR 的指数和估计。取 \(\theta=5/8\) 时 \(g=25/44\)。

### 4. 核心证明思路与形式化切入点

在一个二进区间内，主弧给出量级为 \(X\) 的正下界。对例外偶数，次弧的对应 Fourier 系数绝对值至少为该量级。先用 Bessel 将这些系数的平方和转为次弧四次矩，再用次弧一致上界的平方乘全圆 \(L^2\) 界。\(19/24\) 由此给出 \(2(19/24)-1=7/12\)。另一项是 \(X/P\)。原文选择 \(X^{4/9-2\delta}\le P\le X^{4/9-\delta}\)，且 \(0<\delta<1/72\)，从而 \(5/9+2\delta<7/12\)。

可先形式化这个有限计数接口，把两条分析输入写成明确假设。比较 [同余方差模块](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) 的 Fourier 和方差工具时，仍需匹配 (3.2) 中的区间、积分域和权重。另可对照 [平滑主弧公式](./bhowmik-grimmelt-2026-goldbach-exceptional-set.md) 与 [无附加零点假设的 Zhao v2 界](./zhao-2025-goldbach-exceptional-set.md)。

### 5. 已知勘误、边界局限与排雷警示

- 有限高度核验或有限模数白名单不足以提供 Theorem 1 的统一零点边界。
- \(7/8\) 可代入 Theorem 1，但超出 Theorem 3 的参数区间。Theorem 1 一旦解决主弧正性，固定边界的小幅改善不会改变这个推导的次弧指数。
- \(g(\theta)\) 与 \(7/12\) 的严格比较还要给 \(\varepsilon\) 留余量。例如 \(\theta=5/8\) 时差为 \(1/66\)。
- §1 提到的未发表 \(0.684\) 计算链不用于本文两条定理。引文里的 Zhao \(0.709\) 对应旧版。本文两种结论都控制例外数，均允许仍有例外。

### 纸笔核查记录

核对原文 Theorems 1、3、Corollary 2、(2.4)–(2.6)、(3.1)–(3.3)、(4.1) 和 §4.5。查验 MPR 定理中的 \(B=\max(q,qX|\beta|)\) 项和 \(19/24\) 项，并核对固定版本的 \(7/8\) 来源与形式化范围。从精确分数复算 \(7/12\)、\(25/44\)、\(1/66\) 及两个参数边界。未重证引入的解析结果或重放 Lean。

### 7. L3 正文与源码获取指引

[Pintz–Althöfer 官方 PDF](https://arxiv.org/pdf/2610.15559v1) · [MPR 官方 PDF](https://arxiv.org/pdf/2608.14777v1) · [Pintz Part I 期刊版](https://doi.org/10.4064/aa220728-31-3)
