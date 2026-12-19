# The exceptional set of the Goldbach problem (`bhowmik-grimmelt-2026-goldbach-exceptional-set`)

## 1. 元信息与适用定位

> 以下原核查基于 arXiv v2。文末补充期刊版核查，引用 Proposition 7.5 时请区分对数幂 9（期刊版）与 5（v2）。

- **规范 ID**：`bhowmik-grimmelt-2026-goldbach-exceptional-set`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Gautami Bhowmik（Université de Lille）、Lasse Grimmelt（University of Cambridge），`arXiv:2607.27282v2`（2026-08-13；v1 于 2026-07-29；期刊版见 [Analysis Mathematica 52, 767–808](https://doi.org/10.1007/s10476-026-00191-z)，献给 János Pintz 75 岁寿辰）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（系统综述从 Hardy–Littlewood 到 Pintz $X^{0.72}$ 的百年演进，并贡献两项新成果：**§7 全零点光滑主弧均方公式 Proposition 7.5** 与 **§8 低尺度稀疏 Hardy–Littlewood 排除 Siegel 零点 Theorem 8.2**；**实测排雷**：本次精读捕获 §7.5 将零点截断高度 $N/T_q$ 倒印为 $T_q/N$、Lemma 7.6 遗留未定义记号 $c_\phi$ 及 Lemma 7.2/7.3 中 $T_q$ 对 $N$ 依赖的记号疏漏）
- **核心假设**：§§1–7 为无条件解析结果（`unconditional`）；§8 Theorem 8.2 为条件命题（`conditional-other`：稀疏双边 Hardy–Littlewood 界 $\implies$ 无 Siegel 零点）；常数**非显式有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures`、`B12-green-tao-and-moments` · `MajorArcSingular`、`GallagherMeanSquareKit`、`ZetaZeroDensityKit`、`BinaryBridgeAndRecentGoldbachKit`；紧密对照 [`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)、[`lu-2010-goldbach-exceptional-set`](./lu-2010-goldbach-exceptional-set.md)、[`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md) 与 [`pintz-althoefer-2026-goldbach-7-12`](./pintz-althoefer-2026-goldbach-7-12.md)

## 2. 核心问题与一页导读

记二元哥猜例外集 $\mathcal{E}(X) = \{2 < N \le X,\ 2\mid N : N \ne p_1 + p_2\}$。本文前六节以极其清晰的脉络梳理了控制 $|\mathcal{E}(X)|$ 的完整方法论阶梯：从朴素素数模型与 Ramanujan 和奇异级数（§2）、Hardy–Littlewood 条件界 $X^{2\Theta - 1/2 + \varepsilon}$（§3，Theorem 3.1）、Siegel–Walfisz + Vinogradov 的首次无条件零密度界（§4）、Montgomery–Vaughan (1975) 借助 Gallagher 引理与广义奇异级数获得的首次幂次节省 $X^{1-\delta}$（§5），直至 Pintz (2018/2023) 将近 $1$ 的广义例外零点单独提取并约化为类 Linnik 准对角和所获的 $|\mathcal{E}(X)| < X^{0.72}$（§6）。

本文真正的原创亮点在于最后两节：
1. **§7（光滑主弧全显式公式）**：舍弃 Montgomery–Vaughan 粗暴取绝对值的 Gallagher 引理，也突破 Pintz 仅保留有限个近 $1$ 零点的截断，用光滑 Ramanujan 核 $b_R(n) = \sum_{q\le R} c_q(n) G_{T_q}(n)$ 使得导子 $\le R = X^\vartheta$（$0 < \vartheta < 4/9$）的**全部**（平凡与非平凡）Dirichlet $L$-函数零点都显式保留在均方展开式中；
2. **§8（稀疏 Hardy–Littlewood 排除 Siegel 零点）**：利用 Pintz 例外零点显式公式，证明只需在 $X = \widetilde{r}^A$（$A > 5/2$）处除去至多 $X^{3/5}$ 个例外倍数之外成立双边界 $\delta\mathfrak{S}(N)N \le r_2(N) \le (2-\delta)\mathfrak{S}(N)N$，即可排除模 $\widetilde{r}$ 的 Siegel 零点，尺度上显著低于 Matomäki–Merikoski (2023) 所需的 $N \ge \widetilde{r}^{10}$。

## 3. 核心定理、边界与定量结果

以下全部命题与参数均直接提取自 `arXiv:2607.27282v2` 全文 HTML：

- **综述核心脉络（§§3–6）**：
  - Theorem 3.1（Hardy–Littlewood 条件界）：若所有 Dirichlet $L$-函数零点实部 $\le \Theta < 3/4$，则 $|\mathcal{E}(X)| \ll_\varepsilon X^{2\Theta - 1/2 + \varepsilon}$（GRH $\Theta = 1/2$ 给出 $X^{1/2+\varepsilon}$）；
  - Theorem 5.1（Montgomery–Vaughan 1975）：无条件存在 $\delta > 0$ 使 $|\mathcal{E}(X)| \ll X^{1-\delta}$；
  - Theorem 6.3 & Proposition 6.4（Pintz 2018/2023）：对 $0 < \varepsilon < \vartheta < 4/9 - \varepsilon$ 写出广义例外零点主弧公式，并证 $\vartheta < 0.28$ 时 $S_0 < 1-\varepsilon$，给出 $|\mathcal{E}(X)| < X^{0.72}$。
- **Proposition 7.5（全新：全零点光滑主弧均方公式）**：取光滑权 $\phi \in C_c^\infty(1/5, 4/5)$（$\int_0^1 \phi(t)\phi(1-t)\,\mathrm{d}t = 1$），设 $R = X^\vartheta$（$0 < \vartheta < 4/9$），$\eta = R^{-1/4}$，$T_q = \eta X q/R$。记 $\mathcal{Z}_R$ 为全部导子 $\le R$ 的本原 Dirichlet $L$-函数的**全部**零点（含平凡与非平凡）配对 $(\rho, \chi)$，则
  $$\sum_{N \le X} \bigl|r_\phi(N) - N\mathfrak{S}(N) - \mathcal{M}(N; R) - \mathcal{Z}(N; R)\bigr|^2 \ll \bigl(X^{3-\vartheta} + X^{13/5}\bigr)(\log X)^5,$$
  其中 $\mathcal{M}(N;R)$ 为极点-零点混合项，$\mathcal{Z}(N;R)$ 为零点-零点双和，阿基米德因子 $I_q^\phi(N; \rho_1, \rho_2)$ 由 **Lemma 7.6** 控制：
  $$\bigl|I_q^\phi(N; \rho_1, \rho_2)\bigr| \ll_A N^{\operatorname{Re}(\rho_1+\rho_2)-1} \Bigl(1 + \bigl(|\operatorname{Im}\rho_1| + |\operatorname{Im}\rho_2|\bigr)\tfrac{T_q}{N}\Bigr)^{-A},$$
  且当 $|\operatorname{Im}(\rho_1+\rho_2)| T_q \le N$ 时恢复加权 Beta 积分 $B_\phi(\rho_1, \rho_2) N^{\rho_1+\rho_2-1} + O(\dots)$。
- **Theorem 8.2（全新：稀疏双边 Hardy–Littlewood $\implies$ 无 Siegel 零点）**：固定 $A > 5/2$ 与 $\delta \in (0, 1)$。存在 $c = c(\delta) > 0$ 与 $r_0 = r_0(A, \delta)$，使对任意 $\widetilde{r} \ge r_0$ 及 $X = \widetilde{r}^A$，若对 $[X/2, X]$ 中除至多 $X^{3/5}$ 个例外以外的全部满足 $\widetilde{r}\mid N$ 的偶数 $N$ 均成立
  $$\delta\,\mathfrak{S}(N) N \le r_2(N) \le (2-\delta)\,\mathfrak{S}(N) N,$$
  则任意模 $\widetilde{r}$ 的本原实 Dirichlet 特征 $\widetilde{\chi}$ 均无实零点 $\widetilde{\beta} > 1 - c/\log X$。

## 4. 关键方法机制与本仓工具库衔接

1. **光滑 Ramanujan 主弧核替代锐截断（§7）**：利用 $b_R(n) = \sum_{q\le R} c_q(n) G_{T_q}(n)$（离散 Fourier 变换 $\widehat{b_R}(\alpha) = \sum_{q\le R} \sum_{a\bmod q}^* \widehat{G_{T_q}}(\alpha - a/q)$），在 $10 R^2 \le \eta X$ 下主弧误差仅 $O(\eta^2)$，选最优 $\eta = R^{-1/4}$ 得到 $R < (X/10)^{4/9}$；物理空间中 $G_{T_q}(N - n_1 - n_2)$ 与 $\phi(n_i/N)$ 皆光滑紧支于 $(N/5, 4N/5)$，从而允许对 $n_2, n_1$ 连续两次施用光滑显式公式（Lemma 7.4），彻底保留全部零点的相位结构。
2. **Siegel 零点正负号二分法（§8）**：对 $\widetilde{r} \mid N$，广义奇异级数精确满足 $\mathfrak{S}(\widetilde{\chi}, \widetilde{\chi}, N) = \widetilde{\chi}(-1)\mathfrak{S}(N)$；于是若存在近 $1$ 实零点，由 Deuring–Heilbronn 排斥其他零点后，$r_2(N) \approx (1 + \widetilde{\chi}(-1))\mathfrak{S}(N)N$。当 $A > 5/2$ 时 $\widetilde{r}$ 的偶倍数个数 $\asymp X^{1-1/A}$ 严格超过次弧与假设允许的 $X^{3/5+\varepsilon}$ 个例外，于是 $\widetilde{\chi}(-1) = -1$ 击穿下界 $\delta$、$\widetilde{\chi}(-1) = +1$ 击穿上界 $2-\delta$。
3. **与例外集阶梯及本仓模块衔接**：
   - 在本仓例外集梯队中承上启下：[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) $\to$ [`lu-2010-goldbach-exceptional-set`](./lu-2010-goldbach-exceptional-set.md)（$0.879$）$\to$ [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)（$0.72$）$\to$ 本文 Prop. 7.5（框架次弧上限 $3/5 = 0.60$）$\to$ [`pintz-althoefer-2026-goldbach-7-12`](./pintz-althoefer-2026-goldbach-7-12.md)（$7/12 \approx 0.5833$）；
   - §7 的光滑主弧与 Beta 积分机制可直接对照本仓 `MajorArcSingular`、`GallagherMeanSquareKit` 与 `BinaryBridgeAndRecentGoldbachKit`。

## 5. 已知勘误、边界局限与排雷警示

1. **【§7.5 倒置笔误排雷】**：§7.5 末段解释式 (7.19) 时写道 `make zeros with |Im rho_i| somewhat larger than T_q/N negligible`，此处分式**上下倒置**！式 (7.19) 中衰减项为 $(1 + (|\operatorname{Im}\rho_1| + |\operatorname{Im}\rho_2|) T_q/N)^{-A}$，因 $T_q/N = \eta X q/(RN) \ll 1$，零点开始衰减的虚部阈值实为 **$N/T_q = R/(\eta q) \gg 1$**。
2. **【§7 记号不一致与 §6 文献编号错位】**：
   - Lemma 7.6 声明 $B_\phi(1,1) = c_\phi$，但式 (7.1) 已将 $\int_0^1 \phi(t)\phi(1-t)\,\mathrm{d}t$ 归一化为 $1$，且 $c_\phi$ 从未定义；
   - Lemma 7.2 与 7.3 将 $T_q$ 记作 $\eta N q/R$（含变量 $N$），但在 Lemma 7.3 对 $N \le X$ 施用 Parseval 时要求 $\widehat{b_R}(\alpha)$ 与 $N$ 无关，实际应统一取 Proposition 7.5 中的 $T_q = \eta X q/R$；
   - §6.2 第 2 段连续两次引用 Pintz 的第一、二篇论文均误作 `[20]`，Theorem 6.3 也将 `[21, Thm. 1]` 与 `[20, Thm. A]` 的篇号写反（按文末文献表 `[20]` 为第一篇 2023、`[21]` 为第二篇 2018）。
3. **【§8 定理 8.2 的双边条件与非有效性】**：不能仅凭哥猜下界 $r_2(N) > 0$ 排除偶特征 $\widetilde{\chi}(-1) = +1$ 的 Siegel 零点（偶特征反令表法数翻倍！），必须具备 $(2-\delta)\mathfrak{S}(N)N$ 上界；且 $r_0(A, \delta)$ 依赖非有效常数。
4. **【次弧 $X^{13/5}$ 天花板与窗宽缩水】**：Proposition 7.5 在 $\vartheta \ge 2/5$ 后受 Vinogradov 次弧界锁定于 $X^{13/5}(\log X)^5$（例外集停在 $X^{3/5+\varepsilon}$），且作者坦承 $\eta = R^{-1/4}$ 缩短了光滑窗 $T_q$，后续如何借 Heath-Brown 圆法避免缩窗仍属开放问题。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 前沿核查（`arXiv:2607.27282v2` 全文 HTML §§1–8 逐节审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §2 独立验算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2607.27282v2` 完整 HTML（第 1–8 节全部公式、证明与 24 条参考文献），并用纯标准库 Python 验证了全部主次弧指数、例外集单调梯队与 Theorem 8.2 的尺度与符号逻辑；**未独立复证外部引用的 Pintz [20, Thm. 1 / Main Lemma] 完整细节**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_02_bhowmik_grimmelt`，23 组断言全过）**：
  - Theorem 3.1：$2\Theta - 1/2$ 在 $\Theta = 1/2, 5/8, 3/4$ 处精确等于 $1/2, 3/4, 1$；
  - 例外集梯队严格递减：$1 > 0.879 > 0.72 > 3/5 > 7/12 > 1/2$；
  - Proposition 7.5 指数平衡：$2 + 1/4 = 9/4 \implies \vartheta < 4/9$，且 $3 - 2/5 = 13/5$（与次弧项在 $\vartheta = 2/5 < 4/9$ 处精确交汇）；
  - Lemma 7.6 倒置核验：$R = X^{2/5}, \eta = R^{-1/4}, q=1$ 时 $T_q/X = X^{-1/2} \ll 1$，而 $X/T_q = X^{1/2} \gg 1$，确证衰减门槛为 $N/T_q$；
  - Theorem 8.2 尺度与正负号二分：$A > 5/2 \iff 1 - 1/A > 3/5$，且对任意 $\delta \in (0, 1)$ 均有 $1 + (-1) < \delta$ 与 $1 + (+1) > 2 - \delta$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 综述与 §7–§8 各定理的 $\vartheta, A, \delta, X$ 依赖透明；
  - `log_and_boundary_terms`: `PASS` — Parseval 对数幂 $(\log X)^5$ 与平滑边界 $(1/5, 4/5)$ 核算自洽；
  - `sign_and_parity`: `PASS` — §8 对 $\widetilde{\chi}(-1) = \pm 1$ 分别触发下界与上界矛盾的处理精准无误；
  - `effectiveness_clarity`: `PASS` — 明确标明 Pintz 界与 Theorem 8.2 常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无循环假设，与 Matomäki–Merikoski (2023) 的逻辑互不包含关系交代诚实；
  - `scaling_edge_cases`: `CAVEAT` — Lemma 7.2/7.3 中 $T_q$ 记含 $N$ 需按 Prop. 7.5 固定为 $\eta X q/R$ 以合法施用 Parseval；
  - `citation_and_errata`: `CAVEAT` — 拟发表预印本，已捕获 §7.5 `T_q/N` 倒置笔误、Lemma 7.6 未定义 `c_phi` 及 §6.2 `[20]/[21]` 互换；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §2 全部 23 组断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页、源码与 PDF：`https://arxiv.org/abs/2607.27282` · `https://arxiv.org/e-print/2607.27282` · `https://arxiv.org/pdf/2607.27282.pdf`
- 本仓 L1 索引与验算脚本：[`bhowmik-grimmelt-2026-goldbach-exceptional-set.json`](../index.d/bhowmik-grimmelt-2026-goldbach-exceptional-set.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) · [`lu-2010-goldbach-exceptional-set`](./lu-2010-goldbach-exceptional-set.md) · [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md) · [`pintz-althoefer-2026-goldbach-7-12`](./pintz-althoefer-2026-goldbach-7-12.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、笔误排雷与独立复算代码。

---

## Bhowmik–Grimmelt 的哥猜例外集综述与平滑主弧公式

### 1. 元信息与适用定位

Gautami Bhowmik、Lasse Grimmelt，Analysis Mathematica 52 (2026), 767–808。主引用为期刊 PDF，arXiv:2607.27282v2 用于跨版本对读。数学难度高，整套公式的 Lean 形式化难度很高。峰值用途是圆法的平滑核、零点项和均方误差接口。 [期刊版](https://doi.org/10.1007/s10476-026-00191-z) · [arXiv v2](https://arxiv.org/html/2607.27282v2#S7)

### 2. 核心问题与一页导读

§§3–6 从经典圆法的几乎处处结果走到 Montgomery–Vaughan 和 Pintz 的幂次节省。§7 用平滑权重描述主弧，保留极点–极点、极点–零点、零点–零点项。§8 研究反方向的推论，即在附加表示数条件下排除某些近 1 的实零点。

### 3. 可复用定理与引理清单

- **期刊 Proposition 7.5，(7.17)，印刷页 802。** 取 \(R=X^\vartheta\)、\(0<\vartheta<4/9\)、\(\eta=R^{-1/4}\)。扣除主项与两类零点修正项后，平滑卷积的均方余量为 \(O((X^{3-\vartheta}+X^{13/5})(\log X)^9)\)。arXiv v2 同号公式写成 \((\log X)^5\)。
- **Lemma 7.6，(7.19)–(7.20)。** 对给定的零点实部范围，给出平滑积分的高度衰减。在原文的合界高度范围内，该积分可用加权 beta 积分乘一个 \(N\) 的幂近似。
- **期刊 Theorem 8.2，(8.4)，印刷页 806。** 对大导子 \(\tilde r\)，设 \(X=\tilde r^A\)、\(A>5/2\)。若指定的双侧表示数界在 \([X/2,X]\) 的偶数导子倍数上至多漏掉 \(X^{3/5}\) 个点，则可排除这个导子上的相应近 1 实零点。证明不能只用表示数为正这一条件。

### 4. 核心证明思路与形式化切入点

1. **先拆出平滑积分引理。** 从 (7.14) 改变量成 \(v=u_1+u_2\)、\(\sigma=u_1/v\)，分别处理两个虚部同号和异号时的相位。现有 [振荡积分工具](../../../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) 提供可比较的积分估计接口。完整零点和、求和交换与一致性估计仍需独立复核。
2. **复用均方预算时保留门槛。** 在 \(N\asymp X\) 上，若只计余量绝对值至少 \(cX\) 的点，用 (7.17) 除以 \(c^2X^2\)，得到 \(O_c((X^{1-\vartheta}+X^{3/5})(\log X)^9)\) 个此类点。还需控制零点修正项并剔除真素数幂，才能把它解释成普通的哥猜例外集界。
3. **可衔接已有路线。** 可把 [Pintz Part II](./pintz-2018-explicit-formula-ii-exceptional-set.md) 和 [Zhao v2](./zhao-2025-goldbach-exceptional-set.md) 当作例外集结果的对读材料，把 [Pintz–Althöfer](./pintz-althoefer-2026-goldbach-7-12.md) 当作固定无零半平面与次弧指数之间的接口对照。三者使用不同的解析输入。

### 5. 已知勘误、边界局限与排雷警示

- 期刊页 802 与 arXiv v2 的对数幂不同。实现预算或引用数值时一并记录版号与公式号，采用期刊版的 9。
- 原文的卷积使用 \(\Lambda\) 和平滑权重。公式右边带有隐含常数，转成具有明确数值阈值的计算证书仍要额外工作。
- §8 的零点排除要用 \(\tilde r\) 的倍数、区间尺度和双侧偏差控制。直接以「几乎处处可表示」替换会丢失所需信息。

### 纸笔核查记录

交叉核对两个版本的 (7.17)、期刊 Lemma 7.6 和 Theorem 8.2。独立复算均方误差除以 \(X^2\) 后的两个指数，以及 \(1-1/A>3/5\) 等价于 \(A>5/2\)，后者确保可用导子倍数在数量上超过被排除的点。未重证主弧公式或运行 Lean。

### 7. L3 正文与源码获取指引

[期刊 PDF](https://link.springer.com/content/pdf/10.1007/s10476-026-00191-z.pdf) · [arXiv v2 原文](https://arxiv.org/html/2607.27282v2)
