# 固定偶数下的真素数与高因子层反向相关（`bai-2026-fixed-even-reverse-correlation-ii`）

## 1. 元信息与适用定位

- **规范 ID**：`bai-2026-fixed-even-reverse-correlation-ii`
- **轨道 / 类型**：`frontier` / `preprint`（中文独立研究稿 **Paper II**，`II.tex` 共 217 行）
- **作者与出处**：Mengruan Bai（白梦阮），Independent Research Archive (`bmryggdrasil/goldbach-research`；联系邮箱：`zhuyf58@mail2.sysu.edu.cn`；稿件日期 2026-12-14）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**二元哥德巴赫猜想仍完全开放，全文结论均为固定偶数假设失效时的条件必要条件**；针对单个假设中央窗素数对空缺 $G = 0$ 且处于反射分支 $Z_* \ge -0.45 M_H$ 的偶数 $H$，在显式保留外部假设 `II:hyp`（低层容量 $\le 0.9779 A$ 与整行估计）后，推出真素数行 $F_P(h)$ 与 $\ge 5$ 因子行 $F_Y(h)$ 之间必须出现 $\ge (0.0016738 - o(1))A$ 的反号交叠与 $\ge 0.0008369 A$ 的有符号乘积；附加逐行上筛假设 `II:up` 后，进一步推出异常必须分散于 $\gg \log H$ 个互不重叠单位对数格，并经 Fejér–Chebyshev 平滑化为最高奇阶 $M_0 = 2^{38}$ 的线性检验；**关键边界**：`MixedRowTransfer.lean` 仅形式化有限行代数与常数，两项核心解析输入 `II:hyp`/`II:up` 均引自未公开发表的内部笔记 `[R]`/`[M]` 且在本篇保留为未证假设）
- **核心假设**：显式外部解析假设（`conditional-other`）：反射分支 $G = 0, Z_* \ge -0.45 M_H$（`[R, §2]`）、Hypothesis `II:hyp`（`[R, §§7–9]`）、Hypothesis `II:up`（`[M, §7]`），辅以经典 Bombieri–Vinogradov（至 $H^{0.48+o(1)}$）；起算点**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B03-gpy-symmetric-truncation`、`B05-pan-double-moebius-region-Q` · `ReflectionParityGramKit`、`CenteredBilinearReflectionKit`、`ChebyshevPositiveApproximationKit`、`ReflectedSupportSurplusKit`；核心对照 [`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md)、[`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md) 与 [`bai-2026-super-sqrt-parity-reweighting-iii`](./bai-2026-super-sqrt-parity-reweighting-iii.md)

## 2. 核心问题与一页导读

与 [`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md) 对短段内多数中心取平均不同，**Paper II 固定单个大偶数 $H$**，追问：若该偶数的中央窗 $I_H = (H/3, 2H/3)$ 没有素数对（$G = 0$）且满足反射分支下界 $Z_* \ge -0.45 M_H$，则由 $G = M_H + Z_* - S + o(M_H)$ 与 $A \sim e^{-\gamma} M_H$ 必有强偏置
$$\frac{S}{A} \ge 0.55 e^\gamma - o(1) > 0.9795898 - o(1).$$
本文不尝试直接证明这种异常不存在，而是沿“同一余商 $h$ 的无重复分权”把上述强偏置拆解为三层因子贡献 $f = P + B + Y$（真素数 $P$、$2 \le \Omega \le 4$ 低层 $B$、$\Omega \ge 5$ 高层 $Y$）。只要低层绝对容量严格低于 $0.9779 A$ 且整行背景可消，留出的净缺口 $0.9795898 - 0.000016 - 0.9779 = 0.0016738$ 就必然迫使**真素数行 $x = F_P(h)$ 与高因子层行 $y = F_Y(h)$ 在同一余商 $h$ 上呈现定量反向相关**，并进一步迫使该反向相关在 $\gg \log H$ 个尺度格上同步出现。

## 3. 核心定理、边界与定量结果

以下全部定理、假设与常数均直接核对自 `II.tex`（217 行）、`MixedRowTransfer.lean` 与 `check_constants.py`：

- **显式输入 `II:hyp`（低层容量与整行背景，引自内部稿 `[R, §§7–9]`）**：
  - 低层核 $C^\ddagger$ 绝对容量按 $A$ 归一的内部积分表为：二因子 $0.539244$ + 三因子 $0.435779$ + 四因子 $0.002811$ = **$0.977834 < 0.977900$**，故假设 $\sum_{n\in I_H} D_H(n)|B(H-n)| \le (0.9779 + o(1))A$；
  - 整行背景估计（式 `II:row`）：$\sum_{P^-(u) > V} |E(u)| \ll_N H L^{-N}$，其中 $E(u) = \sum_{V < r \le V^2} \vartheta(r)[f(H - ur) - b_0\mathscr{B}(1 - ur/H)]$。
- **Lemma `II:cover`（不重复计权，基于 BV 至 $H^{0.48+o(1)}$）**：取 $c = 0.01,\ \kappa = c/65536$，$\mathcal{A} = (H^\kappa, H^c]\cap\mathbb{P}$，$\mathcal{P} = (\exp(\max(2v, \ell^{40})), z]\cap\mathbb{P}$，零均值权 $c_a = l_a(\lambda(a) - e_H)$（$l_a = 2^{-\omega(a)}$，$\sum c_a/a = 0$）。行权重 $\mathcal{R}(n) = \sum_{n=harp} w_h l_a (\log r)(\log p)$ 满足 $0 \le \mathcal{R}(n) \le D_H(n)$，且对 48 阶 Bonferroni 界与交错级数余项用普通 BV 得空集概率
  $$\limsup_{H\to\infty}\Pr(T(n) = 0) \le \frac{1}{65536} + \frac{(\log 65536)^{49}}{49!} < 0.000016.$$
- **Theorem `II:opp`（固定偶数下的反号交叠）**：在 `II:hyp` 及失效分支 $G = 0, Z_* \ge -0.45 M_H$ 下，记 $x = F_P(h), y = F_Y(h), b = F_B(h), u = U_B(h)$，则
  $$\sum_h w_h \mathbf{1}_{xy < 0}\min(|x|, |y|) \ge (0.0016738 - o(1))A, \qquad -\sum_h w_h \frac{xy}{|x| + u} \ge (0.0008369 - o(1))A.$$
- **Corollary 与 Theorem `II:cheby`（多尺度分散与去分母有限阶检验）**：进一步假设 `II:up`（引自内部稿 `[M, §7]`：$U_P(h) \le (4/\kappa + o(1))J_h$、$U_Y^*(h) \ll J_h$、小因子截尾 $U^*_{Y\mathbf{1}_{P^- \le H^\sigma}}(h) \ll (\sigma + o(1))J_h$），置 $C_0 = 27{,}000{,}000 > 4/\kappa = 26{,}214{,}400$，$M_0 = 2^{38}$：
  - 反号行参考质量 $\sum_{F_P F_Y^* < 0} w_h J_h \ge (\kappa\cdot 0.0016738/4 - o(1))A > 6.3\cdot 10^{-11} A$，必须在同一个 $H$ 上命中 $\gg \log H$ 个互不重叠单位对数格；
  - 用余弦坐标中符号函数与 Fejér 核卷积 $q_{M_0}(u)$（平滑代价 $2\pi C_0/M_0 < 0.000618$，展开系数 $L^1$ 和 $\le \frac{4}{\pi}(1 + \frac{1}{2}\log M_0) < 19$）去掉自适应分母 $|x| + u$，得存在固定小 $\sigma > 0$ 使
    $$\max_{\substack{1 \le j < 2^{38}\\ j\text{ odd}}} \frac{1}{A}\left|\sum_h w_h J_h \mathcal{T}_j(x_h) y_h\right| > 0.000050,$$
    且同方向异常同样必须分布在 $\gg \log H$ 个单位对数格。
- **机器检查范围分层（`VERIFICATION.md` + `MixedRowTransfer.lean`）**：
  - **Lean 4.36.0 已形式化（仅有限代数）**：`MixedRowTransfer.lean`（SHA-256 `ec510619bcc81a304051440d537ea2a8b231753c2a7bea286605283d1045da01`，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）证明 4 条有限定理：`magnitude`（逐行 $\mathbf{1}_{xy<0}\min(|x|,|y|) \ge |x| - u - |x+b+y|$）、`mixed`（逐行 $-xy/(|x|+u) \ge (|x|-u)/2 - |x+b+y|$）、`weighted`（有限非负加权求和）、`constants`（有理减法与折半常数）。
  - **纯纸笔与外部未证输入**：Lemma `II:cover` 的 48 阶 BV 矩、§4 整行背景消除、§5 单位对数格偶阶容斥、§6 Fejér 核估计，以及外部假设 `II:hyp`、`II:up` 与反射展开 `[R, §2]` 均无 Lean 形式化且未经独立同行审阅。

## 4. 关键方法机制与本仓工具库衔接

1. **逐行绝对代数转移与自适应分母消去（§§4, 6）**：由 $|b| \le u$ 与残差 $\epsilon_h = x + b + y$ 立即导出两条纯代数不等式（已入 `MixedRowTransfer.lean`），再通过 Fejér 核与符号函数卷积 $q_{M_0}(u)$ 满足 $u q_{M_0}(u) \ge |u| - 2\pi/M_0$ 把非线性分母 $|x|+u$ 线性化为奇次 Chebyshev 多项式 $\mathcal{T}_j(x_h)$ 与高层行 $y_h$ 的内积，思路与本仓 `ChebyshevPositiveApproximationKit` 高度一致。
2. **与英文稿 Paper B 的横向对比（见 `scope.tex`）**：[`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md)（Paper B）不引入未证内部输入，完全无条件地给出显式强迫下界（$0.0004$ 与低维分层 $22.3\%/21.4\%/29.7\%/8.7\%$）；而 Paper II 则显式保留来自内部稿 `[R],[M]` 的更强容量与行上筛假设，换取把异常压到**固定偶数上的 $\ge 5$ 因子高层**及多尺度线性 Chebyshev 检验。
3. **与本仓障碍与模块衔接**：直接对接 `ReflectionParityGramKit`、`CenteredBilinearReflectionKit`、`ChebyshevPositiveApproximationKit` 与 `ReflectedSupportSurplusKit`，以及 `B01`/`B03`/`B05` 等奇偶与高因子层障碍。

## 5. 已知勘误、边界局限与排雷警示

1. **【仅系必要条件，§7 显式构造反例验证代数边界】**：作者在 §7 诚实给出归一化代数示例 $x = s,\ b = -0.9779 s,\ u = 0.9779,\ y = -0.0221 s$（$s = \pm 1$），其残差 $\epsilon_h = 0$ 且交叠量 $0.0221$ 远超必要门槛 $0.0016738$。这说明**仅靠整行代数恒等式不可能排除失效分支**；欲否定 $G = 0, Z_* \ge -0.45 M_H$，必须额外证明逐偶数的 $0.00083 A$ 上界或对全部奇阶 $j < 2^{38}$ 的 $0.000050$ 上界——两项均未证，二元哥猜仍开放。
2. **【核心解析假设依赖未公开发表内部笔记 `[R]` 与 `[M]`】**：本篇将低层容量表（`0.539244 + 0.435779 + 0.002811 = 0.977834`）、整行背景估计 `II:row`、逐行上筛 `II:up` 以及反射主项 `[R, §2]` 全部抽离为显式假设，因此在独立复核 `[R]`（两次 Poisson 求和与谱大筛参数）和 `[M]`（固定阶高层乘积权分解）之前，Theorem `II:opp` 与 `II:cheby` 只能作为**条件性归约框架**使用，不能视为无条件结论。
3. **【$M_0 = 2^{38}$ 的天文阶数与极小参考质量下界】**：参考质量下界仅 $6.3\cdot 10^{-11} A$，且 Chebyshev 检验的奇阶上限 $M_0 = 2^{38} \approx 2.75\cdot 10^{11}$ 极大；作者明确注明“次数很大且固定，本推论不建议逐个穷举”。
4. **【严格区分 Lean 有限核验与解析部分】**：`MixedRowTransfer.lean` 的 4 条定理只覆盖有限代数转移与有理常数，不证明 BV、容斥、Fejér 卷积或外部假设。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 独立稿核查（`II.tex` 全文 217 行 + `MixedRowTransfer.lean` + `check_constants.py` + `scope.tex` + `VERIFICATION.md` 逐行审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §9 独立验算）
- **核查范围声明**：本次核查逐行审读了 `II.tex` 全部 7 节源码、`MixedRowTransfer.lean` 全部 4 条 Lean 定理、`check_constants.py` Paper II 段与有限行测试段，以及 `VERIFICATION.md` / `scope.tex`，并用纯标准库 `fractions.Fraction` 与有限网格独立复证了全部常数、Bonferroni 尾、Fejér–Chebyshev 费用、§7 零残差代数示例及 10,985 组行转移不等式；**未独立重放 Lean 4.36.0 编译器，亦未对未公开内部稿 `[R]` 与 `[M]` 中的两次 Poisson 求和、谱大筛或高层乘积权分解进行独立审计**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_09_bai_paper_ii`，15 组断言全过）**：
  - 精确有理常数复证：`low = 539244/1000000 + 435779/1000000 + 2811/1000000 = 488917/500000 = 0.977834 < 0.9779`；失效偏差 $0.55 e^\gamma \approx 0.97958987 > 0.9795898$；空集界 $1/65536 + (\log 65536)^{49}/49! \approx 1.5259\cdot 10^{-5} < 0.000016$；净缺口 $0.9795898 - 0.000016 - 0.9779 = 8369/5000000 = 0.0016738$，折半为 $8369/10000000 = 0.0008369$；
  - 尺度分散与 Fejér–Chebyshev 常数：$\kappa = 0.01/65536$，验证 $\kappa\cdot 0.0016738/4 \approx 6.385\cdot 10^{-11} > 6.3\cdot 10^{-11}$；$C_0 = 27{,}000{,}000 > 4/\kappa = 26{,}214{,}400$；平滑费 $2\pi C_0/2^{38} \approx 0.00061717 < 0.000618$；余量 $0.0016738 - 0.000618 - 0.00004 = 0.0010158 > 0.001$；多项式 $L^1$ 界 $(4/\pi)(1 + 19\log 2) \approx 18.04 < 19$，且 $0.001/19 \approx 0.0000526 > 0.000050$；
  - `MixedRowTransfer` 有限行压力测试与 §7 反例：独立在 10,985 组有理行配置上验证 `magnitude` 与 `mixed` 两条不等式全数成立，并精确验证 §7 示例 $(x, b, u, y) = (\pm 1, \mp 0.9779, 0.9779, \mp 0.0221)$ 残差为 $0$ 且两项左侧（$0.0221$ 与 $0.0221/1.9779 \approx 0.01117$）均严格超过必要门槛。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 固定单偶数 $H$ 量词、所有显式保留的外部假设与参考权 $w_h J_h$ 口径清晰透明；
  - `log_and_boundary_terms`: `PASS` — 48 阶 Bonferroni 尾、低层容量和 $0.977834$、净缺口 $0.0016738$ 与 Fejér 常数全部精确无误；
  - `sign_and_parity`: `PASS` — 清晰区分反号交叠必要条件与排除异常的充分条件，§7 主动构造代数示例界定区分能力；
  - `effectiveness_clarity`: `PASS` — 明确声明所有 $o(1)$ 与 $H$ 起点非有效，且 $M_0 = 2^{38}$ 不可穷举；
  - `circularity_hidden_assumptions`: `CAVEAT` — 两项核心解析前提 `II:hyp`、`II:up` 与反射展开均来自未公开发表的内部笔记 `[R]`、`[M]`，尚待独立审查；
  - `scaling_edge_cases`: `PASS` — 明确处理 $(har, H) = 1$ 删减误差、分母为零约定及端点收缩 $(\kappa+4/\ell^2, c-2/\ell^2)$；
  - `citation_and_errata`: `CAVEAT` — 未同行评审独立研究稿，关键输入指向内部未公开文稿 `[R]` 与 `[M]`；
  - `empirical_or_formal_check`: `CAVEAT` — Lean 4.36.0（`MixedRowTransfer.lean` 4 条定理）与 [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §9（15 组断言 + 10,985 组行测试）全过，但仅验证有限代数与常数。

## 7. L3 正文与源码获取指引

- 公开归档源码、PDF 与机器证书：`https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/II.tex` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/papers/chinese/paper-II.pdf` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/verification/lean/MixedRowTransfer.lean` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/verification/python/check_constants.py` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/VERIFICATION.md`
- 本仓 L1 索引与验算脚本：[`bai-2026-fixed-even-reverse-correlation-ii.json`](../index.d/bai-2026-fixed-even-reverse-correlation-ii.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md) · [`bai-2026-super-sqrt-parity-reweighting-iii`](./bai-2026-super-sqrt-parity-reweighting-iii.md) · [`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md) · [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原稿 PDF 或 TeX 源码，仅保存独立撰写的诚实核查摘要、公开归档指针与独立复算代码。
