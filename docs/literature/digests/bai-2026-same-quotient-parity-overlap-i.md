# 同一余商上的奇偶交叠与短区间均分（`bai-2026-same-quotient-parity-overlap-i`）

## 1. 元信息与适用定位

- **规范 ID**：`bai-2026-same-quotient-parity-overlap-i`
- **轨道 / 类型**：`frontier` / `preprint`（中文独立研究稿 **Paper I**，`I.tex` 共 306 行）
- **作者与出处**：Mengruan Bai（白梦阮），Independent Research Archive (`bmryggdrasil/goldbach-research`；联系邮箱：`zhuyf58@mail2.sysu.edu.cn`；稿件日期 2026-12-14）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**二元哥德巴赫猜想仍完全开放**；不调用 GRH，在同一余商 $h$ 上配平双素数乘子 $pq$ 与单素数乘子 $d$，给出短段长度 $T \ge V_X^{11/5}$ 除去 $O_B(TL^{-B})$ 例外后带标记合数补数的奇偶占比均超 $98/9075 - o(1) > 0.01079$ 的解析推导，以及 $T \ge \exp(L^{2/3}\ell^{12})$ 上的全带与固定层渐近均分；**关键边界**：`RoughOverlap.lean`（Lean 4.36.0，6 条有限定理）与 `check_constants.py` 仅验证有限逐行代数与有理常数，伸缩估计、三阶差分平移对数相位与一致扭转素数定理均为未评审纸笔推导；且推论真素数对 $G(H) > 0$ 另需尚未证明的反射项下界 $Z_* \ge -0.45 M_H$ 与逐点误差界 $E_+(H) \le 0.00058 A(H)$）
- **核心假设**：主体短段交叠与均分（定理 1–2）**无条件**（`unconditional`；使用经典 Bombieri–Vinogradov、Khale `arXiv:2210.06457` Vinogradov–Korobov 无零点区与 Siegel 界、van der Corput 差分与 Vaughan/Heath-Brown 恒等式）；§8 反射分支显式附加未证条件 $Z_* \ge -0.45 M_H$ 并引用内部稿 `[R, §2]` 与 Shao (2017) Liouville 分布；常数与起点**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B03-gpy-symmetric-truncation`、`P04-fixed-N-moebius-and-reflected-chowla` · `RamareParityIdentityKit`、`ReflectionParityGramKit`、`ReflectedSupportSurplusKit`、`RoughHarmonicKit`；核心对照 [`bai-2026-parity-shifted-primes-overlap`](./bai-2026-parity-shifted-primes-overlap.md)、[`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md)、[`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md) 与 [`bhowmik-grimmelt-2026-goldbach-exceptional-set`](./bhowmik-grimmelt-2026-goldbach-exceptional-set.md)

## 2. 核心问题与一页导读

对中央窗 $I_H = (H/3, 2H/3)$ 内的素数 $p$，其补数 $n = H - p$ 按粗糙度 $V_H = \exp(\sqrt{\log H}/(\log\log H)^3)$ 的原标记权 $D_H(n) = R_{V_H}(n)\sum_{V_H < r \le V_H^2,\, r\mid n}\vartheta(r)$ 加权求和得总权 $A$、奇数层权 $W$ 与有符号和 $S = A - 2W$。由于 $D_H(n)$ 仅在补数 $n$ 含有 $(V_H, V_H^2]$ 内素因子（严格合数）时非零，$W > 0$ 本身只给出合数补数而不直接证明哥德巴赫表示存在。

本文的核心巧思是在短段 $\mathcal{I} = (X, X + T]$ 内冻结粗糙度 $V$，**固定同一余商 $h$**（满足 $P^-(h) > V^{6/5}$、在 $(V^2, V^{11/5}]$ 无素因子且晚标记权 $D'(h) > 0$），并在短乘子区间 $\mathcal{D} = (V^2, Y_1]$（$Y_1 = V^{11/5}\exp(-\sqrt{v})$）内同时构造两类奇偶性严格相反且互不交的乘子行：
- 双素数乘子行 $B_h$：$d = pq \in \mathcal{D}_2$（$V < p < q$），$\lambda(hd) = \lambda(h)$；
- 单素数乘子行 $P_h$：$d \in \mathcal{D}_1 = \mathcal{D}\cap\mathbb{P}$ 配以密度权重 $\rho_1(t_d) = \log(t_d - 1)$（$t_d = \log d/v$），$\lambda(hd) = -\lambda(h)$。

由于 $\int_V^{\sqrt{x}} \frac{\mathrm{d}y}{y\log y\log(x/y)} = \frac{\log(\log x/v - 1)}{\log x}$，两类乘子的连续主密度精确相消，从而逐行取 $\min(B_h, P_h)$ 即可完全绕开对 $\lambda(h)$ 本身的平均，将奇偶交叠下界归约到行差平方和的短段均值 $\sum_{H\in\mathcal{I}} (\sum_h |B_h - P_h|)^2$。

## 3. 核心定理、边界与定量结果

以下全部陈述均直接核对自 `I.tex`（306 行）、`RoughOverlap.lean` 与 `check_constants.py`（记 $L = \log X,\ \ell = \log L,\ v = \sqrt{L}/\ell^3,\ V = e^v$）：

- **Theorem 1（`I:main`，短段奇偶交叠，无 GRH）**：对任意固定 $B > 0$ 及短段长度 $V^{11/5} \le T \le X$，在 $\mathcal{I} = (X, X + T]$ 中除去 $O_B(TL^{-B})$ 个例外偶数外，
  $$\frac{\min(W, A - W)}{A} \ge \frac{98}{9075} - o(1) > 0.01079.$$
  其中非负质量主项（式 `I:coef`）对每个 $H$ 逐点给出
  $$\frac{\sum_h B_h}{A} = \frac{10}{33}\int_0^{1/5}\frac{4+x}{2+x}\log(1+x)\,\mathrm{d}x + o(1) \ge \frac{10}{33}\cdot\frac{21}{11}\left(\frac{1}{50} - \frac{1}{750}\right) + o(1) = \frac{98}{9075} + o(1).$$
- **Theorem 2（`I:half`，较长短段的全带与固定层均分，无 GRH）**：当 $\exp(L^{2/3}\ell^{12}) \le T \le X$ 时，在相同量级 $O_B(TL^{-B})$ 例外集外，
  $$\frac{|S|}{A} \ll \frac{L^{2/3}\ell^{10}}{\log T}, \qquad \frac{W}{A} = \frac{1}{2} + O\!\left(\frac{L^{2/3}\ell^{10}}{\log T}\right),$$
  且全带可替换为任一固定标记层 $N_{V_H} = j$ 或 $N_{V_H} \ge j$（固定 $j \ge 1$，主项占比 $\frac{(\log 2)^{j-1}}{2(j-1)!}$）。
- **§8 反射分支与真素数对桥接（条件性必要边界）**：在反射展开 $G = M_H + Z_* - A + 2W + o(M_H)$ 与 $A \sim e^{-\gamma} M_H$（引自内部稿 `[R, §2]` 与 Shao 2017 Liouville 分布）下，若附加未证下界 $Z_* \ge -0.45 M_H$，则临界交叠门槛为
  $$w_c = \frac{1 - 0.55 e^\gamma}{2} = 0.01020508505\ldots < \frac{98}{9075} \approx 0.010798898.$$
  因此在定理 1 例外集外有 $G/M_H \ge 0.55 - e^{-\gamma}(1 - 2\cdot 0.01079) + o(1) > 0.0006563 - o(1) > 0.00065$；对单个充分大偶数 $H$，若同时满足 $E_+(H) \le 0.00058 A(H)$（其中 $E_+(H) = \sum_h (B_h - P_h)_+$）与 $Z_* \ge -0.45 M_H$，则 $G(H) > 0$（固定正余量 $> 0.000015$）。
- **机器检查范围分层（`VERIFICATION.md` + `RoughOverlap.lean`）**：
  - **Lean 4.36.0 已形式化（仅有限代数）**：`RoughOverlap.lean`（SHA-256 `a4d9ddabeede2a202e5647e03821030d14f45a438b3f2b9454c9453996fabc5d`，仅依赖 `[propext, Classical.choice, Quot.sound]`）证明 6 条有限定理：`select`、`both`、`ownWeight`（$\log(6/5)(1+11/6) < 1$）、`momentRatio`（$(4+x)/(2+x) \ge 21/11$）、`mass`（$98/9075 > 0.01079$）、`branch`（反射余量 $> 0.00065$）。
  - **纯纸笔解析推导（未经同行评审，无 Lean 形式化）**：引理 `I:bv`（小素因子子集反演 + BV）、引理 `I:dil`（伸缩 $L^2$ 算子小弧与大弧 Mellin–Plancherel 估计）、§5 平移对数相位三阶 van der Corput 界（式 `I:phase`）与大值测度界（式 `I:large`）、§6 依托 Khale (`arXiv:2210.06457`) 与 Siegel 界的一致扭转素数定理（式 `I:pnt`）、§7 唯一小因子筛分及 §8 反射展开。

## 4. 关键方法机制与本仓工具库衔接

1. **绕开 $\lambda(h)$ 平均的逐行最小值机制（§§2–3）**：在单素数行上利用 $D'(h) > \frac{6}{5}v$ 与 $\rho_1(t_d) \le \log(6/5)$ 证得单素数行权严格不超过 $D_X(n)$（`ownWeight`），从而无需先控制长余商 $h$ 的 Liouville 振荡即可导出 $\min(W, A-W) \ge \sum_h B_h - E_+(H) - O_N(XL^{-N})$。
2. **双频区伸缩 $L^2$ 算子与高频真素数补偿（§§4–6）**：对 $H \in (X, X + T]$ 求和产生窄圆周核 $\|\alpha - \beta\| \le 1/T$（这正是短段平均不可或缺的根源）；大弧转入 Mellin 频率后，低频 $|t| \le U = \exp(L^{0.69})$ 由式 `I:pnt` 消去两类乘子连续主项，中频 $U < |t| \le X^{1.01}$ 通过 Vaughan 恒等式（式 §5.2）拆解为二阶与三阶 van der Corput 平移对数相位界（$\ll \sqrt{X}\exp(-cL^{0.69})$），压倒粗糙乘子大值集合测度 $\exp(O(\sqrt{L}\ell^4))$。
3. **与同系列及本仓模块衔接**：与 [`bai-2026-parity-shifted-primes-overlap`](./bai-2026-parity-shifted-primes-overlap.md)（GRH 下单偶数增长稀疏层）构成量词互补；与 [`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md)（固定偶数反向相关必要条件）共享同一反射展开 $G = M_H + Z_* - A + 2W + o(M_H)$ 与阈值 $Z_* \ge -0.45 M_H$；对应本仓 `RamareParityIdentityKit`、`ReflectionParityGramKit`、`ReflectedSupportSurplusKit` 与 `RoughHarmonicKit`。

## 5. 已知勘误、边界局限与排雷警示

1. **【合数补数边界：未解决二元哥猜，亦未改进 Grimmelt 短区间纪录】**：作者在 §1 与 §8 明确警示，定理 1 的短段长度 $V^{11/5}$ 虽远短于 Grimmelt (`arXiv:1910.05187`) 的 $X^{7/120+\varepsilon}$，但定理 1 仅统计带标记的合数补数（$D_H(n) > 0$）；欲推出短段内几乎所有偶数有真素数对，必须额外证明尚未建立的反射下界 $Z_* \ge -0.45 M_H$（而 $Z_*$ 本身包含素数相关性）。
2. **【平均量词无法直接下推到单个偶数】**：短段窄核 $\|\alpha - \beta\| \le 1/T$ 本质依赖对 $H \in (X, X + T]$ 求和；由于对任意固定 $B$ 都有 $V^{11/5}/L^B \to \infty$，式 `I:E` 允许单个中心 $H$ 出现 $E_+(H) \asymp A(H)$，且 $Z_* < -0.45 M_H$ 分支完全不在本文结论覆盖之内。
3. **【机器证明仅覆盖有限代数，核心解析全为未评审纸笔推导】**：审读时切忌将 `RoughOverlap.lean` 通过 Lean 4.36.0 编译误解为整篇定理 1–2 已被形式化。正如 `I.tex` 末段与 `VERIFICATION.md` 诚实指出的，核心高风险解析环节——式 `I:norm` 的小弧积分、式 `I:phase` 的三阶导数参数一致性、式 `I:pnt` 的 Khale 零点自由区移线以及 §8 引用的内部稿 `[R, §2]`——均尚待独立同行逐行审阅。
4. **【非有效常数】**：§6 对可能实零点使用 Siegel 界，导致所有大 $O$ 隐含常数与充分大阈值均不可有效计算。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 独立稿核查（`I.tex` 全文 306 行 + `RoughOverlap.lean` + `check_constants.py` + `scope.tex` + `VERIFICATION.md` 逐行审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §8 独立验算）
- **核查范围声明**：本次核查逐行审读了 `I.tex` 全部 8 节源码、`RoughOverlap.lean` 全部 6 条 Lean 定理声明、`check_constants.py` Paper I 段及 `VERIFICATION.md` / `scope.tex`，并用纯标准库 `fractions.Fraction` 独立重证了全部有理常数、逐行代数不等式与连续密度积分恒等式；**未独立重放 Lean 4.36.0 编译器构建，亦未对引理 `I:dil`、式 `I:phase`、式 `I:pnt`、§7 唯一小因子漏量及内部稿 `[R, §2]` 反射展开完成独立形式化或同行审稿级逐项验证**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_08_bai_paper_i`，13 组断言全过）**：
  - 精确有理下/上界复证：梯形法与截断级数认证 $\gamma > 0.5772139$ 与 $e^{-\gamma} < 56146/100000 = 0.56146$；
  - 配重与质量常数：`ownWeight` 精确成立 $\log(6/5)(1 + 11/6) \approx 0.51665 < 1$；`momentRatio` 在 $x \in [0, 1/5]$ 上端点验证 $(4+x)/(2+x) \ge 21/11$；精确分数 `mass = (10/33)*(21/11)*(1/50 - 1/750) = 98/9075 > 1079/100000`（且数值积分 $\frac{10}{33}\int_0^{1/5}\frac{4+x}{2+x}\log(1+x)\,\mathrm{d}x \approx 0.01105 > 98/9075$）；
  - 反射分支与单边余量：精确 `Fraction` 验证 `branch` 余量 $0.55 - 0.56146\cdot(1 - 2\cdot 0.01079) = 0.0006563092 > 0.0006563 > 0.00065$，临界阈值 $w_c = (1 - 0.55 e^\gamma)/2 \approx 0.010205085$，且在 $E_+/A \le 0.00058$ 下单边余量 $> 0.000015$；
  - 有限逐行 `select` / `both` 恒等式：在网格上独立检验 $\min(W, A-W) \ge \sum_h B_h - \sum_h (B_h - P_h)_+$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 短段长度、例外集 $O_B(TL^{-B})$、允许依赖 $B$ 与区间变化的量词陈述清晰无越界；
  - `log_and_boundary_terms`: `PASS` — 冻结窗误差 $O(L^2(T+X/V+1))$、早/晚带密度积分与 $(10/33)\cdot(21/11)\cdot(1/50-1/750)=98/9075$ 核算精确；
  - `sign_and_parity`: `PASS` — 明确区分合数补数标记权 $D_H$ 与真素数对 $G$，逐行反号配对逻辑清晰；
  - `effectiveness_clarity`: `PASS` — 明确调用非有效 Siegel 界与依赖 $B$ 的充分大起点，不虚称有效阈值；
  - `circularity_hidden_assumptions`: `CAVEAT` — §8 反射分支显式依赖未证的 $Z_* \ge -0.45 M_H$ 与内部稿 `[R, §2]`，且核心解析引理 `I:dil`/`I:phase`/`I:pnt` 尚未独立同行复核；
  - `scaling_edge_cases`: `PASS` — 明确处理 $T > \sqrt{X}$ 分段、上端收缩 $Y_1 = V^{11/5}e^{-\sqrt{v}}$ 与 $p \mid H$ 退化项；
  - `citation_and_errata`: `CAVEAT` — 未同行评审独立研究稿，§8 引用内部未公开发表稿 `[R, §2]`；
  - `empirical_or_formal_check`: `CAVEAT` — Lean 4.36.0（`RoughOverlap.lean` 6 条有限定理）与 [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §8（13 组断言）全部通过，但仅覆有限代数与常数，不覆盖核心解析证明。

## 7. L3 正文与源码获取指引

- 公开归档源码、PDF 与机器证书：`https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/I.tex` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/papers/chinese/paper-I.pdf` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/verification/lean/RoughOverlap.lean` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/verification/python/check_constants.py` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/VERIFICATION.md`
- 本仓 L1 索引与验算脚本：[`bai-2026-same-quotient-parity-overlap-i.json`](../index.d/bai-2026-same-quotient-parity-overlap-i.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md) · [`bai-2026-super-sqrt-parity-reweighting-iii`](./bai-2026-super-sqrt-parity-reweighting-iii.md) · [`bai-2026-parity-shifted-primes-overlap`](./bai-2026-parity-shifted-primes-overlap.md) · [`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md) · [`bhowmik-grimmelt-2026-goldbach-exceptional-set`](./bhowmik-grimmelt-2026-goldbach-exceptional-set.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原稿 PDF 或 TeX 源码，仅保存独立撰写的诚实核查摘要、公开归档指针与独立复算代码。
