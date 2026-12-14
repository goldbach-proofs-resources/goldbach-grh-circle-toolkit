# Parity of shifted primes at roughness $\exp(\sqrt{\log H}/(\log\log H)^3)$ via same-scale overlap pruning (`bai-2026-parity-shifted-primes-overlap`)

## 1. 元信息与适用定位

- **规范 ID**：`bai-2026-parity-shifted-primes-overlap`
- **轨道 / 类型**：`frontier` / `preprint`（英文独立研究稿 **Paper D**，31 页）
- **作者与出处**：Mengruan Bai（白梦阮），Independent Research Archive (`bmryggdrasil/goldbach-research`；联系邮箱：`zhuyf58@mail2.sysu.edu.cn`；稿件日期 2026-12-13）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**二元哥德巴赫猜想与全样本正比例奇偶均分均仍完全开放**；在 Dirichlet 无零半平面 $\operatorname{Re} s > 1/2$ 假设下，将 [`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md) 的行列式-算子矩方法拓展至**移动哥猜反射 $H - p$** 与**增长标记层 $K \sim \log L/\log\log L$**，在粗糙度 $V = \exp(\sqrt{L}/\ell^3)$ 处给出稀疏合数层的逐点奇偶均分；**关键边界**：该层中每个补数均为合数且总占比趋于 $0$，移动反射格与同尺度剪枝全为未评审纸笔解析推导、无 Lean 形式化、公开仓库未打包 `verify_D.py`，且有效阈值极端超天文）
- **核心假设**：Dirichlet 无零半平面 $\operatorname{Re} s > 1/2$（`grh`，记作 Input D，引用 A. Sutherland 关于 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 的公开验证记录第 3 项）+ 经典 Bombieri–Vinogradov；起算点**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B06-marked-unmarked-cancellation`、`C01-cofactor-prime-shifted-and-goldbach`、`P04-fixed-N-moebius-and-reflected-chowla` · `RamareParityIdentityKit`、`KloostermanDilationCorrelationKit`、`ParityDilationObstructionKit`、`ReflectedParityLiterature`；核心对照 [`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md)、[`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) 与同系列中文稿 [`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md)

## 2. 核心问题与一页导读

[`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md)（`arXiv:2612.15815v1`）与 [`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) 在**固定非零移位** $\nu$ 上攻破了移位素数 $p + \nu$ 的奇偶均分，但其隐含常数与阈值均依赖 $\nu$（障碍 `P04` 的核心难点正是大移位转移 Shift Transfer）。白梦阮的 **Paper D** 直面单个大偶数 $H$ 的**移动反射** $v = H - p$（$p \in (H/3, 2H/3)$），要求 $H - p$ 不含 $\le V = \exp(\sqrt{\log H}/(\log\log H)^3)$ 的素因子且在同尺度带 $(V, V^2]$ 中恰有 $K \sim \log L/\log\log L$ 个不同素因子。

为在单一缩放带 $(V, V^2]$ 内驱动双线性算子矩（而非依赖远距分离的多尺度带），作者提出了四项核心机制：随机 $K$-染色恢复完整重数层（§2）、按完整列表乘积 $C$ 分组节省额外对数幂（§5）、针对移动反射 $y \equiv \kappa x \pmod H$ 的余体积 $H$ 行列式格 $\Lambda_\kappa$（§§5–6）以及同尺度一步/两步交叠剪枝与禁止柱面压缩（§§8–9）。

## 3. 核心定理、边界与定量结果

以下全部定理与参数均核对自 `paper-D.pdf` 全文 31 页及 `scope.tex`（记 $L = \log H,\ \ell = \log L,\ \ell_2 = \log\ell,\ \ell_3 = \log\ell_2,\ w = \sqrt{L}/\ell^3,\ V = e^w,\ T_0 = \log 2,\ \rho = 20$）：

- **层号与模数范围（式 (1.2)–(1.3)）**：取 $K_0 = \lceil \ell/(\ell_2 + \ell_3/2 - 20)\rceil$，$K_0 \le K \le 2 K_0$，$\Delta_K = K(\ell_2 + \ell_3/2 - 20) - \ell \ge 0$，允许模数 $1 \le q_0 \le \exp(\Delta_K + 4K)$（当 $K = 2K_0$ 时覆盖一切 $q_0 \le \log H$）与容许类 $(b_0(H-b_0), q_0) = 1$。
- **Theorem 1（稀疏层的逐点奇偶均分）**：假定 Input D（所有 Dirichlet $L$-函数在 $\operatorname{Re} s > 1/2$ 无零点）。对 $N_V(v) = K$ 或 $N_V(v) \ge K$（$\diamond \in \{=, \ge\}$）及两个符号 $\epsilon \in \{-1, +1\}$，在 $(1.2)$–$(1.3)$ 范围内一致成立
  $$S_\epsilon^\diamond(1) = (1+o(1))\frac{e^{-\gamma}}{4w}\frac{(\log 2)^K}{K!}\frac{M_H}{\mathcal{N}_H(q_0)}, \qquad S_\epsilon^\diamond(D_V) = (1+o(1))\frac{e^{-\gamma}}{4}\frac{(\log 2)^{K-1}}{(K-1)!}\frac{M_H}{\mathcal{N}_H(q_0)}.$$
  （两符号之和的无符号主项为上述常数的 2 倍，且**无条件**成立。）
- **Corollary 2（全粗糙带加权奇数部下界）**：假定 Input D。对两符号 $\epsilon = \pm 1$ 及一切容许类（$q_0 \le e^{4K_0}$），
  $$\sum_{\substack{n\in I,\, v=H-n \\ v\equiv b_0(q_0),\, \lambda(v)=\epsilon}} \vartheta(n) R_V(v) D_V(v) \ge \frac{M_H}{L\,\mathcal{N}_H(q_0)} \exp\!\left(\left(\frac{3}{2}\ell_3 - 20\right)\frac{\ell}{\ell_2}\right).$$
- **§14 定量界限分析**：
  - 按全列表乘积 $C$ 分组（而非逐 $Y$ 取 Cauchy）将相对代价 $L^{7/4-(\alpha+5/2)/4}$ 优化为 $L^{3/2-(\alpha+2)/4}$，门槛从 $\alpha = 9/2$ 降至 **$\alpha = 4$**；
  - §14.2 严格核算该矩与返回界体系内部极限，证得固定 $K$ 无法满足式 (14.2)，必须让 $K \ge \ell/(\ell_2 + \ell_3/2 + O(1))$。

## 4. 关键方法机制与本仓工具库衔接

1. **与 [`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md) 的精准技术对照**：
   - 继承自 Hughes §§4–8：辅助素数列表 $G$、$\mathbb{P}^1(\mathbb{F}_p)$ 局部直线空间张量寄存器、均值零投影 $\Pi_j$ 与二维格 Fourier 分析；
   - 新增与改写（均为纸笔解析推导）：(a) 移动反射格 $\Lambda_\kappa = \{(x,y) : y \equiv \kappa x\pmod H\}$ 及模 $S$ 的 $\det = H$ 基底计数（Lemma 8，误差 $S H^{-1/320+o(1)}$）；(b) 同一区间 $(V, V^2]$ 内无大尺度分离时的**同尺度一步与两步交叠剪枝**（§§8.1–8.4）与条件概率压缩（式 (8.5)）；(c) 因乘子 $\mathbf{B}$ 改变张量度超 $K$ 而引入的**度泄漏跟踪与整条 $2R$ 路径一次性截断传递**（§§9, 12–13）。
2. **与中文稿 Paper I 的量词互补（见 `scope.tex`）**：[`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md) 无条件在短段大多数中心上控制**固定层**奇偶交叠；Paper D 在 GRH 下针对**指定单个偶数 $H$** 控制**增长稀疏层** $K \sim \ell/\ell_2$。两者量词不可直接互换。
3. **与本仓障碍与工具库衔接**：直指开放目标 `P04-fixed-N-moebius-and-reflected-chowla` 与候选路线 `C01`；与 `RamareParityIdentityKit`、`KloostermanDilationCorrelationKit`、`ParityDilationObstructionKit` 及 `ReflectedParityLiterature` 高度对应。

## 5. 已知勘误、边界局限与排雷警示

1. **【合数稀疏层边界：二元哥猜与正比例奇偶均分仍完全开放】**：选定层中每个 $v = H - p$ 均至少有 $K_0 \to \infty$ 个 $(V, V^2]$ 内素因子，**绝无真素数**（真素数满足 $D_V(v) = 0$）；且其占全标记粗糙样本 $e^{-\gamma} M_H$ 的比例以 $L^{-1+o(1)}$ 趋于零。作者在摘要与 §14.2 均诚实指出该方法既不能推出固定 $K$ 层的正比例奇偶均分，也不给出 $G(H) > 0$。
2. **【极高技术复杂度且全为未评审纸笔推导】**：与 Hughes 固定移位拥有 Lean 4.35.0 + `nanoda_bin` 双核形式化不同，Paper D 的全部移动反射、增长 $K$、两步撞车估计（Lemma §8.3）与度泄漏全路径传递（§§9–13）**均无 Lean 形式化，亦未经独立同行逐行审稿**；此外文末 p. 31 提及的有限恒等式检查脚本 `verify_D.py` 并未打包入当前 `bmryggdrasil/goldbach-research` 仓库。
3. **【超天文级渐近门槛】**：[`verify_batch_11b.py`](../checks/verify_batch_11b.py) §7 实测显示：即使 $L = \log H = 10^6$（$H = e^{10^6}$），$w = \sqrt{L}/\ell^3 \approx 0.379 < 1$（$w$ 需到 $L \approx 2.3\cdot 10^7$ 才超过 $1$）；令 $K_0 > 0$ 需 $\ell_2 > 18.5$（即 $\log\log H > 10^8$）；而令 Corollary 2 指数 $\frac{3}{2}\ell_3 - 20 > 0$ 需 $\ell_2 > e^{40/3} \approx 6.17\cdot 10^5$。因此该结果属于纯渐近结构定理。
4. **【外部 GRH 依赖（Input D）】**：Lemma 4 与 Lemma 6 实质使用全体 Dirichlet $L$-函数在 $\operatorname{Re} s > 1/2$ 无零点，本文将其作为显式外部输入而非自证。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 独立稿核查（`paper-D.pdf` 全文 31 页 + `scope.tex` + `VERIFICATION.md` 逐页审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §7 独立验算）
- **核查范围声明**：本次核查逐页审读了 `paper-D.pdf` 完整 31 页（§§1–14 及全部 4 条参考文献）与 `scope.tex` / `VERIFICATION.md`，并用纯标准库 Python 独立复算了粗糙度生长、$K_0$ 与 Corollary 2 交叉门槛、Stirling 系数、§13.4 路径枚举指数与 §14.1 分组阈值对比；**未对 §§8–13 的高难度纸笔算子矩与同尺度碰撞论证进行独立形式化证明，亦因公开仓库未包含 `verify_D.py` 而未重放作者有限脚本**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_07_bai_paper_d`，16 组断言全过）**：
  - 粗糙度尺度核验：确认 $w(10^6) < 1$，而在 $L \in \{10^8, 10^{10}, 10^{12}\}$ 处 $w > 1$ 且 $w/L < 10^{-6}$；
  - 交叉门槛精确核验：$\ell_2 + \frac{1}{2}\log\ell_2$ 在 $18.4 \to 18.6$ 间跨过 $20$；$\frac{3}{2}\ell_3 - 20 = 0 \iff \ell_3 = 40/3 \iff \ell_2 = e^{40/3} > 6.1\cdot 10^5$；在 $\ell_2 = 10^6$ 处指数 $> 0.72 > 0$；
  - Stirling 项与染色概率：确认 $1 + \log\log 2 > 0.63 > 0$（吸收 Corollary 2 前置常数），且 $\beta_K = K!/K^K \ge \sqrt{2\pi K} e^{-K}$ 对 $K = 1\dots 20$ 成立；
  - 指数阈值核验：§14.1 精确确认全乘积分组 $3/2 - (\alpha+2)/4 = 0 \iff \alpha = 4$ 优于逐 $Y$ 分组 $\alpha = 9/2$；§13.4 确认 $8 + 4 + 24 = 36 < 50$ 与 $250 e^{-20} < 10^{-6}$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 清晰界定 $K_0 \le K \le 2K_0$、模数 $q_0 \le \exp(\Delta_K + 4K)$ 与全合数稀疏层范围；
  - `log_and_boundary_terms`: `PASS` — Stirling 展开、$\ell_3$ 二阶对数项与 §14.2 内部界限核算自洽；
  - `sign_and_parity`: `PASS` — 明确限定为合数稀疏层的 $\lambda(H-p) = \pm 1$ 均分，不越界宣称素数补数结论；
  - `effectiveness_clarity`: `PASS` — 坦承 $\rho = 20$ 为渐近偏移常数、无有效数值下界 $H_0$；
  - `circularity_hidden_assumptions`: `CAVEAT` — 明确依赖外部 Dirichlet GRH（Input D），且移动反射与同尺度剪枝步骤未经独立审稿；
  - `scaling_edge_cases`: `CAVEAT` — 渐近门槛极高（$w > 1$ 需 $L > 2.3\cdot 10^7$，Corollary 2 正指数需 $\ell_2 > 6.17\cdot 10^5$）；
  - `citation_and_errata`: `CAVEAT` — 未同行评审独立研究稿，且公开归档未打包文末引用的 `verify_D.py`；
  - `empirical_or_formal_check`: `CAVEAT` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §7 全部 16 组断言通过，但核心算子矩与路径传递尚无 Lean 形式化。

## 7. L3 正文与源码获取指引

- 公开归档原文与核验文档：`https://github.com/bmryggdrasil/goldbach-research/blob/main/papers/english/paper-D.pdf` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/VERIFICATION.md` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/scope.tex`
- 本仓 L1 索引与验算脚本：[`bai-2026-parity-shifted-primes-overlap.json`](../index.d/bai-2026-parity-shifted-primes-overlap.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md) · [`lu-wang-wu-2026-hl-chowla`](./lu-wang-wu-2026-hl-chowla.md) · [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) · [`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF，仅保存独立撰写的诚实核查摘要、公开归档指针与独立复算代码。
