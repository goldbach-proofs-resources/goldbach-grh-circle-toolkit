# Unconditional explicit forcing bounds and double-composite divisor correlations for Goldbach complements (`bai-2026-unconditional-forcing-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`bai-2026-unconditional-forcing-goldbach`
- **轨道 / 类型**：`frontier` / `preprint`（英文独立研究稿 **Paper B**，27 页）
- **作者与出处**：Mengruan Bai（白梦阮），Independent Research Archive (`bmryggdrasil/goldbach-research`；联系邮箱：`zhuyf58@mail2.sysu.edu.cn`；稿件日期 2026-12-13）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**二元哥德巴赫猜想仍完全开放**；完全无条件地建立素数权 $\vartheta$ 与两类截断 Möbius 合数权 $E, R$ 之间的 $3\times 3$ 秩 1 偏差相关矩阵，并在单个大偶数 $H$ 上把 $g(H) \le 0.0004$ 转化为至多 $40{,}000$ 个无权素因子形状区域上的显式强迫偏差 $22.3\% / 21.4\% / 25.8\% / 29.7\% / 8.7\%$；**关键边界与纠错**：仅属必要条件而不排除异常，无 Lean 形式化、公开仓库未附带 `verify.py`，且本次原文精读纠正了仓库 `VERIFICATION.md` 表格误将 Paper B 归为依赖 Bettin–Chandee 的笔误）
- **核心假设**：**完全无条件**（`unconditional`，不假定 RH/GRH 或任何 $L$-函数零点假设；核心仅用 PNT、Siegel–Walfisz、BV、大筛、Selberg 筛与初等四阶矩 Kloosterman 界；仅 Theorem 1.2 的 $22.3\%$ 精化版额外调用 Lichtman 2023 Prop. 5.2 + Iwaniec 线性筛）；起算点 $H_0$ **非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B02-chebyshev-product-log`、`B05-pan-double-moebius-region-Q` · `MoebiusDivisorComplementKit`、`MoebiusLogDivisorsKit`、`SelbergSieveKit`、`RecentGoldbachSieveMomentsKit`；紧密对照 [`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md)、[`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md)、[`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) 与同系列 [`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md)

## 2. 核心问题与一页导读

若某个充分大偶数 $H$ 缺失中央素数对（或归一化计数 $g(H) = \frac{1}{M_H}\sum_{n\in (H/3, 2H/3)} \vartheta(n)\vartheta(H-n) \le 0.0004$），在不假设任何 GRH 或 $L$-函数零点猜想的前提下，这会在**同一个固定偶数 $H$** 的合数补数分解结构上强迫出多大幅度的统计异常？

白梦阮的 **Paper B** 利用两类在 $\sqrt{n}$ 附近截断的 Möbius 除数权——线性偶层权 $E(n) = \mathbf{1}_{2\mid \omega(n)}\sum_{d\mid n}\mu(d)(\frac{1}{2}\log\operatorname{rad} n - \log d)_+$ 与二次剩余权 $R(n) = \frac{1}{\log n}\sum_{d\mid n}\mu(d)(\log n - 2\log d)_+^2 - \vartheta(n)$——无条件证明 $3\times 3$ 相关性矩阵 $([X_i, X_j]_H)$ 相对均值矩阵 $b b^T$ 的偏差具有**精确秩 1 结构** $(g-1)w w^T$！接着通过平方 Fourier 公式与有限差分消失区域（§5）精确包围各素因子层的绝对形状积分 $U_k$，从而把有符号矩阵偏差无损转换为至多 $40{,}000$ 个预设正测度、**单位无权计数区域**上的显式相对百分比强迫界。

## 3. 核心定理、边界与定量结果

以下全部定理与数值均核对自 `paper-B.pdf` 全文 27 页：

- **Theorem 1.1（无条件秩 1 相关矩阵）**：取 $X = (\vartheta, E, R)$，$b = (1, 1/2, 3)^T$，$w = (1, -1/2, -1)^T$ 及 Ford–Tenenbaum 常数 $\delta = 1 - \frac{1+\log\log 2}{\log 2} = 0.08607\ldots$，则对任一充分大偶数 $H$（不限素因子），
  $$\bigl([X_i, X_j]_H\bigr)_{i,j=1}^3 = b b^T + (g - 1) w w^T + O\bigl(L^{-\delta+o(1)}\bigr) = \begin{pmatrix} g & 1 - g/2 & 4 - g \\ 1 - g/2 & g/4 & 1 + g/2 \\ 4 - g & 1 + g/2 & 8 + g \end{pmatrix} + O\bigl(L^{-\delta+o(1)}\bigr).$$
  - 特别地，右下角 $2\times 2$ 纯双合数块直接锁定素数对计数：例如双合数 $[E, E]_H = g/4 + O(L^{-\delta+o(1)})$！
- **Theorem 1.2（二、三素因子层强迫界）**：记 $K_2 = 4 x_1 x_2,\ K_3 = 8 x_1 x_2 - 2(1-2x_3)_+^2$ 及 $S_{23}$ 为 $n$ 为素数、$\omega(m)\in\{2,3\}$ 的二次形状和。对任意大偶数 $H$ 无条件成立
  $$g + S_{23} \ge 3.82692 - o(1) \qquad (\text{仅用 }\sqrt{H}\text{ 级分布时为 }3.79888 - o(1)).$$
  若 $g(H) \le 0.0004$，则在至多 $40{,}000$ 个预设正测度无权区域 $B_{k,j}$（$k\in\{2,3\},\ 0 \le j < 20{,}000,\ x_1 > 10^{-8}$）中必有某区域满足 $N_{B_{k,j}} > 1.223\,P_{B_{k,j}}$（超均值基准 **$22.3\%$**；仅用平方根级分布时为 $> 1.214\,P_{B_{k,j}}$，即 **$21.4\%$**）。
- **Theorem 1.3（双边及双合数无权强迫界，全部仅用平方根级分布）**：对充分大偶数 $H$，若 $g(H) \le 0.0004$，在各自至多 $40{,}000$ 个预设正测度无权区域中（双合数族精确为 $39{,}772$ 个）同时强迫：
  1. $n$ 素数、$m$ 合数且 $K_{\omega(m)} > 0$：存在区域满足 $N_B > 1.258\,P_B$（**$+25.8\%$**）；
  2. $n$ 素数、$m$ 合数：存在正权区 $N_B > 1.297\,P_B$ 或负权区 $N_B < 0.703\,P_B$（偏差 **$>29.7\%$**）；
  3. **$n, m$ 均为合数**：存在 $K_{\omega(n)}K_{\omega(m)} > 0$ 区 $N_B < 0.913\,P_B$ 或负号区 $N_B > 1.087\,P_B$（偏差 **$>8.7\%$**）。
- **Proposition 5.1 & Corollary 6.1（形状积分与五项同步有符号检验）**：精确闭合式 $D_2 = 2,\ D_3 = 4\log 2 - \pi^2/6 \approx 1.127654,\ D_5 = -\frac{2}{3}\pi^2\log 2 + 3\zeta(3) + \frac{\pi^4}{120} \approx -0.142812$，偶数层 $k \ge 4$ 上 $K_k \equiv 0$，$\sum_{k\ge 2} D_k = 3$，$U = \sum_{k\ge 2} U_k < 3.35587$；并给出 5 项同步有符号分块检验（相对绝对均值偏差分别超 $50.4\%, 25.4\%, 15.3\%, 30.3\%, 9.2\%$）。

## 4. 关键方法机制与本仓工具库衔接

1. **中央截断移动与双大变量联合计数（§§2–3）**：$E(n) = C^*(n) - \frac{1}{2}\Lambda(\operatorname{rad} n)$ 需将线性截断从 $x_0 = L/2 - B\ell$ 移至 $\frac{1}{2}\log\operatorname{rad} n$，由支持度与 Fourier 二阶矩联合界（Lemma 3.1，给出 Ford–Tenenbaum 指数 $\delta = 0.08607\ldots$）配以双/三/四变量 Bonferroni 筛及 Lemma 3.2 中的初等四阶矩 Kloosterman 界 $|K(h,k;q)| \ll q^{3/4+o(1)}(h,k,q)^{1/4}$ 完成。
2. **保留振荡的平方形状积分与差分消失区（§§5.4–5.5）**：对 $k \ge 7$ 的奇数层，直接取绝对值损失过大；作者改用对称 Dirichlet 密度下的平方 Fourier 积分 $T_{k,j}$（Lemma 5.2）并从球冠 $E_0 = \{\max x_i \le 1/2\}$ 中精准扣除满足 $K_k \equiv 0$ 的星形消失区（式 (5.16)），成功将 $\sum_{k\ge 7} U_k$ 压低至 $< 0.0854$。
3. **与本仓障碍及工具库衔接**：直接将 [`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md) 双 Möbius 区域 $Q$（障碍 `B05`）与 Chebyshev 对数拆分（障碍 `B02`）中的对消结构精细化为可量化无权强迫测试；与本仓 `MoebiusDivisorComplementKit`、`MoebiusLogDivisorsKit`、`SelbergSieveKit`、`RecentGoldbachSieveMomentsKit` 直接对应。

## 5. 已知勘误、边界局限与排雷警示

1. **【二元哥猜仍完全开放：强迫界非不可能证明】**：§7 坦承，尽管 $g \le 0.0004$ 在同一偶数上同时强迫素-合盈余与合-合赤字，但本文的单边筛上界（$4$ 或 $3.44215$ 及 $6000$）远不足以在保留形状区域上排除这些偏差共存；例如若能逐点证得 $S_{23} \le 3.8264$ 才可推出 $g > 0$，该算术界目前完全开放。
2. **【实测纠错：`VERIFICATION.md` 误列 Bettin–Chandee】**：公开仓库 `VERIFICATION.md` 第 55 行表格将 Paper B 的外部依赖写作 `Bombieri–Vinogradov, linear sieve, Bettin–Chandee, prime number theorem`。经逐页通读 `paper-B.pdf` 27 页及文末 8 条参考文献确认：**Paper B 并未引用 Bettin–Chandee**！其 $22.3\%$ 升级版调用的是 [`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md) Prop. 5.2（$\theta = 7/32$）与 [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md)，而 Lemma 3.2 的模 $q$ 乘积同余（式 (3.8)）采用的是自包含初等四阶矩 Kloosterman 论证（参照 [`hughes-2026-two-point-chowla-shifted-primes`](./hughes-2026-two-point-chowla-shifted-primes.md) Lemma 35）。真正依赖 Bettin–Chandee 的是 **Paper III**（[`bai-2026-super-sqrt-parity-reweighting-iii`](./bai-2026-super-sqrt-parity-reweighting-iii.md)）。
3. **【公开归档缺失 `verify.py` 且存在未评审解析推导】**：正文 §§4.4、5.6、6.5 引用的 `verify.py` 尚未打包入 `bmryggdrasil/goldbach-research`；本次审计独立复算了秩 1 矩阵、Eq. (4.5) 全部 200 项、$D_3/D_5$、Eq. (4.6)/(4.10) 与全部强迫门槛余量，但未重放 p. 22 表中 $U_7 \dots U_{19}$ 的 8192 节点有理积分；且全篇无 Lean 形式化、起算点 $H_0$ 未显式化。
4. **【PDF 文本抽取提醒】**：式 (4.10) 末行的 $4 - e^{-\gamma} + 0.06^2 < 3.44215$（$4 - 0.561459 + 0.0036 = 3.4421405 < 3.44215$）在纯文本抽取中上标易展平为 `0.062`（会导致错算成 $3.5005$），引用时须确认该项系 $0.06^2 = 0.0036$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 独立稿核查（`paper-B.pdf` 全文 27 页 + `scope.tex` + `VERIFICATION.md` 逐页审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §6 独立复算）
- **核查范围声明**：本次核查逐页审读了 `paper-B.pdf` 完整 27 页（§§1–7 及全部 8 条参考文献），抓出了 `VERIFICATION.md` 对 Bettin–Chandee 的误归类，并用纯标准库 Python 独立验证了秩 1 矩阵代数、闭合积分、Eq. (4.5)/(4.6)/(4.10) 与 Theorem 1.2/1.3 全部强迫余量；**因公开仓库未附带 `verify.py`，未重放 §5.6 表中 $U_7 \dots U_{19}$ 的 8192 节点有理积分与 13 档双合数连续质量上界，且未对 §3 截断移动与 §4.5 移动剩余类卷积进行形式化核验**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_06_bai_paper_b`，21 组断言全过）**：
  - Theorem 1.1 精确有理矩阵核验：对多组 $g$ 验证 $b b^T + (g-1)w w^T$ 与显示矩阵逐元一致，且偏差矩阵全部 $2\times 2$ 子式精确为 $0$（秩 $\le 1$）；
  - 形状积分与常数：验证 $\delta \in (0.08607, 0.08608)$，$D_3 \in (1.127654, 1.127655)$，$-D_5 \in (0.142812, 0.142813)$，$U < 3.35587$；
  - 全部强迫门槛余量（$g = 0.0004$）：Theorem 1.2 精确算出 $3.826928698$ 与 $3.79888$，并验证 $22.3\%$ 余量 $> 0.00042$、$21.4\%$ 余量 $> 0.00052$；Theorem 1.3 验证 $25.8\%$ 余量 $> 0.00020$、$29.7\%$ 余量 $> 0.00024$、$8.7\%$ 余量 $> 0.00190$ 且双合数 13 档总箱数 $= 39{,}772 \le 40{,}000$；
  - Eq. (4.5)/(4.6)/(4.10)：以精确 `Fraction` 独立跑完 $1 \le k' \le 200$ 全部二项加权和 $\ge 1/8$，验证 $8\cdot 26 e^{2/26}(e^{5/4} + \frac{2 e^{15/8}}{\pi - 5/2}) < 6000$ 及 $s_* = (1/2)/(25/128) - 1/2 = 2.06 \implies 4 - e^{-\gamma} + 0.06^2 < 3.44215$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确作用于单个充分大偶数 $H$，区分平方根分布版与 Lichtman 升级版；
  - `log_and_boundary_terms`: `PASS` — 完整追踪截断尾部 $O(L^{-\delta+o(1)})$ 与小因子边strip $x_1 \le \alpha$ 损耗；
  - `sign_and_parity`: `PASS` — 严格保留 $K_k$ 符号（$K_2, K_3 > 0,\ K_5 \le 0$，偶 $k \ge 4$ 恒零）以确定单边不等式方向；
  - `effectiveness_clarity`: `PASS` — 明确声明相对偏差门槛显式、但起点 $H_0$ 未显式化；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件，清晰隔离平方根级与超平方根级输入；
  - `scaling_edge_cases`: `CAVEAT` — $H_0$ 非有效且单边强迫上界距离排除异常仍有显著鸿沟；
  - `citation_and_errata`: `CAVEAT` — 未同行评审独立研究稿，且公开仓库 `VERIFICATION.md` 误将外部依赖列为 Bettin–Chandee（原文实为 Lichtman 2023 Prop. 5.2）；
  - `empirical_or_formal_check`: `CAVEAT` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §6 全部 21 组断言通过，但公开仓库缺失 `verify.py` 导致 $U_7 \dots U_{19}$ 有理网格未能重放且无 Lean 形式化。

## 7. L3 正文与源码获取指引

- 公开归档原文与核验文档：`https://github.com/bmryggdrasil/goldbach-research/blob/main/papers/english/paper-B.pdf` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/VERIFICATION.md` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/scope.tex`
- 本仓 L1 索引与验算脚本：[`bai-2026-unconditional-forcing-goldbach.json`](../index.d/bai-2026-unconditional-forcing-goldbach.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`pan-1982-new-attempt-goldbach`](./pan-1982-new-attempt-goldbach.md) · [`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md) · [`iwaniec-1980-linear-sieve-error`](./iwaniec-1980-linear-sieve-error.md) · [`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF，仅保存独立撰写的诚实核查摘要、勘误排雷与公开归档指针。
