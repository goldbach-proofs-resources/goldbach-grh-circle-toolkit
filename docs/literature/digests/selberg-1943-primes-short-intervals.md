# On the normal density of primes in small intervals, and the difference between consecutive primes (`selberg-1943-primes-short-intervals`)

## 1. 元信息与适用定位

- **规范 ID**：`selberg-1943-primes-short-intervals`（L1 索引：[`selberg-1943-primes-short-intervals.json`](../index.d/selberg-1943-primes-short-intervals.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（1943 年前 DOI 时代北欧经典长文）
- **作者与出处**：Atle Selberg，*Archiv for Mathematik og Naturvidenskab* 47 (1943), no. 6, 87–105（重印于 *Atle Selberg Collected Papers*, Vol. I；无已核验 DOI/OpenAlex 标识）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（RH 短区间素数方差理论与素数间隙二阶矩的奠基里程碑，直接铺垫 [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) 与当代短区间哥猜研究 `chirre-hagen-2025-goldbach-short-intervals` / `bai-2026-goldbach-one-sided-short-grh`；须牢记其依赖 RH、仅属 $L^2$ 「几乎处处」而非逐区间存在性，且常数非显式）
- **核心假设**：黎曼猜想（`rh`）；渐近记号 $\ll$，常数非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `ZetaSelbergMeanValueKit`、`GoldstonMontgomery1987Kit`、`ShortWindowConvolutionKit`

## 2. 核心问题与一页导读

即使假定黎曼猜想（RH），对**每一个**短区间 $(x, x+h]$ 证明必含素数，迄今仍只能做到 Cramér (1920/1936) 级别的 $h \gg \sqrt{x}\log x$——距 Cramér 启发式猜想的 $O(\log^2 x)$ 相去甚远。Atle Selberg 在 1943 年的这篇经典论文中采取了决定性的范式转换：不再强求每个区间同时成立，而是通过显式公式与 Plancherel/Parseval 积分估计短区间 Chebyshev 计数的 **$L^2$ 均值方差**（后称 **Selberg 积分**）
$$J(X, H) := \int_X^{2X} \bigl(\psi(x + H) - \psi(x) - H\bigr)^2 \, dx.$$
Selberg 在 RH 下证明了 $J(X, H) \ll H X \log^2(2X/H)$，从而一举将**几乎所有**短区间的素数正规密度阈值直接压到了 $\Phi(x)\log^2 x$（其中 $\Phi(x) \to \infty$ 可任意缓慢增长），并由此顺势导出相邻素数间隙平方和的经典上界 $\sum_{p_n \le x} (p_{n+1} - p_n)^2 \ll x \log^3 x$。这一工作不仅成为 Goldston–Montgomery (1987) 沟通素数方差与零点对关联（[`montgomery-1973-pair-correlation`](./montgomery-1973-pair-correlation.md)）的直接起点，更直接催化了 RH/GRH 下短区间哥德巴赫数存在性（[`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md)、[`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md) 以及 Wave 11B 的 `chirre-hagen-2025-goldbach-short-intervals` 与 `bai-2026-goldbach-one-sided-short-grh`）的整个现代谱系。

## 3. 核心定理、边界与定量结果

- **Selberg 短区间 $L^2$ 方差定理（RH）**：假定黎曼猜想成立，则对一切 $1 \le H \le X$ 满足
  $$J(X, H) = \int_X^{2X} \bigl(\psi(x + H) - \psi(x) - H\bigr)^2 \, dx \ll H X \log^2\!\left(\frac{2X}{H}\right).$$
- **短区间素数几乎处处正规密度定理（RH）**：设 $\Phi(x) \to \infty$ 且 $\Phi(x) \le x/\log^2 x$，令 $H = \Phi(x)\log^2 x$。由 Chebyshev 不等式立即得归一化方差满足
  $$\frac{1}{X}\int_X^{2X} \left(\frac{\psi(x + H) - \psi(x) - H}{H}\right)^2 dx \ll \frac{\log^2 X}{H} = \frac{1}{\Phi(X)} \longrightarrow 0,$$
  故**几乎所有**短区间 $(x, x + \Phi(x)\log^2 x]$ 内恰有正规渐近个数 $\sim \Phi(x)\log x$ 个素数。
- **相邻素数间隙二阶矩定理（RH）**：假定 RH，则对充分大 $x$ 成立
  $$\sum_{p_n \le x} (p_{n+1} - p_n)^2 \ll x \log^3 x.$$
  由此直接推得满足 $p_{n+1} - p_n \ge H$ 的大间隙个数为 $O(x \log^3 x / H^2)$，且所有超过 $\Phi(x)\log^2 x$ 的间隙总长度占 $[1, x]$ 的比例趋于 $0$。

## 4. 关键方法机制与本仓工具库衔接

1. **显式公式 + Plancherel 能量提取**：
   - 将 $\psi(x + H) - \psi(x) - H$（或对数尺度变量 $\psi(e^\tau(1+\delta)) - \psi(e^\tau) - \delta e^\tau$）通过 Riemann–von Mangoldt 显式公式展开为非平凡零点和 $-\sum_\rho \frac{(1+\delta)^\rho - 1}{\rho} e^{\rho \tau}$；
   - 在 RH（$\operatorname{Re}(\rho) = 1/2$）下，利用傅里叶/Mellin Plancherel 恒等式把关于 $\tau$ 的 $L^2$ 积分转化为关于零点虚部差 $\gamma - \gamma'$ 的加权双和；
   - 仅用无条件的 Riemann–von Mangoldt 局部零点计数 $N(T + 1) - N(T) \ll \log T$（不假定零点对关联），即可控制对角与近对角双和得到 $\log^2(2X/H)$ 因子（其中额外的 $\log$ 恰源于局部零点密度上界，后来 Goldston–Montgomery 1987 证明假定零点对关联可再省去一个 $\log$，将上界锐化为渐近公式 $\sim H X \log(X/H)$）。
2. **与本仓 Lean 4 工具库和 2026 前沿的衔接**：
   - 本仓 `ZetaSelbergMeanValueKit` 与 `GoldstonMontgomery1987Kit` 直接形式化了 Selberg 积分与零点对关联的解析接口；
   - `ShortWindowConvolutionKit` 承接短区间素数方差向短区间哥德巴赫卷积的迁移；
   - 与 Wave 11B 显式化前沿 `chirre-hagen-2025-goldbach-short-intervals`（RH 下所有 $x \ge 2$ 在 $(x, x + 123\log^2 x]$ 内均存在哥德巴赫数）及 `bai-2026-goldbach-one-sided-short-grh` 构成经典源头与当代显式/单侧推进的直接呼应。

## 5. 已知勘误、边界局限与排雷警示

- **【核心排雷】几乎处处（$L^2$）≠ 逐区间存在性（`B09` / `B11`）**：Selberg (1943) 的 $\Phi(x)\log^2 x$ 结论严格是**测度论意义下几乎所有区间**的结论；只要把「几乎所有」换成「每一个 $x$」，即便假定 RH 也立刻退回到 Cramér 的 $\sqrt{x}\log x$。在二元哥德巴赫问题中，这种 $L^2$ 例外集控制（[`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md)）与逐点全大偶数证明之间的不可逾越沟壑正是 `B09-grh-pointwise-single-log-gap` 与 `B11-beyond-grh-zero-conjectures` 的实质。
- **RH 强条件依赖与 $\log^2 x$ 冗余**：全文无条件部分极弱（无条件短区间素数需转看 [`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md) 与 [`baker-harman-pintz-2001-consecutive-primes`](./baker-harman-pintz-2001-consecutive-primes.md)）；此外二阶矩 $O(x\log^3 x)$ 比真实启发式 $\sim 2 x \log x$ 多出 $(\log x)^2$ 因子。
- **书目获取注意**：1943 年北欧战时原刊 *Arch. Math. Naturvid.* 47(6) 无 DOI/OpenAlex 索引，工程复核与现代引用可对照 *Atle Selberg Collected Papers* Vol. I 及 [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) 相关章节。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（前 DOI 北欧档案出处核验 + [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) / [`montgomery-1973-pair-correlation`](./montgomery-1973-pair-correlation.md) 交叉校对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §2 独立断言）
- **核查范围声明**：本次核查基于经典解析数论二级权威文献（Montgomery–Vaughan、Goldston–Montgomery 1987、Selberg 文集书目）对核心定理量纲与 RH 依赖链的交叉校对，以及纯标准库 Python 对 $x \le 10^5$ 全部素数间隙二阶矩与 $19{,}401$ 个短区间 $(n, n + c\log^2 n]$ 正规密度方差衰减的独立实测；因 1943 年北欧原刊无公开 DOI/OpenAlex 电子全文，未执行逐页 OCR，所有外部标识符诚实置 `null`。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 2]`）**：
  - **素数间隙二阶矩实测**（$x \le 10^5$ 全部 `9,592` 个素数）：精确算得 $S_2(10^5) = \sum_{p_{n+1} \le 10^5} (p_{n+1} - p_n)^2 = 1{,}659{,}873$；归一化比值 $S_2(x) / (x \log^3 x)$ 在 $x = 10^4, 3\times 10^4, 10^5$ 处严格单调下降 `0.0158 -> 0.0131 -> 0.0109`（远低于 Selberg RH 上界 $O(1)$），同时真实 Cramér 尺度比 $S_2(10^5) / (10^5 \log 10^5) = 1.442 \in (1.2, 2.2)$；
  - **短区间正规密度与 $1/c$ 方差衰减实测**：在 $n \in [2000, 99000]$（步长 5，共 `19,401` 个窗口）检验 $(n, n + \lfloor c\log^2 n\rfloor]$（$c = 1, 2, 4$），三组均值比均落在 $(0.96, 1.04)$，归一化方差随 $c$ 严格按 Selberg $1/\Phi(x)$ 规律下降：`Var(c=1/2/4) = (0.0385, 0.0160, 0.0069)`，落入预期值 $\pm 25\%$ 正规带内的窗口比例严格单调上升：`0.795 -> 0.951 -> 0.998`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格为「几乎所有区间」的 $L^2$ 结论，不可误用为逐区间存在性；
  - `log_and_boundary_terms`: `PASS` — $J(X, H) \ll HX\log^2(2X/H)$ 与 $\Phi(x)\log^2 x$ 边界尺度精确一致；
  - `sign_and_parity`: `PASS` — $L^2$ 平方积分与二阶矩非负性无符号歧义；
  - `effectiveness_clarity`: `CAVEAT` — 原文采用非显式渐近 $\ll$ 记号，无具体数值常数；
  - `circularity_hidden_assumptions`: `CAVEAT` — 核心定理严格依赖未证明的黎曼猜想（RH）；
  - `scaling_edge_cases`: `PASS` — $1 \le H \le X$ 与 $\Phi(x) \to \infty$ 标度条件完备；
  - `citation_and_errata`: `CAVEAT` — 前 DOI 北欧期刊缺乏独立数字标识（全置 `null`），建议对照 *Collected Papers* Vol. I；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 2]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方书目门户：`https://zbmath.org/`（*Arch. Math. Naturvid.* 47 (1943), no. 6, 87–105；重印于 Springer *Atle Selberg Collected Papers*, Vol. I）
- 关联文献与前后传承：[`montgomery-1973-pair-correlation`](./montgomery-1973-pair-correlation.md) · [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) · [`kaczorowski-perelli-pintz-1993-goldbach-short`](./kaczorowski-perelli-pintz-1993-goldbach-short.md) · [`baker-harman-pintz-2001-consecutive-primes`](./baker-harman-pintz-2001-consecutive-primes.md)（另参见 Wave 11B 显式短区间哥猜前沿 `chirre-hagen-2025-goldbach-short-intervals` 与 `bai-2026-goldbach-one-sided-short-grh`）
- 版权提示：1943 年期刊与 Springer 文集版权文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方门户指针，绝不镜像原 PDF。
