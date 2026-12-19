# Hilbert's Inequality (`montgomery-vaughan-1974-hilbert-inequality`)

## 1. 元信息与适用定位

- **规范 ID**：`montgomery-vaughan-1974-hilbert-inequality`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Hugh L. Montgomery & Robert C. Vaughan，*Journal of the London Mathematical Society* (2) 8(1) (1974), 73–82（`DOI: 10.1112/jlms/s2-8.1.73` · `OpenAlex: W1987687954`）
- **核查裁决**：`VERIFIED_SOUND`（Hilbert 广义不等式与 Dirichlet 多项式均值定理的 10 页精炼经典：将均匀间距 Hilbert 常数锐化至不可改进的 $\pi$，同时给出非均匀局部间距 $\delta_r$ 的 $3\pi/2$ 界与显式 Dirichlet 多项式 $L^2$ 均值定理；全部 8 项必检 `PASS`）
- **核心假设**：无条件（`unconditional`）；全部常数完全显式（`constants_effective: true`）
- **关联本仓障碍与模块**：无特定障碍阻断（通用解析数论工具） · `MixedLargeSieveKit`、`DIHybridLargeSieveKit`、`LargeValuesRankinSieveKit`、`SparseFourierSpacingKit`

## 2. 核心问题与一页导读

经典的 Schur–Hilbert 不等式指出，对整数节点 $\lambda_r = r$，斜对称双线性型 $\left|\sum_{r \neq s} \frac{u_r \bar{u}_s}{r - s}\right| \le \pi \sum_r |u_r|^2$ 且常数 $\pi$ 最优。在解析数论的 Dirichlet 多项式均值估计与大筛法中，节点 $\lambda_r$ 往往是**任意实数**（例如 $\lambda_n = \log n$，其间距 $\log(n+1) - \log n \sim 1/n$ 随 $n$ 剧烈收缩），亟需同时适用于均匀间距 $\delta$ 与非均匀局部间距 $\delta_r = \min_{s \neq r} |\lambda_r - \lambda_s|$ 的广义 Hilbert 不等式。

作为 [`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md) 的直接姊妹篇，Montgomery 与 Vaughan 在这篇仅 10 页的 JLMS 经典中，利用特征向量极值分析与留数/部分分式估计，一举证明了两个标志性定理：（1）均匀间距 $\delta$ 下最优常数**精确为 $\pi$**（从早期的 $3\pi/2$ 锐化至不可改进的 $\pi$）；（2）非均匀局部间距 $\delta_r$ 下常数不超过 **$3\pi/2$**。作为立竿见影的推论，将其代入 $\lambda_n = \log n$ 立即导出显式锐利的 **Dirichlet 多项式均值定理** $\int_0^T |\sum_{n \le N} a_n n^{-it}|^2 dt = (T + O(N))\sum |a_n|^2$，成为全套零点密度估计（[`ingham-1940-zero-density`](./ingham-1940-zero-density.md)、[`huxley-1972-consecutive-primes`](./huxley-1972-consecutive-primes.md)、[`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)）与 Halász 大值方法的底层发动机。

## 3. 核心定理、边界与定量结果

- **Theorem 1（均匀间距锐利 Hilbert 不等式，常数 $\pi$ 最优）**：设 $\lambda_1, \dots, \lambda_R \in \mathbb{R}$ 满足 $|\lambda_r - \lambda_s| \ge \delta > 0$（$\forall r \neq s$），则对任意复向量 $u_1, \dots, u_R \in \mathbb{C}$ 成立
  $$\left|\sum_{\substack{1 \le r, s \le R \\ r \neq s}} \frac{u_r \bar{u}_s}{\lambda_r - \lambda_s}\right| \le \pi\, \delta^{-1} \sum_{r=1}^R |u_r|^2.$$
  常数 $\pi$ 不可改进（取 $\lambda_r = r$ 与平面波 $u_r = e^{i r \theta}$ 在 $\theta \to 0^+,\; R \to \infty$ 时，比值趋近于 Toeplitz 符号 supremum $\sup_{\theta \in (0, 2\pi)} |\pi - \theta| = \pi$）。
- **Theorem 2（非均匀局部间距 Hilbert 不等式，常数 $3\pi/2$）**：设 $\lambda_1, \dots, \lambda_R \in \mathbb{R}$ 两两相异，定义局部间距 $\delta_r = \min_{s \neq r} |\lambda_r - \lambda_s|$，则对任意 $u_1, \dots, u_R \in \mathbb{C}$ 成立
  $$\left|\sum_{\substack{1 \le r, s \le R \\ r \neq s}} \frac{u_r \bar{u}_s}{\lambda_r - \lambda_s}\right| \le \frac{3\pi}{2} \sum_{r=1}^R |u_r|^2 \delta_r^{-1}.$$
  （后由 Preissmann 1984 将非均匀常数进一步收紧至 $\sqrt{1 + \frac{2}{3}\sqrt{\frac{6}{5}}}\,\pi \approx 1.3154\pi$。）
- **Theorem 3 / Corollary 3（Dirichlet 多项式均值定理）**：展开平方并逐项积分
  $$\int_0^T \left|\sum_{n=1}^N a_n n^{-it}\right|^2 dt = T \sum_{n=1}^N |a_n|^2 + \sum_{\substack{1 \le m, n \le N \\ m \neq n}} a_m \bar{a}_n \frac{(n/m)^{iT} - 1}{i \log(n/m)},$$
  将非对角项拆成两组 $\lambda_n = \log n$ 的 Hilbert 双线性型（其中局部间距 $\delta_n = \min_{m \neq n} |\log(n/m)| = \log(1 + 1/n) \sim 1/n$），直接由 Theorem 2 给出完全显式误差界：
  $$\left|\int_0^T \left|\sum_{n=1}^N a_n n^{-it}\right|^2 dt - T \sum_{n=1}^N |a_n|^2\right| \le 3\pi \sum_{n=1}^N |a_n|^2 \delta_n^{-1} = O\!\left(\sum_{n=1}^N n |a_n|^2\right) = O\!\left(N \sum_{n=1}^N |a_n|^2\right).$$

## 4. 关键方法机制与本仓工具库衔接

1. **特征值极值法（Extremal Eigenvector Method）**：
   - 将斜 Hermitian 矩阵 $A_{rs} = i\, w_r w_s / (\lambda_r - \lambda_s)$（$r \neq s$）的谱半径问题转化为最大实特征值 $\mu$ 满足 $\mu x_r = i \sum_{s \neq r} \frac{w_r w_s x_s}{\lambda_r - \lambda_s}$；
   - 取模长平方加权和并利用部分分式恒等式 $\frac{1}{(\lambda_r - \lambda_s)(\lambda_r - \lambda_t)} + \text{循环置换} = 0$（三项循环恒等式！）大幅消去交叉项，仅留下对角正项 $\sum_{s \neq r} \frac{1}{(\lambda_r - \lambda_s)^2}$，从而借助经典余切展开 $\sum_{k \neq 0} \frac{1}{k^2} = \frac{\pi^2}{3}$ 干净利落地导出常数 $\pi$（均匀）与 $3\pi/2$（非均匀）。
2. **与本仓工具库的衔接**：
   - `MixedLargeSieveKit`、`DIHybridLargeSieveKit` 与 `SparseFourierSpacingKit` 直接对应频率间距加权大筛法与稀疏傅里叶间距估计；
   - `LargeValuesRankinSieveKit` 衔接由本文 Dirichlet 多项式均值定理驱动的大值估计与零点密度工具；
   - 配套参考：[`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md)、[`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md)（Ch. 7）与 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md)（Ch. 9）。

## 5. 已知勘误、边界局限与排雷警示

- **严防把均匀常数 $\pi$ 误用到非均匀局部间距 $\delta_r$**：本文 Theorem 1 对**均匀间距** $\delta$ 证出锐利常数 $\pi$，但对**非均匀局部间距** $\delta_r$，Theorem 2 证出的显式常数是 **$3\pi/2$**（后续 Preissmann 1984 改进为 $\sqrt{1 + \frac{2}{3}\sqrt{6/5}}\,\pi \approx 1.3154\pi$），在形式化或显式常数引用中切不可混写为「MV 1974 对非均匀 $\delta_r$ 证出常数 $\pi$」。
- **Dirichlet 多项式余项对系数的加权结构**：更精细的误差项是 $O(\sum_{n=1}^N n |a_n|^2)$（或更精确地 $3\pi \sum |a_n|^2 \delta_n^{-1}$）而非仅粗放的 $O(N \sum |a_n|^2)$；当系数 $a_n$ 集中于较小指标或呈衰减型（如 $a_n = n^{-\sigma}$）时，保留逐项权重 $\delta_n^{-1} \approx n + 1/2$ 可显著收紧显式上界。
- **短积分窗口 $T \ll N$**：当 $T < N$ 时非对角项可能与主项同阶甚至占优，此时只能得到上界 $\ll (T + N) \sum |a_n|^2$ 而不再有渐近等式 $T \sum |a_n|^2 (1 + o(1))$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（`DOI: 10.1112/jlms/s2-8.1.73` · `OpenAlex: W1987687954` + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §7 独立断言）
- **核查范围声明**：本次核查基于 OpenAlex/JLMS 实时核验书目元信息（`W1987687954`，被引 373 次）、[`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) Ch. 7 与 [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) Ch. 9 对均匀/非均匀常数的交叉核对，以及纯标准库 Python 对均匀与三类非均匀网格 Hilbert 双线性型和 Dirichlet 多项式积分的独立精确数值复算；未对 1974 年印刷 PDF 执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 7]`）**：
  - **均匀间距 $\lambda_r = r$（Theorem 1，锐利常数 $\pi \approx 3.1416$）**：在平面波探针 $u_r = e^{i r \theta}$ 下，$(R, \theta) = (20, 0.25),\; (60, 0.12),\; (160, 0.05)$ 的归一化双线性型比值依次单调递增为 `2.5658 < 2.7217 < 2.8120 < pi`，清晰逼近不可改进常数 $\pi$；
  - **三类非均匀间距（Theorem 2，常数 $3\pi/2 \approx 4.7124$）**：在 $R = 40$ 的对数网格 $\log r$、幂次网格 $r^{1.35}$ 与成簇扰动网格 $r + 0.15(-1)^r$ 上用局部间距加权相位向量测得比值分别为 `2.6027`、`2.6381`、`1.9336`，全部严格满足 $\le 3\pi/2$；
  - **Dirichlet 多项式均值定理（Theorem 3，$N = 30$）**：精确解析积分公式与 1,200 段复化 Simpson 数值积分在 $T = 40$ 处吻合至 `5.1e-08`（排除任何代数推导失误）；在 $T \in \{40, 200, 1000\}$ 上全部严格满足显式非对角界 $\le 3\pi \sum |a_n|^2 \delta_n^{-1}$，且相对偏差在 $T = 1000$ 处已收敛至 `0.00110`（`< 0.05`）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 均匀与非均匀节点条件及复系数任意性界定严密；
  - `log_and_boundary_terms`: `PASS` — $\delta_n = \min_{m \neq n} |\log(n/m)|$ 端点（$n=1$ 与 $n=N$）边界准确；
  - `sign_and_parity`: `PASS` — 斜对称核 $1/(\lambda_r - \lambda_s)$ 与三项循环部分分式符号准确无误；
  - `effectiveness_clarity`: `PASS` — 常数 $\pi$（均匀）与 $3\pi/2$（非均匀）完全显式；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件线性代数与复分析证明；
  - `scaling_edge_cases`: `PASS` — 验证了短/长 $T$ 窗口与三类非均匀网格的尺度行为；
  - `citation_and_errata`: `PASS` — DOI 与 OpenAlex 书目记录精确无误，清晰区分均匀 $\pi$ 与非均匀 $3\pi/2$；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §7 全部断言高精通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（LMS / *Journal of the London Mathematical Society*）：`https://doi.org/10.1112/jlms/s2-8.1.73`
- OpenAlex 书目记录：`https://openalex.org/W1987687954`
- 关联姊妹篇与专著：[`montgomery-vaughan-1973-large-sieve`](./montgomery-vaughan-1973-large-sieve.md) · [`montgomery-vaughan-2007-mnt-i`](./montgomery-vaughan-2007-mnt-i.md) · [`iwaniec-kowalski-2004-ant-monograph`](./iwaniec-kowalski-2004-ant-monograph.md) · [`guth-maynard-2024-large-values`](./guth-maynard-2024-large-values.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方书目指针，绝不镜像原 PDF。
