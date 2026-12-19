# Goldbach numbers in one-sided short intervals and arithmetic progressions under GRH: From $0.82\log^2 H$ to $0.64\log^2 H$ (`bai-2026-goldbach-one-sided-short-grh`)

## 1. 元信息与适用定位

- **规范 ID**：`bai-2026-goldbach-one-sided-short-grh`
- **轨道 / 类型**：`frontier` / `preprint`（英文独立研究稿 **Paper A**，19 页）
- **作者与出处**：Mengruan Bai（白梦阮），Independent Research Archive (`bmryggdrasil/goldbach-research`；联系邮箱：`zhuyf58@mail2.sysu.edu.cn`；稿件日期 2026-12-13）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**二元哥德巴赫猜想仍完全开放**；在 RH/Dirichlet GRH 下提出正定 Fourier 核 + $2\times 2$ 位置相关 Bochner 协方差测度框架，在充分大偶数 $H$ 两侧开区间给出 $0.64\log^2 H$、手算 $0.82\log^2 H$ 与条件移位素数精化 $0.60\log^2 H$ 候选常数及正比例高重数哥德巴赫数；**关键边界**：严格排除中心 $H$ 本身、所有起算点 $H_0$ 非有效、解析推导未经同行评审且 §5.3 引用的 `verify.py`/`windows_*.csv` 尚未打包入公开归档）
- **核心假设**：普通短区间仅需 $\zeta(s)$ 的 RH（`rh`）与经典 Bombieri–Vinogradov；任意偶步长算术级数需整除步长 $d$ 之导子的 Dirichlet GRH（`grh`）；Theorem 1.3 另需 Lichtman (`arXiv:2309.08522`) Prop. 5.2 + Iwaniec 线性筛及 $\operatorname{rad}(d)\mid H$；起算阈值**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B10-even-odd-character-covariance`、`B12-green-tao-and-moments` · `GoldstonMontgomery1987Kit`、`WeightedCovarianceKit`、`FejerWindowVarianceKit`、`SelbergSieveKit`；重点对照 [`chirre-hagen-2025-goldbach-short-intervals`](./chirre-hagen-2025-goldbach-short-intervals.md)、[`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md)、[`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md) 与同系列 [`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md)

## 2. 核心问题与一页导读

在 RH 下，短区间内哥德巴赫数的存在性长度处于 $O(\log^2 H)$ 量级。[`chirre-hagen-2025-goldbach-short-intervals`](./chirre-hagen-2025-goldbach-short-intervals.md)（`arXiv:2512.23534v1`）通过显式 Selberg 积分证明对**一切** $x \ge 2$ 在 $(x, x + 123\log^2 x]$ 中至少含一个哥德巴赫数。白梦阮的 **Paper A** 转向渐近最优常数、重数下界、正比例覆盖及等差数列一致性：针对任意充分大偶数 $H$ 与偶步长 $d$，作者引入两项机制突破：
1. 在 Montgomery (1973) / Carneiro–Milinovich–Ramos 风格的正定 Fourier 测试下，仅靠特征正交性对角区就将短区间素数方差系数压低至 $c_z = 2570268247/3037500000 < 0.8462$（§2）；
2. 取谱极限时保留素数位置坐标 $u$ 与反射坐标 $1-u$，得到两个不同频率尺度 $u\xi$ 与 $(1-u)\xi$ 上的 $2\times 2$ 半正定矩阵测度 $P_u$（§4）；若单侧区间几乎缺失素数对，则互协方差在整段 $[0, 1]$ 上被强制锁死为 $\int e(-s\xi)\,\mathrm{d}P_u^{12}(\xi) = -1$（Lemma 4.2），最终被显式有理矩阵测试（§5）导出矛盾。

## 3. 核心定理、边界与定量结果

以下全部定理与数字均直接核对自 `paper-A.pdf` 全文 19 页及 `scope.tex`：

- **Theorem 1.1（短算术级数）**：假定整除偶步长 $d$ 的本原 Dirichlet $L$-函数满足 GRH。对固定 $a_0 \in [0, 1/2)$（$m_0 = 1 - 2a_0$），存在仅依赖 $a_0$ 的正数 $c_1, c_2, \delta_0, H_0$，使只要 $H \ge H_0$、$m_0 K C \ge 0.6375 L^2$ 且 $dK \le \delta_0 H$（其中 $C = d|\mathcal{A}|/\varphi(d)^2$），对左右两符号 $\sigma \in \{-1, +1\}$ 均至少有 $c_1 K$ 个整数 $1 \le k < K$ 满足
  $$r_{a_0}(H + \sigma d k; H) \ge c_2 \frac{H C}{L^2}.$$
- **Corollary 1.2（单侧短区间，仅需 $\zeta$ 的 RH）**：取 $d = 2, C = 2$。对一切充分大偶数 $H$，开区间 $(H - 0.64\log^2 H, H)$ 与 $(H, H + 0.64\log^2 H)$ 内**各自**包含 $\gg \log^2 H$ 个不同哥德巴赫数，且每个至少有 $\gg H/\log^2 H$ 个有序素数对表示。若要求两枚素数均落在中央窗 $(H/3, 2H/3)$（$a_0 = 1/3,\ m_0 = 1/3$），区间长度乘 $3$ 变为 **$1.92\log^2 H$**。
- **Proposition 5.2（纯手算版本 $0.82\log^2 H$）**：利用 13 项整数向量 $v = (6,16,20,18,9,2,0,-2,-9,-18,-20,-16,-6)$ 的自相关构造零点测试，得 $c'_z = 355102/416256 < 0.8531$；配以 $M = 3,\ t = 1/(4\pi^2),\ B(x) = (\operatorname{sinc}^2 x - t)_+,\ D_u(x) = \operatorname{sinc}(ux)\operatorname{sinc}((1-u)x)$，全程手算即得 $0.8199 < 0.82$（中央窗 $2.46\log^2 H$），不依赖任何外部数据文件。
- **Proposition 5.3 & Theorem 1.3（证书与移位素数精化 $0.60\log^2 H$）**：
  - 47 节点分段线性测试 $\Psi$（步长 $1/18$）精确给出 $c_z = \frac{2570268247}{3037500000} < 0.8462$；
  - BV 情形（`windows_bv.csv`，$M = 3,\ s = 60,\ (b_1,b_2,b_3)=(30,30,88)$）：$\int B = 15536/25025,\ q_0 = 0.8242 \implies c_z\int B / q_0 < 0.6374 < 0.6375 \implies 0.64\log^2 H$；
  - 移位素数精化（Theorem 1.3 + 附录 A，`windows_shift.csv`，$M = 2.443,\ s = 54,\ (b_1,b_2,b_3)=(36,33,91)$）：在 $\operatorname{rad}(d)\mid H$ 下由 Lichtman (`arXiv:2309.08522`) Prop. 5.2 与 Iwaniec 线性筛导出素数差常数 $S = 3.443$（$s_* = 447/217$），得 $\int B = 5472/9625,\ q_0 = 0.8116 \implies c_z\int B/q_0 < 0.5928 < 0.593 \implies 0.60\log^2 H$（中央窗 $1.80\log^2 H$）。

## 4. 关键方法机制与本仓工具库衔接

1. **双尺度 Bochner 协方差对偶（§§4–5）**：由 Lemma 2.1（显式公式方差界）与 Lemma 3.3（Selberg 素数差局部二阶矩 $S h^2|J|$），沿序列提取几乎处处 $u \in I$ 上的 $2\times 2$ 半正定矩阵测度 $P_u$（满足 $P_u^{ii}(\mathbb{R}) \le M = S-1$ 与反射对称 $P_u^{22}(E) = P_{1-u}^{11}(-E)$）。测试矩阵 $\begin{pmatrix} B(ux)+h_u & D_u(x) \\ D_u(x) & B((1-u)x)+k_u \end{pmatrix} \succeq 0$ 导出核心对偶不等式 $m q_0 \le c_z R_* \int_{\mathbb{R}} B$（Lemma 5.1）。
2. **与 [`chirre-hagen-2025-goldbach-short-intervals`](./chirre-hagen-2025-goldbach-short-intervals.md) 精确对比**：Chirre–Hagen 的 $123\log^2 x$ 是**全显式、覆盖一切 $x \ge 2$** 的确定结果（借 Oliveira e Silva $4\cdot 10^{18}$ 衔接）；Paper A 的 $0.82 / 0.64 / 0.60$ 是**存在性渐近 $H \ge H_0$** 候选常数，追求逼近常数极限、正比例与高重数并统一至算术级数。
3. **与本仓工具库衔接**：正定 Fourier 零点方差框架与 `GoldstonMontgomery1987Kit`、`FejerWindowVarianceKit`、`WeightedCovarianceKit` 高度同源，附录 A 的线性筛减法与 [`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md) 及 `SelbergSieveKit` 直接衔接。

## 5. 已知勘误、边界局限与排雷警示

1. **【二元哥猜仍完全开放，中心 $H$ 被严格排除】**：定理要求 $1 \le k < K$，左右开区间 $(H - c L^2, H)$ 与 $(H, H + c L^2)$ 均**不含 $H$ 本身**；Lemma 4.2 依赖整段级数总质量 $o(HKC)$，无法由单个缺失偶数触发。
2. **【公开归档缺少 §5.3 配套证书文件（实测排雷）】**：原文 §5.3 提及用于执行 794,818 / 815,303 次有理半正定行列式检验的 `verify.py`、`windows_bv.csv`（194 节点）与 `windows_shift.csv`（199 节点），但当前 `bmryggdrasil/goldbach-research` 仓库仅归档了 `paper-A.pdf`（未打包上述 CSV 与 `verify.py`）。因此本次独立复核能够完全认证 **Proposition 5.2 手算 $0.82\log^2 H$ 的全部有理链条** 以及 **$\Psi$ 的 $c_z$、$\int B$ 与附录 A 筛上界**，但**未能独立重放 $0.64 / 0.60$ 所依赖的两份节点 CSV 的逐点 PSD 检验**。
3. **【未评审纸笔解析推导与非有效起点】**：本文无任何 Lean 形式化代码；§2 一致显式公式、§4 弱星 Bochner 极限、§6 紧性反证与附录 A 移动剩余类调用均待独立同行评审，且所有 $H_0, c_1, c_2, \delta_0$ 不可计算。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 独立稿核查（`paper-A.pdf` 全文 19 页 + `scope.tex` + `VERIFICATION.md` 逐页审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §5 精确有理验算）
- **核查范围声明**：本次核查逐页审读了 `paper-A.pdf` 完整 19 页（§§1–6 与 Appendix A）及 `VERIFICATION.md` / `scope.tex`，并用纯标准库 Python 精确有理复算了手算版 $0.82$、47 节点 $c_z$、两份 $\int B$、附录 A 指数与筛界以及小范围单侧实证；**因公开仓库未包含 `verify.py` / `windows_bv.csv` / `windows_shift.csv`，未能重放 Proposition 5.3 的 194/199 节点半正定矩阵网格检验，亦未形式化验证纸笔解析推导**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_05_bai_paper_a`，24 组断言全过）**：
  - 47 节点 $\Psi$ 表（§2.1）：精确算出 $c_z = \frac{2570268247}{3037500000} < 0.8462$，$\Psi(1) = -1/2$，$j \ge 17$ 全非正，并在 361 个角度抽查确认三角多项式非负；
  - Proposition 5.2 手算链条：自 $v$ 重建 13 项自相关 $b_0 \dots b_{12}$ 与正文完全一致，$c'_z = 355102/416256 < 0.8531$，手算比值 $< 0.8199 < 0.82$；
  - Proposition 5.3 精确积分与尺度：直接展开 $(1-z)^3(40+b_1 z+b_2 z^2+b_3 z^3)$ 积分，精确重现 `15536/25025`（比值 $< 0.6374 < 0.64$，中央窗 $1.92$）与 `5472/9625`（比值 $< 0.5928 < 0.60$，中央窗 $1.80$）；
  - Appendix A：精确核验 Lichtman 三个指数上界 `0.99992`, `1.99986`, `1.871676875` 及 $s_* = 447/217 \implies (2 - 0.561/2 + (s_*-2)^2/2)/0.49995 < 3.442934 < 3.443$；
  - 单侧实证：对全部偶数 $H \in [100, 10000]$，左右开区间 $(H - 0.64\log^2 H, H)$ 与 $(H, H + 0.64\log^2 H)$（均不含 $H$）皆含哥德巴赫数。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确区分普通 RH 区间、Dirichlet GRH 算术级数与 $\operatorname{rad}(d)\mid H$ 精化条件，开区间排除 $H$ 自身；
  - `log_and_boundary_terms`: `PASS` — 正确处理 $K > L^4$ 分块回退（§6）、端点偏移 $\le 2$ 吸收及中央窗 $3\times$ 缩放；
  - `sign_and_parity`: `PASS` — 左右双符号 $\sigma = \pm 1$ 与奇偶反射对称 $P_u^{22}(E) = P_{1-u}^{11}(-E)$ 一致；
  - `effectiveness_clarity`: `PASS` — 坦承全部起算阈值 $H_0, c_1, c_2, \delta_0$ 为存在性非有效；
  - `circularity_hidden_assumptions`: `PASS` — 明确分离无依赖附录的 Theorem 1.1 与依赖 Lichtman Prop. 5.2 的 Theorem 1.3；
  - `scaling_edge_cases`: `CAVEAT` — 紧性子列论证未给出显式 $H_0$，且算术级数中 $dK \le \delta_0 H$ 的 $\delta_0$ 不可计算；
  - `citation_and_errata`: `CAVEAT` — 未同行评审独立研究稿，且公开归档未附带正文 §5.3 所引用的 `verify.py` 与 `windows_*.csv`；
  - `empirical_or_formal_check`: `CAVEAT` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §5 全部 24 组断言通过（含手算 $0.82$ 与全部显式常数），但两份 CSV 的 PSD 网格无法从现有公开仓库重放且无 Lean 形式化。

## 7. L3 正文与源码获取指引

- 公开归档原文与核验文档：`https://github.com/bmryggdrasil/goldbach-research/blob/main/papers/english/paper-A.pdf` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/VERIFICATION.md` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/scope.tex`
- 本仓 L1 索引与验算脚本：[`bai-2026-goldbach-one-sided-short-grh.json`](../index.d/bai-2026-goldbach-one-sided-short-grh.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`chirre-hagen-2025-goldbach-short-intervals`](./chirre-hagen-2025-goldbach-short-intervals.md) · [`goldston-1992-hl-goldbach`](./goldston-1992-hl-goldbach.md) · [`lichtman-2023-primes-ap-goldbach`](./lichtman-2023-primes-ap-goldbach.md) · [`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原文 PDF，仅保存独立撰写的诚实核查摘要、公开归档指针与独立复算代码。
