# An explicit log-free zero density estimate for the Riemann zeta-function (`bellotti-2024-log-free-zero-density`)

## 1. 元信息与适用定位

- **规范 ID**：`bellotti-2024-log-free-zero-density`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Chiara Bellotti，`arXiv:2405.12545v2`（2024-05-25；v1 于 2024-05-21 发布）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次建立黎曼 $\zeta$ 函数在贴近 $\operatorname{Re}(s)=1$ 窄带上的全显式**无对数（log-free）**零点密度估计 $N(\sigma, T) \le C T^{B(1-\sigma)}$，较 KLN/JY 节省达 $13.4\%$–$97.4\%$；**实测排雷**：本次逐式精读原文 HTML §§1–3.1 发现 3 处排版笔误——含式 (3.10) 非保守方向 $(u+w)^4$ 误印，且明确区分了分段 Table 2 与全局一致常数 $C = 1.62\cdot 10^{11}$ 的截然不同适用区间）
- **核心假设**：无条件（`unconditional`）+ Platt–Trudgian 有限高度 RH 证书 $H_{\mathrm{RH}} = 3\cdot 10^{12}$（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `ZetaZeroDensityKit`、`ZetaGlobalZerosGrowthKit`、`ZeroFreeLogDerivBoundKit`、`LargeValuesRankinSieveKit`；紧密对照 [`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md)、[`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md)、[`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) 与同作者 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)、[`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md)

## 2. 核心问题与一页导读

经典零点密度估计通常形如 $N(\sigma, T) \ll T^{B_1(1-\sigma)} (\log T)^D$（如 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) 中 $B_1 = 8/3,\ D = 5 - 2\sigma$）。然而当 $\sigma$ 极其贴近经典无零点区边界 $\sigma = 1 - \frac{\lambda}{\log T}$ 时，带对数因子的界仍会给出随 $T$ 发散的 $e^{\lambda B_1} (\log T)^D$，而**无对数（log-free）零点密度估计** $N(\sigma, T) \le C T^{B(1-\sigma)}$（$D = 0$，源起 Linnik 1944 与 [`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md)）却能在该边界上给出**与 $T$ 无关的绝对常数界** $C e^{\lambda B}$！

虽然 Thorner–Zaman (2024) 曾对一般 Dirichlet $L$-函数给出显式无对数密度界，但退化至 $\zeta(s)$ 时指数过大，难以直接压过 KLN/JY 的强显式界。Bellotti (2024, `arXiv:2405.12545v2`) 借鉴 Pintz (2019) 与 Graham (1978) 的双参数 Barban–Vehov 筛权结构，结合 Platt–Trudgian (2021) 有限 RH 验证与最新无零点区梯队，首次在 $\sigma \in [\alpha_0, 1]$（$0.985 \le \alpha_0 \le 0.9927$）与 $3\cdot 10^{12} < T \le \exp(6.7\cdot 10^{12})$ 上给出了全面超越 KLN/JY 的全显式无对数零点密度界。

## 3. 核心定理、边界与定量结果

以下全部定理与常数均直接提取并核对自 `arXiv:2405.12545v2` HTML 原文：

- **Theorem 1.1（分段显式无对数零点密度界与全局一致特化）**：
  - 对附录 A Table 2 所列全部子区间 $T \in (T_0, T_1] \subset (3\cdot 10^{12}, \exp(6.7\cdot 10^{12})]$ 与 $\sigma \in [\alpha_0, 1]$（$\alpha_0 \in [0.985, 0.9927]$），
    $$N(\sigma, T) \le C(\alpha_0, T_0, T_1)\, T^{B(\alpha_0, T_0, T_1)(1-\sigma)}.$$
    随着 $T$ 区间上移，$C$ 增大而 $B$ 显著下降：当 $T_0 > \exp(500)$ 时 $B < 8/3$（指数本身即优于 KLN）；当 $T \ge \exp(1000)$ 时 **$B < 2$**（在贴近 $1$ 的窄带上超越密度猜想指数！）。
  - **全域一致显式界（Theorem 1.1 推论）**：对一切 $3\cdot 10^{12} < T \le \exp(6.7\cdot 10^{12})$ 及 $\sigma \in [0.9927, 1]$，统一成立
    $$N(\sigma, T) \le 1.62 \cdot 10^{11} \cdot T^{1.448(1-\sigma)} \qquad \bigl(B = 1.448,\ C = 1.62 \cdot 10^{11}\bigr).$$
- **Table 1（分段 Table 2 相对 Johnston–Yang 修正版 KLN 式 (1.6) 的实测缩减幅度）**：
  - $\sigma = 0.9930$：$T = 10^{13}$ 降 **$13.4\%$**，$T = e^{46.2}$ 降 **$58.4\%$**，$T = e^{90}$ 降 **$86.0\%$**，$T = e^{170.2}$ 降 **$97.4\%$**；
  - $\sigma = 0.9900$：$T = e^{46.2}$ 降 **$4.1\%$**，$T = e^{90}$ 降 **$72.6\%$**，$T = e^{170.2}$ 降 **$96.2\%$**；
  - $\sigma = 0.9850$：$T = e^{90}$ 降 **$16.2\%$**。
- **内置四段最新显式无零点区梯队（§2.1 式 (2.1)–(2.4)）**：
  1. $3\cdot 10^{12} < |T| \le e^{46.2}$：MTY24 经典区 $1/(5.558691 \log|T|)$；
  2. $e^{46.2} < |T| \le e^{170.2}$：HPY24 + Ford22 中段区 $\nu_2(|T|)$；
  3. $e^{170.2} < |T| \le e^{481958}$：Yang24 显式 Littlewood 区 $\frac{\log\log|T|}{21.233\log|T|}$；
  4. $|T| > e^{481958}$：Bellotti 2024 JMAA 显式 KV 区 $\frac{1}{53.989 \log^{2/3}|T|(\log\log|T|)^{1/3}}$（[`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)）。

## 4. 关键方法机制与本仓工具库衔接

1. **双参数 Barban–Vehov 筛权 + Graham 双线性上界 + Halász–Montgomery**：
   - 构造两套 Barban–Vehov 权 $\psi_d$（在 $[1, U, V]$ 分段线性对数衰减）与 $\theta_d$（在 $[1, W]$ 衰减），令 $\Psi(n) = \sum_{d \mid n}\psi_d$、$\Theta(n) = \sum_{d\mid n}\theta_d$，并设零点探测器 $S(X) = \sum_{n=1}^\infty \Psi(n)\Theta(n) n^{-\rho}(e^{-n/X} - e^{-n\mathscr{L}^2/U})$（Lemma 3.4）；
   - 通过 Graham (1978) 的 $\Lambda_i(d) = \mu(d)\log(z_i/d)$ 分解配合 Ramaré (2015, 2019) 与 Ramaré–Zuniga-Alterman (2024) 的显式 Möbius/$\mu^2/\varphi$ 均值界（Lemmas 2.8–3.3），严格控制 $\sum_{n \le N} \Psi^2(n) \le d_3 N/\log T$ 与 $\sum \Psi^2(n)/n$，从而消去多余对数幂；
   - 结合局部小正方形内的零点计数 $\tilde{n}(\alpha) = b_1(1-\alpha)\log T + b_2$（Lemma 2.4）与 Halász–Montgomery 对偶不等式（Theorem 2.12）完成全显式无对数计数。
2. **与本仓工具库衔接**：
   - 在本仓 `ZetaZeroDensityKit`、`ZetaGlobalZerosGrowthKit` 与 `ZeroFreeLogDerivBoundKit` 的三层零点密度拼图中，本书填补了 $\sigma \in [0.985, 1]$ 且 $3\cdot 10^{12} < T \le \exp(6.7\cdot 10^{12})$ 的极高位空缺——中低位 $\sigma \in [0.5, 0.875]$ 由 [`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) 主导，中高位 $\sigma \in [0.875, 0.985]$ 由修正版 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) 承接，而 $T > \exp(6.7\cdot 10^{12})$ 超大高度则交棒给 [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md) 的 $T^{B(1-\sigma)^{3/2}}$ 型估计；
   - Halász–Montgomery 内积大值框架与 `LargeValuesRankinSieveKit` 直接同源。

## 5. 已知勘误、边界局限与排雷警示

1. **【本次精读发现的三处原文排版笔误（`arXiv:2405.12545v2` HTML）】**：
   - **笔误 A（Theorem 2.12 第二条 Halász–Montgomery 不等式漏平方）**：原文将 Ivić A.40 误印为 $\sum_{r\le R}|(\xi, \varphi_r)| \le \|\xi\|^2 \max_r \sum_s |(\varphi_r, \varphi_s)|$，左端漏写了平方（正确形式为 $\sum_{r \le R}|(\xi, \varphi_r)|^2$）；
   - **笔误 B（Corollary 2.3 常数数字倒置，属保守无害）**：Lemma 2.2 给出常数 `4.7098`，Corollary 2.3 中倒置印成 `4.7908`（因 $4.7908 > 4.7098$ 且 $4.7908/2 = 2.3954 < 2.4$，不破坏后续推论安全性）；
   - **笔误 C（式 (3.10) 非保守方向笔误——高优先警示！）**：在代入 $V W = T^{v+w}$ 计算 $\log^4(VW) = (v+w)^4 (\log T)^4$ 时，式 (3.10) 误将 $(v+w)^4$ 印成了 **$(u+w)^4$**！由于式 (3.8) 明确限定 $0 < u < v$，$(u+w)^4 < (v+w)^4$ 偏向**不安全方向**；若工程复现或形式化附录 A 数值表，务必核对作者 GitHub 脚本确认计算代码中实际使用的是 $(v+w)^4$。
2. **【切勿混淆全局一致常数与分段 Table 2】**：全局一致界 $C = 1.62\cdot 10^{11},\ B = 1.448$ 的前置常数极大！如 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5 实证，在 $\sigma = 0.993$ 处，全局一致界在 $T = 10^{20}$ 与 $T = 10^{50}$ 均仍远逊于 KLN（需到 $\log T > 535.7$ 才反超 KLN）；Table 1 中 $T \in [10^{13}, e^{170.2}]$ 的 $13.4\%$–$97.4\%$ 巨大优势完全依赖附录 A Table 2 的分段 $(B, C)$ 常数。
3. **【上界截断 $T \le \exp(6.7\cdot 10^{12})$】**：证明在 $\gamma \le 0.447 \log T$ 时直接调用 Platt–Trudgian 有限 RH 验证 $N(\sigma, \gamma) = 0$（核验 $0.447 \times 6.7\cdot 10^{12} = 2.9949\cdot 10^{12} < 3\cdot 10^{12}$），因此 Theorem 1.1 **严格止步于 $T = \exp(6.7\cdot 10^{12})$**，超出此高度须切换至 Bellotti (2023, `2311.05136`) / [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md)。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 前沿核查（`arXiv:2405.12545v2` 全文 HTML §§1–3.1 逐式审计 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5 独立复算）
- **核查范围声明**：本次核查逐字审读了 `arXiv:2405.12545v2` HTML 原文 §§1–3.1（约 47.7 KB，含 Theorem 1.1、Table 1、式 (1.1)–(1.8)、Lemmas 2.1–3.4 及式 (3.10) 推导）并捕获上述 3 处原文排版笔误，并用纯标准库 Python 复核了上限截断、指数大小关系及与 KLN/CS 的精确穿越点；**未读取截断后的 §4 主证明收尾、附录 A Table 2–6 完整数值表及外部 GitHub 代码仓库**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5A & §5C）**：
  - 截断阈值精确核验：$0.447 \times 6.7\cdot 10^{12} = 2.9949\cdot 10^{12} < 3\cdot 10^{12} < 0.447 \times 6.72\cdot 10^{12}$；
  - 笔误 B 保守性核验：$4.7098 < 4.7908$ 且 $2 \times (4.7908/4) = 2.3954 < 2.4$；
  - 全局一致界 vs KLN ($C_1=10$) 穿越点（$\sigma = 0.993$）：确认 $B = 1.448 < 2 < 8/3$，在 $T = 10^{20}, 10^{50}$ 处全局 $C = 1.62\cdot 10^{11}$ 仍劣于 KLN，精确穿越点位于 $\log T^* = 535.7$，而在 $T = e^{5000}$ 处全局一致界同时大幅碾压 KLN 与 Chourasiya–Simonič 显式 Ingham 界。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确限定 $3\cdot 10^{12} < T \le \exp(6.7\cdot 10^{12})$ 与 $\sigma \in [\alpha_0, 1]$；
  - `log_and_boundary_terms`: `PASS` — 彻底消去 $(\log T)^D$ 因子，边界 $\sigma \to 1$ 处退化为常数界；
  - `sign_and_parity`: `N/A` — 零点密度计数上界；
  - `effectiveness_clarity`: `PASS` — 全部常数显式给出并附计算脚本；
  - `circularity_hidden_assumptions`: `PASS` — Platt–Trudgian 有限 RH 与四段无零点区依赖透明无循环；
  - `scaling_edge_cases`: `CAVEAT` — 存在 $T \le \exp(6.7\cdot 10^{12})$ 上限截断且全局一致界 $C = 1.62\cdot 10^{11}$ 在中等 $T$ 远弱于分段 Table 2；
  - `citation_and_errata`: `CAVEAT` — 未评审 v2 预印本，已捕获 Theorem 2.12、Corollary 2.3 与式 (3.10) 三处排版笔误（尤其式 (3.10) 非保守方向需复核代码）；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §5 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2405.12545` · `https://arxiv.org/e-print/2405.12545` · `https://arxiv.org/pdf/2405.12545.pdf`
- 上下游关联文献：[`gallagher-1970-large-sieve-density`](./gallagher-1970-large-sieve-density.md) · [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) · [`chourasiya-simonic-2025-explicit-ingham`](./chourasiya-simonic-2025-explicit-ingham.md) · [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、笔误排雷记录与独立验算脚本。
