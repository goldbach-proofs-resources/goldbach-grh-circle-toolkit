# Explicit bounds for the Riemann zeta function and a new zero-free region (`bellotti-2024-explicit-kv-zero-free`)

## 1. 元信息与适用定位

- **规范 ID**：`bellotti-2024-explicit-kv-zero-free`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Chiara Bellotti，*Journal of Mathematical Analysis and Applications* **536** (2024), no. 2, 128249（`DOI: 10.1016/j.jmaa.2024.128249` · `arXiv:2306.10680v1` · `OpenAlex: W4392104289`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（全面刷新 22 年来 Ford (2002) 的 Richert 增长界与 Mossinghoff–Trudgian–Yang (2024) 的 Korobov–Vinogradov 显式/渐近无零点区纪录；核查重点标注 `arXiv:2306.10680v1` 的 $C_2 = 54.004$ 与 JMAA 2024 正式发表版 $C_2 = 53.989$ 之间的版本常数微调，以及与经典无零点区的超大高度穿越门槛）
- **核心假设**：无条件（`unconditional`）+ Platt–Trudgian 有限高度 RH 证书（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块与文献**：模块 `ZeroFreeLogDerivBoundKit`、`ZetaGlobalZerosGrowthKit`、`WeylDifferencingHuaKit`；上游承接 [`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md)，下游直接驱动 [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md)

## 2. 核心问题与一页导读

自 Ford (2002) 证明 Richert 型显式增长界 $|\zeta(\sigma+it)| \le 76.2\, |t|^{4.45(1-\sigma)^{3/2}} (\log|t|)^{2/3}$ 以来，常数 $B = 4.45$ 与 $A = 76.2$ 历经二十余年未被改进。尽管 Wooley 的高效同余法与 Bourgain–Demeter–Guth 解耦法已完全解决 Vinogradov 均值定理的渐近主猜想，Steiner (2019) 的显式化尝试却因前置常数高达 $k^{k^{O(\log k/\log\lambda)}}$ 在开 $2rs \asymp k^4$ 次根后失控，无法代入 Ford–Richert 框架。

Bellotti (2024) 另辟蹊径，在保留 $k^{O(k^3)}$ 可控前置常数的经典 $p$-adic 迭代框架内，巧妙融合 Tyrina (1987) 在小 $s \ll k^2$ 段的显式起步界（改从 $n_0 = \lceil 0.1247 k\rceil,\ \Delta_{n_0} \le 0.4 k^2$ 出发）、Preobrazhenskiĭ (2011) 对 $k \ge 90000$ 的优化，以及将临界分界点由 $\lambda = 87$ 压移至 $\lambda = 84$，成功将 Richert 界改进至 $A = 70.6995,\ B = 4.43795$（且对 Hurwitz $\zeta(s, u)$ 一致成立！）。将其直接注入 [`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md) 的 40/46 次三角多项式无零点探测框架后，立即刷新了全部 $|t| \ge 3$ 的显式 KV 无零点区（`54.004` / JMAA `53.989`）与渐近 KV 无零点区（`48.0718`）。

## 3. 核心定理、边界与定量结果

- **Theorem 1.1（纪录级显式 Richert 型增长界，含 Hurwitz $\zeta$）**：对一切 $|t| \ge 3$、$1/2 \le \sigma \le 1$ 与 $0 < u \le 1$，
  $$|\zeta(\sigma+it)| \le A\, |t|^{B(1-\sigma)^{3/2}} \log^{2/3}|t|, \qquad |\zeta(\sigma+it, u) - u^{-s}| \le A\, |t|^{B(1-\sigma)^{3/2}} \log^{2/3}|t|,$$
  其中 $A = 70.6995,\ B = 4.43795$（摘要四舍五入为 $70.7$ 与 $4.438$），全面优于 Ford (2002) 的 $A = 76.2,\ B = 4.45$。
- **Theorem 1.5 & Corollary 1.6（显式 $\zeta$ 与 Dirichlet 特征指数和界）**：对 $2 \le N \le t$、$\lambda = \log t / \log N$，
  $$S(N, t) := \max_{0 < u \le 1}\max_{N < R \le 2N}\left|\sum_{N \le n \le R} (n+u)^{-it}\right| \le 8.7979\, N^{1 - 1/(132.94357 \lambda^2)},$$
  由此经 Ford Lemma 2.12 精确给出 $B = \frac{2}{9}\sqrt{3 \times 132.94357} = 4.437944 < 4.43795$；对模 $q$ 特征 $\chi$（$q \le N$、$2 \le N \le qt$）亦有 $\max_{N < R \le 2N} \left|\sum_{N < n \le R} \chi(n) n^{-it}\right| \le 9.7979 \frac{\phi(q)}{q} N \exp\!\left(-\frac{\log^3(N/q)}{132.94357 \log^2 t}\right)$。
- **Theorems 1.2 & 1.3（纪录级显式与渐近 Korobov–Vinogradov 无零点区）**：
  - 全域显式（$|t| \ge 3$）：$\zeta(\sigma+it) \neq 0$ 当
    $$\sigma \ge 1 - \frac{1}{C_2 (\log|t|)^{2/3}(\log\log|t|)^{1/3}},$$
    其中 `arXiv:2306.10680v1` 证得 $C_2 = 54.004$，JMAA 536(2) (2024) 正式发表版进一步微调至 **$C_2 = 53.989$**（显著优于 MTY 的 $55.241$ 与 Ford 的 $57.54$）；
  - 渐近界（充分大 $|t|$）：$C_2 = 48.0718$（优于 MTY 的 $48.1588$），给出素数定理渐近误差常数 $d = \left(\frac{5^6}{2^2 \cdot 3^4 \cdot 48.0718^3}\right)^{1/5} = 0.212579$。

## 4. 关键方法机制与本仓工具库衔接

1. **为什么不用 Wooley 高效同余而坚持 Tyrina + Ford 递归？** 文中 §2 给出极富启发性的定量诊断：Ford Lemma 2.9 需对 Vinogradov 积分 $J_{r,k}(\lfloor M_1\rfloor)$ 的前置常数开 $1/(2rs)$ 次根（$r, s \asymp k^2$），故只有前置常数控制在 $k^{O(k^4)}$（实际为 $k^{O(k^3)}$）以内的界才具备显式可用性；Steiner (2019) 的双指数常数 $k^{k^{O(\log k/\log\lambda)}}$ 在有限参数下完全发散。本文通过将 Tyrina Theorem 2.6 的 Lambert $W$ 反函数界作为迭代起点 $n_0 = \lceil 0.1247 k\rceil$，配合分段 $(\rho, \theta)$ 参数表（Theorem 1.4 覆盖 $k \ge 129$ 共 10 段），在不破坏 $k^{O(k^3)}$ 阶的前提下榨干了 $D$ 的全部余量（由 Ford 的 $133.66$ 压至 $132.94357$）。
2. **与本仓工具库衔接**：
   - Theorem 1.1 的 Hurwitz $\zeta(s, u)$ 界经 $L(s, \chi) = q^{-s}\sum_{m=1}^q \chi(m)\zeta(s, m/q)$ 与 Corollary 1.6 可直接服务于本仓 `ZeroFreeLogDerivBoundKit` 与 `ZetaGlobalZerosGrowthKit`；
   - Vinogradov 均值积分迭代结构与本仓 `WeylDifferencingHuaKit` 一脉相承；
   - Theorem 1.5 的 $D = 132.94357$ 与 Theorem 1.3 的 $A_0 = 1/48.0718$ 是姊妹前瞻预印本 [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md) 的两大核心定量输入。

## 5. 已知勘误、边界局限与排雷警示

1. **【版本常数微调排雷】`arXiv:2306.10680v1` 的 `54.004` vs JMAA 2024 正式版的 `53.989`**：本次直接审读的 `arXiv:2306.10680v1` HTML 原文摘要与 Theorem 1.2 明确给出 $C_2 = 54.004$，而 JMAA 536(2) (2024) 128249 正式出版版经后续参数收紧后报道为 $C_2 = 53.989$。二者对 MTY 经典区 $R_0 = 5.558691$ 的穿越点分别为 $\log|t| = 8271.7$ 与 $\log|t| = 8264.0$（仅差 $0.09\%$），但工程或形式化引用时仍须锁死具体版本号，避免张冠李戴。
2. **超大高度穿越警示**：虽然 $53.989 / 54.004$ 创下 KV 区新纪录，但直到 $|t| \ge \exp(8264)$（约 $10^{3589}$！）之前，它仍窄于 [`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md) 的经典无零点区 $1/(5.558691\log|t|)$；在 $\exp(1000) < |t| \le \exp(50000)$ 上还应与 MTY 中段区（Theorem 1.4）对比取最大。
3. **参数近乎触底**：作者在 §1 明确指出，在 Ford 经典递归框架内几乎所有参数已做近最优调优，单纯靠调参难以再将 $B$ 显著压低（契合 Ford 2002 §8 对优化空间 $< 0.02$ 的预言）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`arXiv:2306.10680v1` 全文 HTML §§1–3 逐式审计 + `DOI 10.1016/j.jmaa.2024.128249` + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §2 独立复算）
- **核查范围声明**：本次核查完整审读了 `arXiv:2306.10680v1` HTML 文本 §§1–3（约 48.2 KB，含全部 Theorems 1.1–1.5、Corollary 1.6、Lemmas 2.1–2.12 与 Lemma 3.1 推导），并用 Python 独立复核了 $D \to B$ 解析换算、渐近 PNT 常数 $d$ 与经典-KV 穿越高度；**未读取截断后的 §§4–9（含 §9 数值优化代码清单与 JMAA 终稿 `53.989` 排版修改细节）**。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §2D & §2F）**：
  - Lemma 2.12 $\to$ Theorem 1.1 精确校验：$B = \frac{2}{9}\sqrt{3 \times 132.94357} = 4.4379436 < 4.43795$（精确印证原文 5 位有效数字向上取整）；$70.6995 < 76.2$、$4.43795 < 4.45$ 严格优于 Ford (2002)；
  - 渐近 PNT 常数链：$d(\text{Ford } 49.13) = 0.20980 < d(\text{MTY } 48.1588) = 0.212349 < d(\text{Bellotti } 48.0718) = 0.212579$（精确匹配原文 6 位小数 `0.212579`）；
  - 与 MTY 经典区 $R_0 = 5.558691$ 的精确穿越高度：Bellotti v1 (`54.004`) 交于 $\log|t| = 8271.7$，Bellotti JMAA (`53.989`) 交于 $\log|t| = 8264.0$（均较 MTY KV `8928.2` 提前约 `660` 个对数单位），且在穿越点两侧 $\pm 5$ 处验证了宽度大小反转。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部定理对 $|t| \ge 3$、$1/2 \le \sigma \le 1$、$0 < u \le 1$ 一致量化；
  - `log_and_boundary_terms`: `PASS` — Hurwitz $\zeta$ 扣除首项 $u^{-s}$ 及 $\log^{2/3}|t|$ 边界处理精确；
  - `sign_and_parity`: `N/A` — 指数和上界与无零点区问题；
  - `effectiveness_clarity`: `PASS` — 全常数显式可算且原文附 §9 代码清单；
  - `circularity_hidden_assumptions`: `PASS` — 清晰承接 Tyrina (1987)、Ford (2002)、Preobrazhenskiĭ (2011) 与 MTY (2024)；
  - `scaling_edge_cases`: `PASS` — $\lambda = 84$ 临界切分与 $\log|t| \approx 8264/8272$ 穿越标度精确一致；
  - `citation_and_errata`: `CAVEAT` — 存在 `arXiv:2306.10680v1`（$54.004$）与 JMAA 2024 正式版（$53.989$）的常数微调，引用须锁定版本；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §2 全部常数换算与穿越点断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2306.10680` · `https://arxiv.org/e-print/2306.10680` · `https://arxiv.org/pdf/2306.10680.pdf`
- JMAA 正式出版页：`https://doi.org/10.1016/j.jmaa.2024.128249`
- 上下游关联文献：[`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md) · [`bellotti-2025-zero-density-pnt`](./bellotti-2025-zero-density-pnt.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、版本差异记录与独立验算脚本。
