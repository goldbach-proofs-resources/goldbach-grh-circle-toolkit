# Some explicit estimates for the error term in the prime number theorem (`johnston-yang-2023-explicit-pnt-error`)

## 1. 元信息与适用定位

- **规范 ID**：`johnston-yang-2023-explicit-pnt-error`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Daniel R. Johnston, Andrew Yang，*Journal of Mathematical Analysis and Applications* **527** (2023), no. 2, 127460（`DOI: 10.1016/j.jmaa.2023.127460` · `arXiv:2204.01980v2` · `OpenAlex: W4378977547`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（整合三段显式无零点区与重算版 KLN 零点密度，首次给出全区间显式 Korobov–Vinogradov 型 PNT 误差界与覆盖至 $X = 10^{10}$ 的经典型 Table 1；纸笔全文 HTML 核查捕获 v2 原文式 (1.9) 漏印 $\operatorname{li}(x)$ 的排印笔误、$x = 23$ 左端点锐度与全局包络在 $\log x < 137.37$ 宽于平凡界的工程注意事项）
- **核心假设**：无条件（`unconditional`）+ Platt–Trudgian 有限高度 RH 证书 $H = 3{,}000{,}175{,}332{,}800$（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块与文献**：模块 `ExplicitChebyshevMertensKit`、`ZetaZeroDensityKit`、`ZeroFreeLogDerivBoundKit`；直接衔接到 [`buthe-2016-partial-rh-pi`](./buthe-2016-partial-rh-pi.md)、[`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md)、[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)、[`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md) 与 [`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md)

## 2. 核心问题与一页导读

在无条件显式素数定理误差估计中，早期 Platt–Trudgian (2021) 仅给出 $x \ge \exp(1000)$ 的经典型显式界 $|\psi(x)-x| \le A x (\log x)^B \exp(-C\sqrt{\log x})$，且缺乏能够衔接极大尺度的全显式 Korobov–Vinogradov 型界。

Johnston 与 Yang (2023) 综合五项改进——(1) Platt–Trudgian (2021) 验证高度 $H = 3{,}000{,}175{,}332{,}800$；(2) Cully-Hugill–Johnston 显式 Riemann–von Mangoldt 截断余项 $\frac{4.3128}{T}\log^{0.6} x$；(3) 用 Patel 修补界 $|\zeta(1/2+it)| \le 0.77 t^{1/6}\log t$ 重算的 [`kadiri-lumley-ng-2018-explicit-zero-density`](./kadiri-lumley-ng-2018-explicit-zero-density.md) 零点密度表；(4) 改进的分段 $K$-切分积分（$K=4,5$，把极限常数 $A'$ 较 Platt–Trudgian 压小约 8 倍）；(5) 分高度拼接三段无零点区 $\nu_1, \nu_2, \nu_3$——一举得到覆盖一切 $x \ge 2$ 的经典型全局界与至 $\log x \ge 10^{10}$ 的 15 行 Table 1，以及覆盖一切 $x \ge 23$ 的显式 Korobov–Vinogradov 型界，顺带把 Ramanujan 素数不等式 $\pi^2(x) < \frac{ex}{\log x}\pi(x/e)$ 的无条件门槛由 $\exp(3915)$ 降至 $\exp(3361)$。

## 3. 核心定理、边界与定量结果

- **Theorem 1.1 & Corollaries 1.2–1.3（经典型全局界与 Table 1）**：对一切 $x \ge 2$，
  $$|\psi(x) - x| \le 9.39\, x (\log x)^{1.515} \exp\!\left(-0.8274\sqrt{\log x}\right),$$
  $$|\theta(x) - x| \le 9.40\, x (\log x)^{1.515} \exp\!\left(-0.8274\sqrt{\log x}\right),$$
  $$|\pi(x) - \operatorname{li}(x)| \le 9.59\, x (\log x)^{0.515} \exp\!\left(-0.8274\sqrt{\log x}\right).$$
  分段表 Table 1 对 $\log x \ge X$ 逐步优化 $(\sigma, K)$ 与无零点区：例如 $X = 3000$ 时 $(A, B, C, \varepsilon_0) = (8.86, 1.514, 0.8288, 3.14\times 10^{-14})$；$X = 10000$ 时 $(6.72, 1.508, 0.8369, 3.27\times 10^{-30})$；切换至中间无零点区 $\nu_2$ 后，$X = 10^{10}$ 时达 $(45.17, 1.501, 1.0903, 3.45\times 10^{-47335})$。
- **Theorem 1.4（显式 Korobov–Vinogradov 型 PNT 界，基于 Ford 2002 $c = 57.54$）**：对一切 $x \ge 23$，
  $$|\psi(x) - x| \le 0.026\, x (\log x)^{1.801} \exp\!\left(-0.1853\,(\log x)^{3/5}(\log\log x)^{-1/5}\right),$$
  $|\theta(x) - x|$ 系数为 $0.027$（同指数），$|\pi(x) - \operatorname{li}(x)|$ 系数为 $0.028$ 且对数指数降为 $0.801$。
- **经典型 vs Korobov–Vinogradov 精确穿越点**：
  - Theorem 1.1 全局行（$C = 0.8274$）与 Theorem 1.4 (1.7) 精确交于 $\log x = 1.397\times 10^9$；
  - Table 1 末行（$X = 10^{10},\ C = 1.0903$）与 Theorem 1.4 (1.7) 精确交于 $\log x = 2.885\times 10^{10}$（与正文 §1.2 所称 $\exp(2.8\cdot 10^{10})$ 完全吻合），故在实用尺度 $\exp(59) \le x \le \exp(2.8\cdot 10^{10})$ 上经典型 Table 1 严格更紧！
- **三段无零点区拼接（Lemmas 2.7, 2.9, 2.10）**：$\nu_1(t) = \frac{1}{5.5666305 \log|t|}$（$3 \le |t| \le \exp(91.2)$），$\nu_2(t) = \frac{1}{3.359\log|t|}(1 - \frac{8.02\log\log|t|}{\log|t|})$（$\exp(91.3) \le |t| \le \exp(54563)$），$\nu_3(t) = \frac{1}{57.54 (\log|t|)^{2/3}(\log\log|t|)^{1/3}}$（$|t| \ge \exp(54563.1)$）。
- **Theorem 1.5（Ramanujan 素数不等式）**：$\pi^2(x) < \frac{ex}{\log x}\pi(x/e)$ 对一切 $x \ge \exp(3361)$ 成立。

## 4. 关键方法机制与本仓工具库衔接

1. **$K$-段 Stieltjes 积分优化**：将 $\operatorname{Re}\rho > \sigma$ 的零点和 $\int_{t_0}^{T} \frac{x^{-\nu_1(t)}}{t}\,dN(\sigma, t)$ 在 $t_k = \exp((1 + k/K)\sqrt{\log x / R_0})$ 上分 $K$ 段（$K=4, 5$）放缩，并利用 $N(\sigma, H) = 0$ 抵消首项 $-x^{-\nu_1(t_0)} N(\sigma, t_0)/t_0$，相比 Platt–Trudgian 的 $K = 1$ 直接把常数 $C_0$ 提升至 $\frac{8\sigma - 2}{3} - \frac{8}{3K}(1-\sigma)$ 且将极限系数 $A'$ 缩小近 8 倍。
2. **对上游缺陷的典范级修复（§1.4 & Lemma 2.6）**：在 arXiv v2 中主动响应 H. Kadiri 与 G. Hiary 反馈，剔除 Hiary (2016) 临界线错误并统一改用 $|\zeta(1/2+it)| \le 0.77 t^{1/6}\log t$ 重算 KLN 表与 Ford Lemma 2.8。
3. **与本仓工具库衔接**：为本仓 `ExplicitChebyshevMertensKit` 提供了超大 $x$（直至超天文尺度 $\exp(2.885\times 10^{10})$ 乃至无穷远）的无条件闭合出口；而在 $x \le \exp(10000)$ 中低段可与 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)（`9.22106, 0.8476836`）及 [`buthe-2016-partial-rh-pi`](./buthe-2016-partial-rh-pi.md)（$x \le 2.169\times 10^{25}$）协同拼接；零点密度与无零点区接口对应 `ZetaZeroDensityKit` 与 `ZeroFreeLogDerivBoundKit`。

## 5. 已知勘误、边界局限与排雷警示

1. **【全文 HTML 抓获排印笔误】`arXiv:2204.01980v2` 式 (1.9) 误印 $|\pi(x) - x|$**：Theorem 1.4 第三行原文印作 `$|\pi(x) - x| \le 0.028 x (\log x)^{0.801} \exp(-0.1853 \log^{3/5} x (\log\log x)^{-1/5})$`——显然漏印了 $\operatorname{li}(x)$（实应为 $|\pi(x) - \operatorname{li}(x)|$，对照上文导言与 Corollary 1.3 式 (1.6) 即可确认）。形式化与引用时切勿照抄 v2 印刷错误。
2. **全局闭式在 $x < 10^{59.66}$ 宽于平凡界，$x = 23$ 左端点严格锐利**：
   - Python 实测显示 Theorem 1.1 全局包络 $9.39 (\log x)^{1.515} \exp(-0.8274\sqrt{\log x})$ 直到 $\log x = 137.37$（$x \approx 10^{59.66}$）才首次跌破 $1$；
   - Theorem 1.4 (1.7) 在左极限 $x = 23^-$ 处误差 $|\psi(23^-)-23| = 3.7343 > 3.2734$（违例），恰在 $x = 23$ 处右极限降至 $0.5988 \le 3.2734$ 并从此在 $(23, 50{,}000]$ 全跳点左右极限零违例，证明 $x \ge 23$ 门槛完全紧致。
3. **中低 $X$ 区间被 FKS (2023) 超越与版本微调**：正如作者 §1.4 坦诚指出的，对 $X \le 10000$，[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md)（*JMAA* 527, 2023）与 [`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md) 常数更紧；而本篇在超大 $X \ge 10^5$ 及显式 Korobov–Vinogradov 界上仍具独特参考价值（同时注意 JMAA 正式版相较 2022-04 的 arXiv v2 可能有微小参数更新）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`arXiv:2204.01980v2` 全文 HTML §§1–5.1 逐式审计 + `DOI 10.1016/j.jmaa.2023.127460` + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3B 独立复算）
- **核查范围声明**：本次核查完整审读了 `arXiv:2204.01980v2` HTML 文本 §§1–5.1（约 48 KB，含全部 Theorems 1.1–1.5、Table 1、Lemmas 2.1–2.10 及 Corollaries 1.2–1.3 证明），并用 Python 独立验证了 $x \le 50{,}000$ 全跳点、$x=23$ 锐度、Table 1 参数式 (3.10)、$\nu_1/\nu_2/\nu_3$ 拼接及经典-KV 穿越点；**未审读 HTML 截断后的 §5.2–§5.3 及 Appendix A–B（Table 2/3）完整附录表**。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3B）**：
  - Table 1 式 (3.10) 验算：$X \in \{\log 2, 3000, 10000\}$ 行全部满足 $|B_{\text{exact}} - B_{\text{tab}}| < 0.001$、$|C_{\text{exact}} - C_{\text{tab}}| < 0.001$ 及包络值 $\le \varepsilon_0$；
  - 跳点扫描（$2 \le x \le 50{,}000$）：Theorem 1.1 全左右极限零违例；Theorem 1.4 在 $x = 23^-$ 违例（$3.7343 > 3.2734$）、$x = 23$ 恢复（$0.5988 \le 3.2734$）、$(23, 50{,}000]$ 全左右极限零违例；
  - 精确穿越点：全局非平凡门槛 $\log x = 137.37$（$x \approx 10^{59.66}$）；KV 超越 Theorem 1.1 全局行于 $\log x = 1.397\times 10^9$，超越 Table 1 末行（$X = 10^{10}$）于 $\log x = 2.885\times 10^{10}$；
  - $\nu_1/\nu_2/\nu_3$ 切换点：精确验证 $\nu_1(91.2) > \nu_2(91.2)$、$\nu_2(91.3) > \nu_1(91.3)$、$\nu_2(54563.0) > \nu_3(54563.0)$、$\nu_3(54563.1) > \nu_2(54563.1)$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 全部定理区间端点与分段门槛清晰量化；
  - `log_and_boundary_terms`: `CAVEAT` — 抓出 v2 式 (1.9) 误印 $|\pi(x)-x|$（实应为 $|\pi(x)-\operatorname{li}(x)|$）；其余边界项与 $x=23$ 锐度严格自洽；
  - `sign_and_parity`: `PASS` — 绝对值误差界与分部求和放缩符号无误；
  - `effectiveness_clarity`: `PASS` — 全部常数与切换阈值完全显式可算；
  - `circularity_hidden_assumptions`: `PASS` — 主动发现并替换 Hiary (2016) 缺陷，上游依赖透明无环；
  - `scaling_edge_cases`: `CAVEAT` — 全局闭式在 $\log x < 137.37$ 宽于平凡界，中小 $x$ 须改用 Büthe / Table 1 / FKS 分段表；
  - `citation_and_errata`: `CAVEAT` — 需核对 JMAA 527 (2023) 正式版与 arXiv v2 间潜在常数微调及式 (1.9) 排印修正；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §3B 全部跳点、式 (3.10) 与穿越点断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/2204.01980` · `https://arxiv.org/e-print/2204.01980` · `https://arxiv.org/pdf/2204.01980.pdf`
- JMAA 正式出版页：`https://doi.org/10.1016/j.jmaa.2023.127460`
- 关联对照文献：[`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) · [`fiori-kadiri-swidinsky-2022-pnt-error`](./fiori-kadiri-swidinsky-2022-pnt-error.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、全文核查记录与可复现 Python 脚本。
