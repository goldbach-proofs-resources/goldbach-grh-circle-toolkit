# Estimating $\pi(x)$ and related functions under partial RH assumptions (`buthe-2016-partial-rh-pi`)

## 1. 元信息与适用定位

- **规范 ID**：`buthe-2016-partial-rh-pi`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Jan Büthe，*Mathematics of Computation* **85** (2016), no. 301, 2483–2498（`DOI: 10.1090/mcom/3060` · `arXiv:1410.7015v4` · `OpenAlex: W2167794699`；电子版预发于 2015 年底，印刷期号为 2016 年 9 月）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（有限高度 RH 证书转化为 Schoenfeld 显式素数误差界的标杆桥梁，其 Theorem 2 与 Tables 1–2 经多篇前沿显式 PNT 论文交叉采用；**重要勘误提示**：2016 期刊正式版 Theorem 1 遗漏一项求和项，已于 `arXiv:1410.7015v4` 补正）
- **核心假设**：无条件（`unconditional`）+ 有限高度黎曼猜想计算验证（`finite-rh`）；全常数**显式有效**（`constants_effective: true`）
- **关联本仓模块与文献**：模块 `ExplicitChebyshevMertensKit`、`MontgomeryExplicitFormulaKit`；直接配套 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md)、[`buthe-table1-audit-2026`](./buthe-table1-audit-2026.md)、[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md)、[`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md) 与 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md)

## 2. 核心问题与一页导读

经典 Schoenfeld (1976) 定理（[`schoenfeld-1976-chebyshev-bounds`](./schoenfeld-1976-chebyshev-bounds.md)）在完整黎曼猜想（RH）下给出极紧的显式误差界 $|\psi(x)-x| < \frac{\sqrt{x}}{8\pi}\log^2 x$（$x > 73.2$）与 $|\pi(x)-\operatorname{li}(x)| < \frac{\sqrt{x}}{8\pi}\log x$（$x \ge 2657$），但仅靠有限高度的数值零点验证 $|\operatorname{Im}\rho| \le T$ 时，长期以来缺乏直接将 $T$ 换算为 Schoenfeld 型无条件有效区间的精确桥梁。

Büthe (2016) 借助带光滑窗函数的 Weil 显式公式与紧支集 Logan/Beurling 型滤波核，首次证明：**只要 RH 在高度 $T$ 以下成立且满足简单判据 $4.92\sqrt{x/\log x} \le T$，经典 Schoenfeld 显式界就在该区间内完全无条件成立！** 该结果立即把 Platt (2015) 的 $T = 3.061\times 10^{10}$ 转化为高达 $x \le 1.8965\times 10^{21}$ 的 Schoenfeld 有效区（完整覆盖 $59 < x \le 10^{19}$），并在 Platt–Trudgian (2021)（[`platt-trudgian-2021-rh-3e12`](./platt-trudgian-2021-rh-3e12.md)）将验证高度推进至 $H = 3{,}000{,}175{,}332{,}800$ 后自动升级覆盖至 $x \le 2.1693\times 10^{25}$，成为 [`broadbent-kadiri-lumley-ng-wilk-2021-theta`](./broadbent-kadiri-lumley-ng-wilk-2021-theta.md)、[`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) 与 [`fiori-kadiri-swidinsky-2023-psi`](./fiori-kadiri-swidinsky-2023-psi.md) 衔接中小 $x$ 区间的标准基石。

## 3. 核心定理、边界与定量结果

- **Theorem 2（部分 RH 下的 Schoenfeld 显式界转移，已由 Johnston–Yang 2023 Lemma 2.2 实测升级）**：设黎曼 $\zeta$ 函数在 $|\operatorname{Im}\rho| \le T$ 内的全部非平凡零点均满足 $\operatorname{Re}\rho = 1/2$，则对一切满足 $4.92\sqrt{x/\log x} \le T$ 的实数 $x$，无条件成立：
  1. $|\psi(x) - x| < \frac{\sqrt{x}}{8\pi}\log^2 x$（$59 < x \le x_{\max}(T)$）；
  2. $|\theta(x) - x| < \frac{\sqrt{x}}{8\pi}\log^2 x$（$599 < x \le x_{\max}(T)$）；
  3. $|\pi(x) - \operatorname{li}(x)| < \frac{\sqrt{x}}{8\pi}\log x$（$2657 < x \le x_{\max}(T)$）。
- **临界尺度 $4.92\sqrt{x/\log x} = T$ 的精确数值对照**：
  - 代入 Platt (2015) $T_1 = 3.061\times 10^{10}$：精确解得 $x_{\max}(T_1) = 1.8965\times 10^{21}$（远超 $10^{19}$，其中 $x = 10^{19}$ 仅需 $4.92\sqrt{10^{19}/\log(10^{19})} \approx 2.352\times 10^9$）；
  - 代入 Platt–Trudgian (2021) $T_2 = 3{,}000{,}175{,}332{,}800$：精确解得 $x_{\max}(T_2) = 2.1693\times 10^{25}$，完美印证 [`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) Lemma 2.2 给出的 $2.169\times 10^{25}$。
- **Section 6 与 Tables 1–2（大 $x$ Chebyshev 相对误差界）**：结合显式公式光滑权重（参数 $\alpha, c, \varepsilon$），在超过 Schoenfeld 区间的大 $x$ 上改进了无条件 $|\psi(x)-x|/x \le \varepsilon$ 分段常数表（例如用 $T_2$ 重算 $\alpha=0, c=33.6, \varepsilon=1.12\times 10^{-11}$ 即可得 $x \ge \exp(2000)$ 上 $|\psi(x)-x|/x \le 1.570\times 10^{-12}$，见 Johnston–Yang Lemma 2.3）。

## 4. 关键方法机制与本仓工具库衔接

1. **紧支集光滑滤波核压制高零点尾项**：与经典 Perron 尖锐截断导致的高零点慢衰减不同，本文利用支集窄且 Fourier 变换高度局部化的偶核对 $\psi(x)$ 做双侧挤压（类似于 Logan 核与后续 [`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) 的 $O(x^{1/2+\varepsilon})$ 解析算法），把 $|\operatorname{Im}\rho| > T$ 的全部未知零点贡献压制到临界线零点和之下，从而获得与 $T^2 \log T$ 成正比的 $x_{\max}(T)$。
2. **与本仓工具库衔接**：
   - 在本仓显式素数链中，[`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) 与 [`buthe-table1-audit-2026`](./buthe-table1-audit-2026.md) 负责 $[10^{10}, 1.024\times 10^{19}]$ 的精细常数系数界 $|\psi(t)-t| \le 0.94\sqrt{t}$，而本文 Theorem 2 负责在 $10^{19} < x \le 2.169\times 10^{25}$ 衔接 Schoenfeld $\frac{\sqrt{x}}{8\pi}\log^2 x$ 界，再由 `ExplicitChebyshevMertensKit` 桥接至 $\theta(x)$ 与 Mertens 乘积估计；
   - 显式公式与零点求和机制直接对应本仓 `MontgomeryExplicitFormulaKit`。

## 5. 已知勘误、边界局限与排雷警示

1. **【必看勘误】2016 *Math. Comp.* 正式版 Theorem 1 遗漏一项求和项**：作者在 `arXiv:1410.7015v4`（2022-05-25）备注中明确声明 *"corrected version with a missing summand in Theorem 1 added (explicit bounds in tables 1 and 2 are still valid), corrigendum for journal version in preparation"*。此外，Broadbent–Kadiri–Lumley–Ng–Wilk (2021, Theorem 16) 与 Johnston–Yang (2023, Lemma 2.3 fn. 1) 亦均记录了该勘误并确认当 $\alpha = 0$ 时无差异、Tables 1–2 数值界全部保持有效。**排雷规则**：凡涉及引用 Theorem 1 一般表达式的形式化或解析工作，严禁照抄 2016 期刊印刷版，必须使用 `arXiv:1410.7015v4` 补正版。
2. **左端点 $x = 59$ 处的精确左/右极限锐度**：[`verify_batch_9b.py`](../checks/verify_batch_9b.py) 精确验算显示，在素数 $59$ 的左极限 $x = 59^-$ 处 $\psi(59^-) = \psi(58) = 53.4557$，误差 $|\psi(59^-) - 59| = 5.5443 > 5.0814 = \frac{\sqrt{59}}{8\pi}\log^2 59$（严格违例！）；恰在 $x = 59$ 处加上跳跃 $+\log 59 = 4.0775$ 后，右极限误差降至 $|\psi(59)-59| = 1.4668 < 5.0814$，此后对一切 $x \in (59, 50{,}000]$ 全部左右极限均严格满足。Lean 4 形式化时必须区分右连续 $\psi(x)$（$x \ge 59$）与开区间双侧极限（$x > 59$）。
3. **无条件性依赖外部零点证书**：所有无条件推论的上限 $x_{\max}(T)$ 均直接绑定有限高度 RH 计算验证（Platt 2015 / Platt–Trudgian 2021）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 前沿核查（`DOI 10.1090/mcom/3060` + `arXiv:1410.7015v4` 元数据 + Johnston–Yang 2023 Lemma 2.2/2.3 原文引用交叉核对 + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §1 数值实测）
- **核查范围声明**：本次核查基于 `arXiv:1410.7015v4` 与 OpenAlex (`W2167794699`) 一手书目元数据、[`johnston-yang-2023-explicit-pnt-error`](./johnston-yang-2023-explicit-pnt-error.md) HTML 原文对 Theorem 1 勘误与 Theorem 2 结论的精确复述，并用 Python 独立扫描验证了 $(59, 50{,}000]$ 全素数幂跳点左右极限与 $4.92\sqrt{x/\log x} = T$ 临界根；**未逐页审读 16 页 PDF 全文证明与 Tables 1–2 的底层计算程序**。
- **Python 独立验算摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §1）**：
  - 扫描至 $x = 50{,}000$ 全部跳点的左、右极限：$\psi(x)$ 共 `5,192` 个跳点（$x > 59$，最大比值 `0.9181 < 1`），$\theta(x)$ 共 `5,024` 个素数跳点（$x > 599$，最大比值 `0.9836 < 1`），$\pi(x) - \operatorname{li}(x)$ 共 `4,749` 个素数跳点（$x > 2657$，最大比值 `0.9797 < 1`，同步验算 $\operatorname{Li}(x)$ 口径亦全部 $< 1$）；
  - $x = 59$ 锐度复核：$|\psi(59^-)-59| = 5.5443 > 5.0814$（违例），$|\psi(59)-59| = 1.4668 < 5.0814$（恢复成立）；
  - $4.92\sqrt{x/\log x} = T$ 精确根：$x_{\max}(3.061\times 10^{10}) = 1.8965\times 10^{21} > 10^{19}$；$x_{\max}(3{,}000{,}175{,}332{,}800) = 2.1693\times 10^{25}$（精确验证 $2.169\times 10^{25}$ 下满足、$2.170\times 10^{25}$ 上超出）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Theorem 2 明确给出 $4.92\sqrt{x/\log x} \le T$ 与三个下门槛 $59 / 599 / 2657$；
  - `log_and_boundary_terms`: `PASS` — $x = 59$ 左/右极限边界及 $\operatorname{li}(x)$ 定义实测无歧义；
  - `sign_and_parity`: `PASS` — 绝对值双向界 $|\psi(x)-x|$、$|\theta(x)-x|$、$|\pi(x)-\operatorname{li}(x)|$ 符号一致；
  - `effectiveness_clarity`: `PASS` — 常数 $4.92$、$1/(8\pi)$ 及 Tables 1–2 全部显式有效；
  - `circularity_hidden_assumptions`: `PASS` — 明确分离「部分 RH 高度 $T$」假设与外部计算证书输入；
  - `scaling_edge_cases`: `PASS` — $T \mapsto x_{\max}(T) \asymp T^2 \log T$ 标度与 $10^{19} / 2.169\times 10^{25}$ 精确吻合；
  - `citation_and_errata`: `CAVEAT` — 2016 期刊版 Theorem 1 存在遗漏求和项勘误，必须以 `arXiv:1410.7015v4` 为准；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §1 全部跳点与临界尺度断言通过。

## 7. L3 正文与源码获取指引

- arXiv 订正版主页与 LaTeX 源码（**推荐优先获取 v4**）：`https://arxiv.org/abs/1410.7015` · `https://arxiv.org/e-print/1410.7015` · `https://arxiv.org/pdf/1410.7015.pdf`
- AMS *Mathematics of Computation* 正式出版页：`https://doi.org/10.1090/mcom/3060`
- 关联姊妹篇：[`buthe-2018-analytic-psi-explicit`](./buthe-2018-analytic-psi-explicit.md) · [`buthe-table1-audit-2026`](./buthe-table1-audit-2026.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针、勘误警示与独立验算记录。
