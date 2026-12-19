# The exceptional set of Goldbach numbers within the set of squares (`perelli-pintz-2026-goldbach-squares`)

## 1. 元信息与适用定位

- **规范 ID**：`perelli-pintz-2026-goldbach-squares`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：Alberto Perelli, János Pintz，`arXiv:2610.29470v1`（2026-10-21，预印本，CC BY 4.0）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（全文 HTML 逐式纸笔核查发现三项核心警示：**摘要存在指标 $N$ 与值域 $X$ 混淆的量纲笔误**、**主证明并非经典无条件而显式依赖 OpenAI 2026 Quasi-RH 与 MPR 2026 次弧界**、且**仅 16 天后即被同作者团的 [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md) 从 $19/24$ 全面超越至 $1/2$**）
- **核心假设**：依赖 2026 外部无零半平面 $\operatorname{Re} s > 7/8$（OpenAI family 003 Quasi-RH；GRH 亦蕴含之）及 Maynard–Pandey–Radziwiłł 素数指数和次弧界（`conditional-other`）；常数非有效（`constants_effective: false`）
- **关联障碍与模块**：障碍 `B12-green-tao-and-moments`；模块 [`PolynomialMomentBarrierKit`](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean)、[`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean)、[`QuadraticStructuralDecompKit`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean)、[`BinaryBridgeAndRecentGoldbachKit`](../../../lean/GoldbachCircleToolkit/BinaryBridgeAndRecentGoldbachKit.lean)

## 2. 核心问题与一页导读

即使假定 GRH，Hardy–Littlewood 经典二元哥猜例外集界 $E(X) \ll_\varepsilon X^{1/2+\varepsilon}$ 对稀疏平方序列 $\{2n^2\}$ 仍完全平凡（因 $\le X$ 的 $2n^2$ 恰有 $\lfloor\sqrt{X/2}\rfloor \asymp X^{1/2}$ 个）。Perelli (1996) 曾证明任意对数幂节省 $E_k(N) \ll N(\log N)^{-A}$，Brüdern–Kawada–Wooley (2000/2001) 推进至带未明绝对常数 $c_0 > 0$ 的幂次节省 $N^{1 - c_0/k}$。本文率先在 $k = 2$ 情形给出首个**显式幂次指数** $E_2(N) \ll_\varepsilon N^{19/24 + \varepsilon}$，把主弧显式公式（Pintz 2023，配合无零半平面 $\operatorname{Re} s > 7/8$）与 Maynard–Pandey–Radziwiłł（2026-08）突破 Vinogradov $4/5$ 的 $19/24$ 素数指数和界通过 Hölder 不等式对接起来。

## 3. 核心定理、边界与定量结果

- **Theorem 1（指标变量 $N$ 下的平方序列哥猜例外集上界）**：定义
  $$E_2(N) := \#\left\{n \le N : 2n^2 \neq p_1 + p_2 \text{ for all primes } p_1, p_2\right\},$$
  则对任意 $\varepsilon > 0$，
  $$E_2(N) \ll_\varepsilon N^{19/24 + \varepsilon} \quad (\tfrac{19}{24} \approx 0.791667 < 1).$$
  若改按**数值上界** $X = 2N^2$（即 $2n^2 \le X$）计，则对应上界为 $O_\varepsilon(X^{19/48 + \varepsilon})$（$\frac{19}{48} \approx 0.395833 < \frac{1}{2}$）。
- **核心证明链（§§2–3）**：
  1. **主弧（Theorem A + B $\implies$ Theorem C）**：取 $P_0 \in [P X^{-\varepsilon}, P]$，$P = X^{4/9-\varepsilon}$；引用 OpenAI (2026) Quasi-RH（$\operatorname{Re} s > 7/8$ 无零点）清空 Pintz (2023) 的广义例外零点集 $\mathcal{E}(H, P_0, X)$，得 $R_1(2m^2) = (1+o(1))\mathfrak{S}(2m^2)\cdot 2m^2 > 2m^2 \ge N^2$（$N/\sqrt{2} \le m \le N = \sqrt{X/2}$）。
  2. **次弧与 Hölder 配平（Theorem D + Lemmas E–F $\implies$ eq. 3.10）**：由 MPR (`arXiv:2608.14777v1`) 得 $\sup_{\alpha \in \mathfrak{m}} |S(\alpha)| \le X^{19/24+\varepsilon}$；利用 $\int_0^1 |f(\alpha)|^4\,d\alpha \ll N^2 \log^3 N \asymp X\log^3 X$ 与 Brüdern–Kawada–Wooley 符号权 $K(\alpha) = \sum_{m \le N} \eta(2m^2)e(2m^2\alpha)$，经 Hölder $(2, 4, 4)$ 拆分得
     $$\sum_{m \le N} |R_2(2m^2)| \ll \sup_{\mathfrak{m}}|S|^{1/2} \left(\int_0^1 |S|^2\right)^{3/4} \left(\int_0^1 |f|^4\right)^{1/4} \ll_\varepsilon X^{19/48 + 3/4 + 1/4 + \varepsilon} \asymp X \cdot N^{19/24 + \varepsilon}.$$

## 4. 关键方法机制与本仓工具库衔接

- **为什么会被后续工作大幅压缩？** 本篇使用次弧 $L^\infty$ 上确界 $\sup_{\mathfrak{m}} |S|^{1/2}$ 驱动 Hölder 不等式，指数 $19/24$ 直接受限于单点次弧指数和界；仅 16 天后，同作者团联手 Althöfer 与 Dijia Chen（[`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md)）改用次弧四阶矩 $\int_{\mathfrak{m}} |S_w|^4 \ll X^{5/2} L^{100}$，一举把二次指数从 $19/24$ 压缩至 $1/2$（省去整整 $7/24$）。
- **与本仓工具库衔接**：对应 [`PolynomialMomentBarrierKit`](../../../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean) 的二次例外集背景、[`PolynomialEnergyKit`](../../../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean) 的二次碰撞能量与 [`QuadraticStructuralDecompKit`](../../../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean) 的超越黑盒矩结构分解方向；另见 [`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)。

## 5. 已知勘误、边界局限与排雷警示

1. **【严重摘要尺度笔误】摘要把指标界 $N^{19/24}$ 误写为值域界 $X^{19/24}$**：摘要原文写 *"the set of numbers of type $n = 2m^2$ below $X$ which cannot be written as a sum of two primes has cardinality at most $X^{19/24+o(1)}$"*。按字面理解，$2m^2 \le X$ 总共只有 $\lfloor\sqrt{X/2}\rfloor = O(X^{1/2})$ 个数，而 $19/24 > 1/2$，字面陈述弱于平凡界！核查正文 Theorem 1 与 eq. (1.4)/(3.10)/(3.12) 后证实，作者实际证明的是**指标界** $E_2(N) \ll_\varepsilon N^{19/24+\varepsilon}$（$N = \sqrt{X/2}$），折合值域 $X$ 为 **$X^{19/48+o(1)}$**（$19/48 < 1/2$）。引用时务必以 Theorem 1 为准，严禁照抄摘要的 $X^{19/24}$。
2. **其余轻微排版笔误**：正文 eq. (1.13)、(2.4)、(2.5) 漏印主项因子 $m$（而紧接 (2.4) 的说明与 eq. (3.1) 均正确写出 $\mathfrak{S}(m)m$）；eq. (3.11) 误印 $|R_2(2m)|^2$（应为 $|R_2(2m^2)|$）。
3. **非经典无条件与已被超越**：正文 §2 Theorem B 显式调用未同行评审的 OpenAI Math Release family 003 Quasi-RH（$\operatorname{Re} s > 7/8$，commit `fd4aeeb2ee4f`），Theorem D 调用未评审预印本 Maynard–Pandey–Radziwiłł（`arXiv:2608.14777v1`）；且本结果已被 2026-11-06 的 [`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md) 完全超越（$19/24 \to 1/2$）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（`arXiv:2610.29470v1` HTML 全文逐式审计 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 量纲与实测验算）
- **核查范围声明**：本次核查**完整通读**了 `arXiv:2610.29470v1` 全部 3 节 HTML 正文（约 13.5 KB）及参考文献表，逐式核对了 eq. (1.4)–(3.12) 的尺度与 Hölder 指数，并独立用 Python 校验了量纲与小范围平方数哥猜实测；未独立重证外部引用的 Pintz (2023)、OpenAI family 003 与 MPR (2026)。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 摘要未清晰区分 $X$（值域）与 $N$（指标），正文 Theorem 1 界定清晰；
  - `log_and_boundary_terms`: `CAVEAT` — eq. (1.13)/(2.4)/(2.5) 漏印因子 $m$，eq. (3.11) 误印 $|R_2(2m)|^2$，均属排版笔误但不破坏 eq. (3.10) 核心推导；
  - `sign_and_parity`: `PASS` — 符号函数 $\eta(\ell) \in \{\pm 1\}$ 与 $2m^2$ 偶性处理正确；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数非有效；
  - `circularity_hidden_assumptions`: `CAVEAT` — 显式依赖未同行评审的 OpenAI 2026 Quasi-RH（$\operatorname{Re} s > 7/8$）与 MPR (`arXiv:2608.14777v1`)，不可按经典无条件定理引用；
  - `scaling_edge_cases`: `CAVEAT` — 抓出摘要 $X^{19/24}$ 弱于平凡界 $X^{1/2}$ 的量纲错位；正文指标界 $N^{19/24} \iff X^{19/48}$ 尺度完全成立；
  - `citation_and_errata`: `CAVEAT` — 未评审 v1 预印本，16 天后已被同作者团 `arXiv:2611.09386v1` 超越；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 精确验算 $19/24 > 1/2$、$(19/24)\cdot(1/2) = 19/48 < 1/2$ 及 eq. (3.10) 指数和 $\frac{19}{48} + \frac{3}{4} + \frac{1}{4} = 1 + \frac{19}{48}$，并实测验证全部 $2m^2$（$2 \le m \le 200$，至 $80{,}000$）均为两素数之和（$m = 1 \implies 2m^2 = 2$ 为唯一平凡小边界，其余 **0 例外**）。

## 7. L3 正文与源码获取指引

- arXiv 主页：`https://arxiv.org/abs/2610.29470`（CC BY 4.0，PDF: `https://arxiv.org/pdf/2610.29470.pdf`，HTML: `https://arxiv.org/html/2610.29470v1`）
- 后续超越文献：[`althoefer-chen-perelli-pintz-2026-goldbach-polynomials`](./althoefer-chen-perelli-pintz-2026-goldbach-polynomials.md)（`arXiv:2611.09386v1`）
- **版权红线说明**：CC BY 4.0 开放获取预印本；本仓严格遵守非营利公益学术边界与 MIT/Apache-2.0 兼容原则，绝不镜像原文 PDF/TeX，仅保存官方索引与独立中文纸笔核查摘要。
