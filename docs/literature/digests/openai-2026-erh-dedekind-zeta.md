# The extended Riemann hypothesis for Dedekind zeta functions (`openai-2026-erh-dedekind-zeta`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-erh-dedekind-zeta`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026)（Family 384 / `384-1`，December 11, 2026 版，2026-12-12 发布，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，145 页，LaTeX 源码 11,823 行）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（高风险未同行评审 AI 原始预印本 `HIGH_RISK_PREPRINT_OR_AI`；虽附 631 文件 Lean `v4.34.1` 目录与两组 Comparator 挑战且顶层声明非空洞，但 PR #8 明示未运行 Lean/Comparator、`formalization.yaml` 为 `unchecked`、`enable_nanoda: false`，且本次核查未本地编译）
- **核心假设**：主定理宣称无条件（`unconditional`），但预印本逻辑强依赖同批次及 2026-11-24 未审伴生预印本（标 `conditional-other`）；附录短区间 Chebotarev 界常数非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B10-even-odd-character-covariance`、`B11-beyond-grh-zero-conjectures` · `GRH_EXPLICIT_BOUNDS`、`build_grh_stub`、`TwistedPrimeSumGRH`、`MajorArcGRH`、`DirichletLRightHalfPlaneKit`、`ZetaCriticalLineHadamardKit`、`MontgomeryExplicitFormulaKit`

## 2. 核心问题与一页导读

本预印本是 OpenAI 于 2026 年 12 月 12 日在 `openai/math` 中发布的旗舰数论手稿（145 页），宣称对**任意代数数域 $K$** 证明 Dedekind zeta 函数 $\zeta_K(s)$ 的**推广黎曼猜想（ERH）**，并将 $K = \mathbb{Q}$ 的黎曼猜想（RH）、有限阶 Hecke $L$-函数零点临界线定位与 Artin $L$-函数临界带非临界线正则非零性作为推论导出。

与此前已经由 6 个独立内核检验器复验的 Alpöge–Claude 证明（见 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）存在**范式级根本差异**：
- **Alpöge–Claude 路线**（[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）：通过惰性素数加权和在四次幂 $j^4$ 处的单侧采样、二次大筛法与**迭代 theta 提升（iterated theta lifts）**导出单侧算术界矛盾；
- **OpenAI 384-1 路线**（本文）：以 **Stepanov–Bombieri 有限域曲线有理点计数多重性方法**为蓝本，以**算术张量几何**（[`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md)）与**全位张量乘积公式**（[`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md)）构造特征零与有限域 $\mathbb{F}_q$ 上的几何张量泛函 $H, J$，利用假想非临界线零点诱导的持久化素数过剩迫使「单输出增益」$e(T) \le o(1)$，而同时通过辅助基-$q$ 位数构造出同一张量族满足 $e(T) \ge \frac{\Delta \log q}{100} A - o(A)$（$A = \lfloor\sqrt{\log m}\rfloor \to \infty$），形成矛盾。

必须强调的是：本文尚属未经同行评审的原始 AI 预印本，其 Lean 形式化亦未经独立内核复验，现阶段工程与理论引用应以已通过 6 检验器独立复验的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 为准，并将本文作为独立替代证明机制与 ERH/Hecke/Artin 推广接口的重点跟踪档案。

## 3. 核心定理、边界与定量结果

1. **Theorem 1.1（`r:main`，ERH）**：对任意代数数域 $K$，$\zeta_K(s)$ 在临界带 $0 < \operatorname{Re} s < 1$ 内的全部零点均位于临界线 $\operatorname{Re} s = 1/2$ 上。特例 $K = \mathbb{Q}$ 给出 RH。
2. **Corollary 1.2（`r:divisors`，Hecke 与 Artin $L$-函数）**：在 $0 < \operatorname{Re} s < 1$ 内，任意数域上有限阶 Hecke $L$-函数的全部零点、以及任意 Artin $L$-函数的全部零点与极点均位于 $\operatorname{Re} s = 1/2$。
   - **明确边界**：正文 §1 明确声明 *"Our argument does not exclude poles on the critical line"*（Brauer 诱导可能带负指数，仅排除非临界线处的极点，**未解决 Artin 全纯性猜想**）。
3. **Appendix A, Corollary A.1（`cor:short`，一致短区间 Chebotarev 素数计数）**：设 $L/F$ 为有限 Galois 扩张，群为 $G$，共轭类 $C$ 密度 $\delta_C = |C|/|G|$，$n_L = [L:\mathbb{Q}]$，$D_L = |\operatorname{disc} L|$，$H_L = \log(2 D_L)$。对任意 $w \in C_c^\infty((0, 1))$ 与 $0 < \eta \le 1$，光滑加权计数误差为 $O_w(\sqrt{x}(H_L + n_L \log(1/\eta)))$；当 $0 < h \le x$ 且 $h \ge c \sqrt{x}(H_L + n_L \log(x/h))$ 时，区间 $(x, x+h)$ 内 Frobenius 落于 $C$ 的一次素理想数满足 $\gg \delta_C h / \log(2x)$（当 $h = x$ 时要求 $x \ge c^2 H_L^2$，与 Lagarias–Odlyzko 条件阈值同阶）。
4. **关键中间机制定量式**：
   - **Vandermonde–Fermat 整除界（eq. `r:vandermonde-bound`）**：对 $[0, H]$ 中 $M+1$ 个互异整数的 Vandermonde 行列式 $n = \prod_{i<j}(y_j - y_i)$，有 $\sum_{p \le M} \sum_{j=1}^M \lfloor j/p \rfloor \log p \le \log |n| \le \binom{M+1}{2} \log H$。
   - **Bombieri–Stepanov 曲线模型（eq. `r:curvebound`）**：在 $\mathbb{F}_Q$（$Q = r^2$，$r > (g+1)^2$）上取 $a = r-1, b = r+2g$，在 $U \otimes L_b$ 上比较 $\Phi, \Psi$ 得 $\#\mathcal{C}(\mathbb{F}_Q) \le Q + (2g+1)r$（比 Hasse–Weil $Q + 1 + 2gr$ 宽 $r-1$）。
   - **持久化素数加权和与高度竞争（eq. `r:rh-sum` / `r:sketch-excess`）**：令 $S(X, s; E) = \sum_{sp/X \in E} \frac{p-1}{p^2} \log p$，$m \asymp X^{1/2-\delta}$，$\xi = \delta/1000$，$A = \lfloor \sqrt{\log m} \rfloor$；假想偏离零点给出 $m S(X, s; E) \ge m \log q + m^\xi > (m + A) \log q = \log H$，与最终下界 $\frac{\Delta \log q}{100} A - o(A) \le e(T) \le o(1)$（§`r:final-proof`）矛盾。
5. **Lean 4.34.1 顶层声明核查（静态源码审查，未本地编译）**：
   - `OAI.NumberTheory.ExtendedRiemannHypothesis.Main` 导出 `dedekindZeta_criticalLine`（显式构造整函数 $g$ 满足 `g 1 ≠ 0` 且在 $\operatorname{Re} s > 1$ 上 $g(s) = (s-1)\zeta_K(s)$，确认 `IsDedekindZeta` **非空洞**）、`riemannHypothesis`、`exists_heckeLFunction`、`exists_artinLFunction`；
   - `OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures` 将 `exists_artinLFunction` 特化到分圆域 `CyclotomicField q ℚ` 证得**本原** Dirichlet 特征的 `GRH.generalized_riemann_hypothesis`，并用解析延拓唯一性证得 `ERH.extended_riemann_hypothesis`。

## 4. 关键方法机制与本仓工具库衔接

1. **显式逻辑依赖链**：
   - 直接调用 [`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md)（`Section A1, Theorem A.1(1)–(3)` 的全位张量乘积公式，以及 `Sections B7–B8`）；
   - 直接调用 [`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md)（`§§1.1, 3.1` 张量限制、`Theorem A.1` 阿贝尔码高斯切口公式与 `(A.3)` 复制增量界、`Appendix B, Theorem B.1` 加权外幂及 `Section 16.1`）；
   - 同时引用 OpenAI 2026-11-24 未审预印本 *Euclidean geometry in the asymptotic spectrum of tensors*（`Theorem 5.3` 等）与 *The matrix multiplication exponent is nine fourths*。
2. **核心数学类比（Stepanov → ERH）**：以 $z^p \equiv z \pmod p$ 对应曲线局部消没 $v(P)^Q = v(P)$，以辅助素数 $q$ 处 $b^m \equiv b \pmod q$ 的 Frobenius 影子引入高次幂多重性，再借平面放置的几何张量泛函 $H, J$ 与角方向分离机制防止单个因子垄断水平动量。
3. **与本仓工具库的衔接与界限**：
   - 本仓 `GRH_EXPLICIT_BOUNDS`、`build_grh_stub`、`TwistedPrimeSumGRH`、`MajorArcGRH`、`DirichletLRightHalfPlaneKit`、`ZetaCriticalLineHadamardKit` 与 `MontgomeryExplicitFormulaKit` 均已在 Lean `v4.36.0` 下与 `lsernau/grh-lean`（6 内核已验）接口对齐；
   - **切勿直接混用**：本仓工具链为 Lean `v4.36.0`，而 `openai/math` 锁定 Lean `v4.34.1` 且未独立跑通 Comparator；本条目仅作 ERH/Chebotarev 短区间定理与替代证明路线的文献追踪。

## 5. 已知勘误、边界局限与排雷警示

- **未经同行评审与未运行验证的强警示**：本预印本为 2026-12-12 发布的原始 AI 生成手稿；仓库 PR #8 明确标注 *"Lean and Comparator were not run while preparing this PR"*；`lean/formalization.yaml` 第 2309 行标注 `review: status: unchecked`；两份 Comparator 配置（`ExtendedRiemannHypothesis.json` 与 `HeckeArtin.json`）均设置 `"enable_nanoda": false`。在独立社区完成完整 Lean/nanoda 复验前，**严禁将本预印本及其 Lean 代码当作已获独立机器认证的定理源直接接入本仓构建**。
- **Artin 极点与 GRH 覆盖范围差异**：Corollary 1.2 与 `exists_artinLFunction` 仅保证 `RegularOffCriticalLine`（临界带内非临界线无零点与极点），**不排除 Artin $L$-函数在 $\operatorname{Re} s = 1/2$ 处的极点**；另外 `FormalConjectures.lean` 的 `generalized_riemann_hypothesis` 仅陈述本原特征（`hχ : χ.IsPrimitive`），而 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 显式覆盖全部本原与非本原 Dirichlet 特征。
- **不突破二元哥德巴赫猜想核心屏障**：即便完整 ERH 与全模 GRH 均成立，二元哥德巴赫猜想的次弧单对数缺口（`B09-grh-pointwise-single-log-gap`）、单点奇偶特征协方差屏障（`B10-even-odd-character-covariance`）及超越 GRH 的零点对关联/间距假设（`B11-beyond-grh-zero-conjectures`）依然纹丝不动。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Batch 7A 审计（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 原生 LaTeX + 6 份 Lean/JSON 顶层文件静态审计 + [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py) 独立验算）
- **核查范围声明**：本次核查阅读了 `384-1` 预印本 `README.md`、完整导论与证明纲要（§§1–2）、终证（§`r:final-proof`）、附录 A（`cor:short`）及参考文献，并逐行静态审查了 `ComparatorChallenges/{ExtendedRiemannHypothesis,HeckeArtin}.{lean,json}` 与 `OAI/NumberTheory/ExtendedRiemannHypothesis/{Main,FormalConjectures}.lean`（所在目录经 Git Trees API 核实含 631 个 `.lean` 文件，代码搜索 `sorry_hits=0`）；同时以纯标准库 Python 对核心算术不等式、素数权和与二次域 Dedekind zeta 分解做了独立验算。**本次核查未逐页审计 145 页手稿的中间张量压强章节，亦未在本机编译 631 份 Lean `v4.34.1` 源码或运行 Comparator**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — ERH 主定理量化清晰，但 `FormalConjectures.lean` 中 GRH 仅限本原特征，且 Artin 推论明确不排除临界线极点；
  - `log_and_boundary_terms`: `PASS` — 全文统一自然对数，$\log H = (m+A)\log q$ 与 $d_p = (p-1)/p^2$ 边界项及短区间 $\log(2D_L)$ 规范一致；
  - `sign_and_parity`: `N/A` — $L$-函数零点定位与张量泛函比较，非筛法奇偶性估计；
  - `effectiveness_clarity`: `CAVEAT` — 主定理为定性零点定位；附录 `cor:short` 对判别式与次数给出一致依赖，但绝对常数 $c > 0$ 未显式给出；
  - `circularity_hidden_assumptions`: `CAVEAT` — 静态检查 `Main.lean`/`FormalConjectures.lean` 非空洞且 Comparator 仅允许标准三公理，但未实际运行内核复验，且手稿逻辑依赖多篇未审同源预印本（`382-1`、`382-2` 及 2026-11-24 系列）；
  - `scaling_edge_cases`: `PASS` — $K = \mathbb{Q}$、分圆域本原特征、$s = 1$ 极点去除（`(s - 1) * dedekindZeta K s`）及平凡零点分类边界处理完整；
  - `citation_and_errata`: `CAVEAT` — 原始未审 AI 预印本，PR #8 明示未运行 Lean 与 Comparator，`formalization.yaml` 标为 `unchecked`，`enable_nanoda: false`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 Lean `v4.34.1`；Python 脚本（[`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)）独立验证并断言：
    - Vandermonde–Fermat 整除界（`r:vandermonde-bound`）：在 $M \in \{10, 20, 30\}$ 的连续与稀疏互异整数集上共 44 项素数检查均满足精确 $v_p(n) \ge \sum_{j=1}^M \lfloor j/p \rfloor$ 与双侧对数界；
    - 素数加权和 $S(X, 1; (1, q])$：对 $q \in \{2, 3, 5, 7\}$ 在 $X = 10^5$ 处与 $\log q$ 最大相对偏差仅 `0.284%`；并精确确定 $\log H < m\log q + m^\xi$（$\xi = \delta/1000$）在 $(\delta=0.1, q=5)$ 处的穿越阈值 $u_* = \log m_* \approx 59{,}748.3$；
    - Bombieri–Stepanov 曲线恒等式（`r:curvebound`）：对 $g \in \{0, 1, 2, 3, 5\}$ 验证 $ar + b = Q + 2g$、核维数下界 $r - (g+1)^2 > 0$ 及相对 Hasse–Weil 差值 $r - 1$；
    - 二次域 Dedekind zeta 分解 $\zeta_{\mathbb{Q}(i)}(s) = \zeta(s)L(s, \chi_{-4})$ 与 $\zeta_{\mathbb{Q}(\sqrt{-3})}(s) = \zeta(s)L(s, \chi_{-3})$ 在 $s \in \{3, 3+2i, 2.5-1.5i\}$ 处理想范数 Dirichlet 级数、素理想分裂 Euler 乘积与因子乘积三者最大误差 `8.20e-08 < 1e-6`。

## 7. L3 正文与源码获取指引

- 锁定提交预印本目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026`
- 原生 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex`
- Lean `v4.34.1` 源码目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis`
- 关联知识库条目：[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) · [`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md) · [`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md) · 独立验算脚本 [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)
- 版权与合规说明：Apache-2.0 开源仓库；本仓仅存索引、审慎摘要与独立 Python 验算脚本，绝不镜像第三方 PDF/TeX/`.lean` 源码。
