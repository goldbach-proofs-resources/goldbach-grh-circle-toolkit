# Primes in Arithmetic Progressions to Large Moduli II: Well-Factorable Estimates (`maynard-2025-primes-large-moduli-ii`)

## 1. 元信息与适用定位

- **规范 ID**：`maynard-2025-primes-large-moduli-ii`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：James Maynard，*Memoirs of the American Mathematical Society* **306**(1543) (2025)（`DOI: 10.1090/memo/1543` · `arXiv:2006.07088`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（将 BFI 1986 保持 34 年的良因子化分布水平 $4/7 - \varepsilon$ 推进至 $3/5 - \varepsilon$ 的前沿里程碑论文；Python 独立核验精确有理增益 $3/5 - 4/7 = 1/35$；下游引用须严核「三重良因子化」严格强于经典良因子化、固定剩余类 `B13` 及奇偶屏障 `B04`）
- **核心假设**：无条件（`unconditional`）；常数与起始阈值**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B04-eh-parity-shrink`](../../route_barriers_2026.json)、[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)

## 2. 核心问题与一页导读

在筛法应用（尤其是线性筛、陈氏定理、Titchmarsh 除数问题与 Brun–Titchmarsh 不等式）中，真正决定余项分布水平的并非单个模数上的误差，而是带**良因子化筛权** $\lambda(q)$ 的加权和 $\sum_{q \le Q} \lambda(q) (\psi(x; q, a) - x/\varphi(q))$。1986 年 Bombieri–Friedlander–Iwaniec（[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)）对 Iwaniec 良因子化筛权首次把分布水平推进至 $\theta = 4/7 - \varepsilon \approx 0.571429$，这一纪录保持了整整 34 年。Maynard 在三部曲第二篇中将其大幅推进至 **$\theta = 3/5 - \varepsilon = 0.600 - \varepsilon$**（相对 BFI 净增 $+\frac{1}{35}$，相对 Bombieri–Vinogradov 净增 $+\frac{1}{10}$）。其关键技术精细处在于权重类收紧为**三重良因子化（triply well-factorable）**——比经典二分解良因子化略严格，但仍足以为现代线性筛与移位素数筛法（如 Lichtman 2023/2025 `arXiv:2309.08522`）提供全新的 $3/5$ 分布水平引擎。

## 3. 可复用定理与引理清单

1. **三重良因子化权重的 $3/5 - \varepsilon$ 分布水平定理**：对任意固定非零剩余类 $a$ 与任意支集在 $q \le Q = x^{3/5 - \varepsilon}$ 上的**三重良因子化**权函数 $\lambda(q)$（即对任意满足 $R S T = Q$ 的正参数组均可写成三个有界序列的 Dirichlet 卷积 $\alpha * \beta * \gamma$，分别支于 $R, S, T$），有
   $$\sum_{\substack{q \le Q \\ (q, a)=1}} \lambda(q) \left(\psi(x; q, a) - \frac{x}{\varphi(q)}\right) \ll_A \frac{x}{(\log x)^A}.$$
2. **与线性筛权重的对接结构**：证明源自 Iwaniec 线性筛的组合权经适度重排/分解可归约为三重良因子化权，从而把线性筛在固定剩余类上的无条件分布水平由 $4/7$ 提升至 $3/5$。
3. **三线性色散与谱估计架构**：延续 [`maynard-2025-primes-large-moduli-i`](./maynard-2025-primes-large-moduli-i.md) 的放大法与 BFI 色散框架，把多变量 Kloosterman 和接入 Deshouillers–Iwaniec 谱理论（[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)）。

## 4. 核心证明思路与形式化切入点

1. **「三重良因子化」vs 经典「良因子化」的精确区分**：
   - Iwaniec (1980) 与 BFI (1986) 的经典良因子化（对应本仓 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 的二分解基础）要求对任意 $Q = R S$ 可分解为 $\alpha * \beta$；
   - Maynard II 的 $3/5 - \varepsilon$ 要求对任意 $Q = R S T$ 均可做**三因子卷积分解** $\alpha * \beta * \gamma$。在将 $3/5$ 接入陈氏双筛或更复杂组合筛时，**绝不可不加证明地假设任意经典良因子化权都自动属于三重良因子化类**（这正是 Lichtman 等后续工作需要专门校验线性筛权三重良因子化性质的原因）。
2. **与本仓模块映射**：本仓 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)、[`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 与 [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 承载了良因子化拆解与 Kloosterman/Weil 色散骨架。

## 5. 已知勘误、边界局限与排雷警示

- **奇偶屏障纹丝不动（`B04-eh-parity-shrink`）**：将分布水平由 $4/7$ 推进至 $3/5$ 虽显著改善了 Brun–Titchmarsh、陈氏常数与素数大间隙相关常数，但线性筛跨越奇偶性要求 $\theta > 1$（即便 $\theta = 1$ 的完整 Elliott–Halberstam 亦在 `B04` 处恰好 1:1 打平），故 $3/5$ 无法单独突破二元哥猜或孪生素数。
- **固定剩余类限制（`B13-kloosterman-fractions-and-level-gt-half`）**：$3/5 - \varepsilon$ 同样严格绑定于固定非零剩余类 $a$；面对二元哥猜中随模增长的 $a = N$ 时色散步骤退化，不能直接套用。
- **非有效常数**：与 Part I 相同，依赖 Siegel–Walfisz 导致隐含常数非有效。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 纸笔与数值核查（`DOI 10.1090/memo/1543` + `arXiv:2006.07088` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 精确有理指数核验）
- **核查范围声明**：本次核查基于 Crossref 正式出版元数据（`2025-01-24`）与 `arXiv:2006.07088` 摘要核对三重良因子化权边界、与 BFI (1986) 的接口差异及 `B04`/`B13` 限制，并用 Python 做精确有理指数阶梯核验；**未逐行审计原 *Memoirs* 长文全部色散/谱估计引理**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格要求三重良因子化筛权与固定非零剩余类 $a$，不可无条件放宽至任意符号序列或增长剩余类 $a = N$；
  - `log_and_boundary_terms`: `PASS` — 任意对数幂节省与 $\varepsilon$ 边界清晰；
  - `sign_and_parity`: `PASS` — 明确处于奇偶屏障（`B04`）以内；
  - `effectiveness_clarity`: `CAVEAT` — 小模沿用 Siegel–Walfisz，常数与起始阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件证明，无隐含猜想；
  - `scaling_edge_cases`: `CAVEAT` — 二元哥猜增长剩余类 $a = N$ 超出定理适用域（`B13`）；
  - `citation_and_errata`: `PASS` — `DOI 10.1090/memo/1543`（Vol. 306, No. 1543, 2025）与 `arXiv:2006.07088` 核验一致；
  - `empirical_or_formal_check`: `PASS` — Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）以精确有理数 `Fraction` 验证并断言：
    - 分布水平阶梯：$1/2\ (0.500000) < 11/21\ (0.523810) < 4/7\ (0.571429) < 3/5\ (0.600000)$；
    - Maynard II 精确有理增益：相对 BFI 为 $\frac{3}{5} - \frac{4}{7} = \frac{1}{35}$，相对 BV 为 $\frac{3}{5} - \frac{1}{2} = \frac{1}{10}$。

## 7. L3 正文与源码获取指引

- arXiv 官方页面与 LaTeX 源码：`https://arxiv.org/abs/2006.07088` · `https://arxiv.org/e-print/2006.07088`
- 官方出版商页面（*Memoirs AMS* DOI）：`https://doi.org/10.1090/memo/1543`
- 关联条目：[`maynard-2025-primes-large-moduli-i`](./maynard-2025-primes-large-moduli-i.md) · [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)
