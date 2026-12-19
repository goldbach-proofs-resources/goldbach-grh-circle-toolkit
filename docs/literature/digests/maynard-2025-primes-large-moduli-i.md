# Primes in Arithmetic Progressions to Large Moduli I: Fixed Residue Classes (`maynard-2025-primes-large-moduli-i`)

## 1. 元信息与适用定位

- **规范 ID**：`maynard-2025-primes-large-moduli-i`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：James Maynard，*Memoirs of the American Mathematical Society* **306**(1542) (2025)（`DOI: 10.1090/memo/1542` · `arXiv:2006.06572`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（突破 Bombieri–Vinogradov $x^{1/2}$ 障碍的现代三部曲首篇，正式刊于 *Memoirs AMS* 2025；Python 独立验证有理分布水平阶梯 $1/2 < 11/21 < 4/7 < 3/5$ 与 `B13` 边界；面向二元哥猜须严守固定剩余类 `B13` 屏障、因子条件与非有效常数）
- **核心假设**：无条件（`unconditional`）；常数与起始阈值**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)、[`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)

## 2. 核心问题与一页导读

Bombieri–Vinogradov 定理给出了素数在等差数列中模数直至 $Q = x^{1/2}(\log x)^{-B}$ 的平均等分布，而越过平方根障碍 $x^{1/2}$ 长期以来是解析数论最核心的难题之一。继 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 与张益唐–Polymath8a（限制于光滑模）之后，Maynard 在其 *Memoirs AMS* 三部曲首篇中针对**固定非零剩余类** $a \pmod q$，在无需光滑模假设的前提下把等分布模数推进至 $Q \le x^{11/21 - \varepsilon}$（$\frac{11}{21} \approx 0.523810$，较 $1/2$ 净增 $\frac{1}{42}$）：对含「合适大小因子」的模数 $q \sim Q = x^{1/2+\delta}$，素数渐近式对除至多 $O(\delta Q)$ 个例外模外全部成立。对本仓而言，该文既展示了色散法 + 放大法 + Kuznetsov 迹公式 / Weil–Deligne 指数和的现代极限，也通过对比凸显了二元哥猜中「剩余类 $a = N$ 随模增长」所触发的 [`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) 硬屏障。

## 3. 可复用定理与引理清单

1. **固定剩余类超 $1/2$ 等分布主定理（至 $x^{11/21 - \varepsilon}$）**：对固定非零整数 $a$ 与 $q \sim Q = x^{1/2+\delta} \le x^{11/21 - \varepsilon}$，只要 $q$ 含落于指定区间的因子，素数在 $a \pmod q$ 中的误差在 $q$ 上平均满足任意对数幂节省 $O_A(x(\log x)^{-A})$。
2. **几乎所有模的渐近推论（$O(\delta Q)$ 例外模）**：由此直接推得对 $Q = x^{1/2+\delta} \le x^{11/21 - \varepsilon}$，除至多 $O(\delta Q)$ 个例外模外，$\pi(x; q, a) = (1 + o(1)) \frac{\pi(x)}{\varphi(q)}$ 成立（不再需要像张益唐/Polymath8a 那样把模数限制为光滑数）。
3. **色散—放大—谱/代数几何双通道工具链**：将 BFI Linnik 色散法与新式**放大法（amplification）**及张益唐/Polymath 组合拆分融合，在最终非对角指数和上按变量尺度分流调用 Deshouillers–Iwaniec（Kuznetsov 迹公式，对应 [`BESSEL_KUZNETSOV_DI`](../../research/BESSEL_KUZNETSOV_DI.md)）与 Weil–Deligne 代数几何界。

## 4. 核心证明思路与形式化切入点

1. **为何放大法可去除光滑模限制**：BFI 与张益唐依赖把模 $q = q_1 q_2$ 拆成恰好落入特定比例区间的因子以匹配 Cauchy–Schwarz 后的色散变量；Maynard 在模数只有单个合适区间因子时，借放大器放宽双线性 Type-II 分块与三线性分块的容错窗口，进而与 Kuznetsov 谱大筛（本仓 [`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean)）及跨模色散（本仓 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)）对接。
2. **与本仓超 $1/2$ 文献群的衔接**：本文与姊妹篇 [`maynard-2025-primes-large-moduli-ii`](./maynard-2025-primes-large-moduli-ii.md)（三重良因子化达 $3/5 - \varepsilon$）及 [`pascadi-2025-exponents-distribution-primes-smooth`](./pascadi-2025-exponents-distribution-primes-smooth.md)、[`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md) 构成完整现代谱色散生态。

## 5. 已知勘误、边界局限与排雷警示

- **二元哥德巴赫增长剩余类屏障（`B13-kloosterman-fractions-and-level-gt-half`）**：全文核心机制极度依赖剩余类 $a \ne 0$ **固定**（从而对偶步长不含随 $x$ 线性放大的因子）；在二元哥猜 $N = p + p'$ 或潘承洞区域 $\mathcal{Q}$ 中，剩余类为 $a = N \asymp x$，导致 Kloosterman 分数和相消条件 $\beta + 2\beta' > 1$ 在对称角 $\beta = \beta' = 1/3$ 处恰撞死线 $\beta + 2\beta' = 1$ 而失效。切勿将 $11/21$ 误用于二元哥猜主次弧或筛法余项。
- **例外模集与非有效常数**：结论允许 $O(\delta Q)$ 个例外模且需要模数因子条件；小模主项沿用 Siegel–Walfisz，故隐含常数与起始阈值严格非有效。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 5B 纸笔与数值核查（`DOI 10.1090/memo/1542` + `arXiv:2006.06572` + [`verify_batch_5b.py`](../checks/verify_batch_5b.py) 精确有理指数核验）
- **核查范围声明**：本次核查基于 Crossref 正式出版元数据（`2025-01-24`）与 `arXiv:2006.06572` 摘要核对主定理条件、例外模量词及与 `B13` 屏障的接口，并用 Python 做精确有理指数阶梯核验；**未逐行审计原 *Memoirs* 长文全部双线性/三线性色散估计引理**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格限定于固定非零剩余类 $a$ 且含合适大小因子 / 排除 $O(\delta Q)$ 例外模，对增长剩余类 $a = N$ 不一致；
  - `log_and_boundary_terms`: `PASS` — 任意对数幂节省 $O_A(x(\log x)^{-A})$ 与 $\varepsilon$ 损失量词规范；
  - `sign_and_parity`: `PASS` — 固定剩余类等分布定理本身无奇偶性误用；
  - `effectiveness_clarity`: `CAVEAT` — 依赖 Siegel–Walfisz，常数与起始阈值非有效；
  - `circularity_hidden_assumptions`: `PASS` — 无条件依赖 DI Kuznetsov 谱大筛与 Weil–Deligne，无隐含未证猜想；
  - `scaling_edge_cases`: `CAVEAT` — 面对二元哥猜增长剩余类 $a = N$ 时指数退化（`B13`）；
  - `citation_and_errata`: `PASS` — `DOI 10.1090/memo/1542`（Vol. 306, No. 1542, 2025）与 `arXiv:2006.06572` 核验一致；
  - `empirical_or_formal_check`: `PASS` — Python（[`verify_batch_5b.py`](../checks/verify_batch_5b.py)）以精确有理数 `Fraction` 验证并断言：
    - 分布水平阶梯：$1/2\ (0.500000) < 11/21\ (0.523810) < 4/7\ (0.571429) < 3/5\ (0.600000)$；
    - Maynard I 相对 BV 的精确有理增益：$\frac{11}{21} - \frac{1}{2} = \frac{1}{42}$；
    - `B13` 对称角检验：$\beta = \beta' = 1/3$ 时 $\beta + 2\beta' = 1$（未严格大于 `1`）。

## 7. L3 正文与源码获取指引

- arXiv 官方页面与 LaTeX 源码：`https://arxiv.org/abs/2006.06572` · `https://arxiv.org/e-print/2006.06572`
- 官方出版商页面（*Memoirs AMS* DOI）：`https://doi.org/10.1090/memo/1542`
- 姊妹篇与前驱对照：[`maynard-2025-primes-large-moduli-ii`](./maynard-2025-primes-large-moduli-ii.md) · [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)
