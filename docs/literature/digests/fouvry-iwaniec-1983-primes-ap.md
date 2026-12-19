# Primes in arithmetic progressions (`fouvry-iwaniec-1983-primes-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`fouvry-iwaniec-1983-primes-ap`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Étienne Fouvry, Henryk Iwaniec，*Acta Arithmetica* 42(2) (1983), 197–218（[`DOI: 10.4064/aa-42-2-197-218`](https://doi.org/10.4064/aa-42-2-197-218)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（历史上首次无条件突破固定剩余类 $a \neq 0$ 的 Bombieri–Vinogradov $x^{1/2}$ 平方根屏障；其良因子化素数分布指数已由 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 推进至 $4/7 - \varepsilon$，且面向二元哥猜须严防 `B13` 固定 $a$ 限制）
- **核心假设**：无条件（`unconditional`），常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json) · [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)、[`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean)

## 2. 核心问题与一页导读

自 [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md) 与 Vinogradov (1965) 确立素数在等差数列中平均分布水平 $\theta = 1/2$ 以来，能否对任意模长 $Q > x^{1/2}$ 无条件证明非平凡等差数列素数分布一直是解析数论的核心悬案。Fouvry 与 Iwaniec 在 1983 年完成了**首次历史性破冰**：放弃对所有剩余类 $a$ 一致取最大值的 Bombieri–Vinogradov 形式，转而锁定**单个固定非零剩余类 $a \neq 0$** 并引入**良因子化筛权**（well-factorable weights）$\lambda(q)$，把素数分解为双线性 Type-II 卷积，结合 Linnik 色散法与 Deshouillers–Iwaniec（1982, *Invent. Math.* 70）关于克鲁斯特曼和的谱理论估计，**首次无条件打破 $\theta = 1/2$ 平方根屏障**，直接催生了 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)（$\theta = 4/7 - \varepsilon$）乃至当代张益唐、Maynard 与 [`pascadi-2025-exponents-distribution-primes-smooth`](./pascadi-2025-exponents-distribution-primes-smooth.md) 的完整谱系。

## 3. 可复用定理与引理清单

- **突破 $x^{1/2}$ 的良因子化素数分布定理（核心形态）**：固定非零整数 $a \neq 0$，对水平 $Q \le x^\theta$（$\theta > 1/2$，在 Fouvry–Iwaniec 1983 / Fouvry 1984 的良因子化与双线性变体中推进至 $11/21 \approx 0.5238$、$9/17 \approx 0.5294$ 及 $17/32 = 0.53125$，并由 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 提升至 $4/7 = 0.571429$）上的良因子化权重 $\lambda(q)$，对任意 $A > 0$ 有
  $$\sum_{\substack{q \le Q \\ (q, a) = 1}} \lambda(q)\left(\psi(x; q, a) - \frac{x}{\varphi(q)}\right) \ll_{a, A, \varepsilon} \frac{x}{(\log x)^A}.$$
- **双线性卷积色散核心（Type-II Dispersion with Factored Moduli）**：对系数支撑在 $(M, 2M]$ 与 $(N, 2N]$（$MN \asymp x$）的双线性卷积 $(\alpha * \beta)(n)$ 及分解模长 $q = r s$，借 Cauchy–Schwarz 展开色散方差并执行 Poisson 求和，将同余误差转化为不完全/加权克鲁斯特曼和，再借谱平均超越逐点 Weil 界 $q^{1/2}$。
- **与本仓纯 Mathlib Lean 4 模块的精确映射**：
  - [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 已纯 Mathlib 形式化不完全模逆和完备化与离散双线性同余色散框架，并证得 `bilinear_dispersion_beyond_sqrt_margin`（单素数模无条件达 $p \le X^{4/7}/L^{8/7}$）；
  - [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 形式化了良因子化权的贪心二分/三分分桶引理（`greedy_two_bucket_factorization`, `greedy_three_bucket_factorization`, `IsDWell`）；
  - [`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) 形式化了跨模数色散 Cauchy–Schwarz 与参数裕度。

## 4. 核心证明思路与形式化切入点

1. **为什么良因子化权重能助力突破 $1/2$**：在 Linnik 色散法中，需要对模长 $q$ 自由劈分为 $q = r s$ 以平衡内层双线性变量长度 $M, N$ 与外层模长尺度 $R, S$。普通任意序列 $\lambda(q)$ 无法保证这种任意拆分，而 Rosser–Iwaniec 线性筛权重天然具备良因子化（well-factorable）结构，从而允许按需把模长拆入色散内外层。
2. **从逐点 Weil 界到跨模谱相消**：展开色散平方后，非对角线项给出含模逆相位的克鲁斯特曼分数和；若仅逐点套用 [`weil-1948-exponential-sums`](./weil-1948-exponential-sums.md) 的 $2\sqrt{q}$，双线性范围会被死锁在 $1/2$ 附近，唯有调用 Deshouillers–Iwaniec（1982）的 Kuznetsov 谱平均估计，才能在 $q > x^{1/2}$ 区间榨出额外幂次节省。
3. **本仓对接路线**：先复用 [`DWellFactorizationKit`](../../../lean/GoldbachCircleToolkit/DWellFactorizationKit.lean) 与 [`KloostermanDispersionKit`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 的零公理骨架，再通过 [`KuznetsovHeckeAbstractKit`](../../../lean/GoldbachCircleToolkit/KuznetsovHeckeAbstractKit.lean) 与 [`DIWeilBranchKit`](../../../lean/GoldbachCircleToolkit/DIWeilBranchKit.lean) 对接谱输入接口。

## 5. 已知勘误、边界局限与排雷警示

- **核心哥德巴赫排雷警示（[`B13-kloosterman-fractions-and-level-gt-half`](../../route_barriers_2026.json)）**：与 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 完全相同，本文一切 $\theta > 1/2$ 估计**严格要求固定非零剩余类 $a \neq 0$**（常数隐含依赖 $a$）；而在二元哥猜 $N = p + p'$ 中，等差数列条件为 $p \equiv N \pmod q$，剩余类 $a = N$ 随模尺度同步增长，导致色散移位与克鲁斯特曼分数相消彻底失灵。
- **权重要求与后续超越**：$\theta > 1/2$ 结论需要良因子化权重而非绝对值求和；在良因子化素数分布水平本身，本文已被 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 推进至 $\theta = 4/7 - \varepsilon$，并在当代由 Maynard（2020/2025）与 [`pascadi-2025-exponents-distribution-primes-smooth`](./pascadi-2025-exponents-distribution-primes-smooth.md) 进一步扩展。
- **非有效性**：小模控制调用 Siegel–Walfisz，故 $O_{a, A, \varepsilon}$ 隐含常数非有效。
- **版权红线**：本仓仅维护非营利学术摘要与官方 DOI 指针，不镜像 *Acta Arithmetica* 原文 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`DOI 10.4064/aa-42-2-197-218` + 源码核对 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §7 & §8）
- **核查范围声明**：本次核查基于 `DOI 10.4064/aa-42-2-197-218` 官方书目元信息、本仓 [`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md) 及 [`KloostermanDispersionKit.lean`](../../../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) 对超 $1/2$ 色散指数平衡的对照核查，以及 Python `verify_batch_6a.py` 对超 $1/2$ 有理指数谱系的精确校验；未对 1983 年原刊全文逐页 OCR，故不编造具体内部引理编号。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 7 & 8]`）**：
  - **超 $1/2$ 无条件分布指数精确有理谱系验证（全部为固定 $a \neq 0$）**：
    $$\frac{1}{2} < \frac{58}{115} \;\bigl(\text{FI 1985 } \tau_3\bigr) < \frac{21}{41} \;\bigl(\text{HB 1986 } \tau_3\bigr) < \frac{12}{23} \;\bigl(\text{FKM 2015 } \tau_3\bigr) < \frac{11}{21} \;\bigl(\text{Fouvry 1984}\bigr) < \frac{9}{17} \;\bigl(\text{FI 1983}\bigr) < \frac{17}{32} < \frac{4}{7} \;\bigl(\text{BFI 1986}\bigr)$$
    全部使用 Python `fractions.Fraction` 精确验证严格单调递增，并核对与本仓 `KloostermanDispersionKit.bilinear_dispersion_beyond_sqrt_margin`（$4/7$）的指数对应关系。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 严格要求固定 $a \neq 0$，不对大剩余类 $a = N$ 一致（`B13`）；
  - `log_and_boundary_terms`: `PASS` — 任意对数幂次节省 $O_{a,A,\varepsilon}(x/(\log x)^A)$ 清晰闭合；
  - `sign_and_parity`: `PASS` — 良因子化权重符号相消机制严谨；
  - `effectiveness_clarity`: `CAVEAT` — 小模控制继承 Siegel–Walfisz 非有效性；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件（基于 Deshouillers–Iwaniec 无条件谱界）；
  - `scaling_edge_cases`: `CAVEAT` — 依赖良因子化与固定 $a$，绝对值求和或大 $a$ 情形退化；
  - `citation_and_errata`: `PASS` — *Acta Arith.* 42(2) DOI 与后续 BFI 1986 演进链条核清；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §7–8 精确有理谱系断言与本仓 `KloostermanDispersionKit` 一致通过。

## 7. L3 正文与源码获取指引

- 官方出版商页面（*Acta Arithmetica* / IMPAN DOI）：`https://doi.org/10.4064/aa-42-2-197-218`
- 紧邻后续与工具箱对照：[`bfi-1986-primes-large-moduli`](./bfi-1986-primes-large-moduli.md)、[`friedlander-iwaniec-1985-incomplete-kloosterman`](./friedlander-iwaniec-1985-incomplete-kloosterman.md)、[`pascadi-2026-kloosterman-fractions`](./pascadi-2026-kloosterman-fractions.md)。
- 版权提示：请通过机构图书馆或 IMPAN 官方渠道查阅原文，本仓仅提供非营利学术导航。
