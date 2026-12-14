# Sur la distribution des zéros de la fonction $\zeta(s)$ et ses conséquences arithmétiques (`hadamard-1896-zeros-zeta-pnt`)

## 1. 元信息与适用定位

- **规范 ID**：`hadamard-1896-zeros-zeta-pnt`（L1 索引：[`hadamard-1896-zeros-zeta-pnt.json`](../index.d/hadamard-1896-zeros-zeta-pnt.json)）
- **轨道 / 类型**：`classic` / `journal_paper`（1896 年法文公版奠基经典）
- **作者与出处**：Jacques Hadamard，*Bulletin de la Société Mathématique de France* 24 (1896), 199–220（`DOI: 10.24033/bsmf.545` · `OpenAlex: W1546795849`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（素数定理首次严格证明的奠基丰碑，完整打通「Hadamard 乘积 + $\operatorname{Re}(s)=1$ 边界三角非零性 $\to \pi(x) \sim x/\log x$」主干；须注意 1896 原文只给**定性**非零 $\zeta(1+it) \neq 0$ 而未给定量无零点区域宽带与显式余项，定量版本须衔接 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md)）
- **核心假设**：无条件（`unconditional`）；定性渐近定理，无显式误差常数（`constants_effective: false`）
- **关联本仓障碍与模块**：无直接障碍阻塞 · `ZetaHadamardClosureKit`、`ZetaMultiplicityHadamardKit`、`ZeroFreeLogDerivBoundKit`

## 2. 核心问题与一页导读

自 Riemann 在 1859 年的八页神作（[`riemann-1859-primzahlen`](./riemann-1859-primzahlen.md)）中提出整函数 $\xi(s)$ 的乘积分解与显式公式纲领以来，证明素数定理 $\pi(x) \sim x/\log x$ 的最后一道也是最核心的障碍始终卡在两件事上：（1）严格证明 $\xi(s)$ 的 1 阶整函数乘积展开；（2）证明黎曼 $\zeta(s)$ 在临界带右边界 $\operatorname{Re}(s) = 1$ 上没有任何零点（即 $\zeta(1 + it) \neq 0$ 对一切实数 $t \neq 0$ 成立）。

Jacques Hadamard 在 1893 年先建立了一般有限阶整函数的 Hadamard 因子分解定理，彻底补齐了 Riemann 的第一个缺口；三年后的 1896 年，他在 *Bull. Soc. Math. France* 第 24 卷发表本文（同年 Charles-Jean de la Vallée Poussin 独立给出平行证明），借欧拉乘积在 $\sigma \to 1^+$ 处的相位相消机制首次攻克 $\zeta(1+it) \neq 0$，一举终结了困扰数论界百年的素数定理猜想，并同时将边界非零性推广到 Dirichlet $L$-函数 $L(1+it, \chi) \neq 0$，奠定了全部现代复解析数论的根基。

## 3. 核心定理、边界与定量结果

- **$\operatorname{Re}(s) = 1$ 边界无零点定理**：对一切实数 $t \neq 0$，恒有 $\zeta(1 + it) \neq 0$（以及对任意模 $q$ 的 Dirichlet 特征 $\chi$ 恒有 $L(1 + it, \chi) \neq 0$）。
- **素数定理（PNT）**：在无条件情形下，当 $x \to \infty$ 时成立
  $$\pi(x) \sim \frac{x}{\log x}, \qquad \psi(x) = \sum_{n \le x} \Lambda(n) \sim x,$$
  以及对应的等差数列素数定理 $\psi(x; q, a) \sim x / \varphi(q)$（$(a, q) = 1$）。
- **与 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) 的定量分界**：
  - **Hadamard (1896)**：仅证明直线 $\operatorname{Re}(s) = 1$ 无零点，因而仅得定性渐近 $\psi(x) = x + o(x)$，不提供无零点带宽度或误差阶；
  - **Mertens (1898) + de la Vallée Poussin (1899)**：将 Hadamard 的 $\sigma+it$ 与 $\sigma+2it$ 相位矛盾浓缩为极简非负三角多项式
    $$3 + 4\cos\theta + \cos(2\theta) = 2(1 + \cos\theta)^2 \ge 0,$$
    导出定量无零点区域 $\sigma \ge 1 - \frac{1}{R\log|t|}$ 与经典素数定理误差 $O(x \exp(-a\sqrt{\log x}))$。

## 4. 关键方法机制与本仓工具库衔接

1. **Hadamard 乘积与 $3\text{-}4\text{-}1$ 相位反证法**：
   - 在 $\sigma > 1$ 上，对数导数级数 $-\frac{\zeta'}{\zeta}(s) = \sum_{n=1}^{\infty} \Lambda(n) n^{-s}$ 绝对收敛。利用非负三角恒等式 $3 + 4\cos(t\log n) + \cos(2t\log n) = 2(1 + \cos(t\log n))^2 \ge 0$，立得对一切 $\sigma > 1, t \in \mathbb{R}$：
     $$\operatorname{Re}\!\left(-3\frac{\zeta'}{\zeta}(\sigma) - 4\frac{\zeta'}{\zeta}(\sigma + it) - \frac{\zeta'}{\zeta}(\sigma + 2it)\right) = \sum_{n=1}^{\infty} \frac{\Lambda(n)}{n^\sigma}\bigl(3 + 4\cos(t\log n) + \cos(2t\log n)\bigr) \ge 0,$$
     其等价乘法形式为 $|\zeta(\sigma)|^3 |\zeta(\sigma + it)|^4 |\zeta(\sigma + 2it)| \ge 1$。
   - 若 $\zeta(1 + it_0) = 0$（$t_0 \neq 0$，重数 $m \ge 1$），则当 $\sigma \to 1^+$ 时，$-\frac{\zeta'}{\zeta}(\sigma) \sim \frac{1}{\sigma - 1}$，而 $-\operatorname{Re}\frac{\zeta'}{\zeta}(\sigma + it_0) \sim -\frac{m}{\sigma - 1}$，至于 $\sigma + 2it_0$ 处 $\zeta$ 全纯故贡献 $\le O(1)$；三项加权和按 $\frac{3 - 4m}{\sigma - 1} \le -\frac{1}{\sigma - 1} \to -\infty$，与非负性直接矛盾！
   - 直观算术机理在于：若 $\zeta(1+it_0)=0$，则素数相位 $p^{-it_0}$ 必须在平均意义下强聚集在 $-1$ 附近（$\cos(t_0\log p) \approx -1$），但这将迫使二倍频 $p^{-2it_0} = (p^{-it_0})^2 \approx +1$，从而在 $1 + 2it_0$ 处制造出不可能存在的极点！
2. **与本仓 Lean 4 工具库的直接对应**：
   - `ZetaHadamardClosureKit` 与 `ZetaMultiplicityHadamardKit` 直接形式化了 Hadamard 乘积局部展开与零点重数控制的核心骨架；
   - `ZeroFreeLogDerivBoundKit` 承载了由 $-\zeta'/\zeta$ 正性组合过渡到无零点区域估计的解析接口，与 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) 和 [`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md) 构成完整传承链。

## 5. 已知勘误、边界局限与排雷警示

- **定性结果不可替代定量余项**：1896 原文只确立 $\zeta(1+it) \neq 0$ 与 $\pi(x) \sim x/\log x$，不能直接提供 $O(x\exp(-c\sqrt{\log x}))$ 误差或显式 Chebyshev 界；凡需显式/有效误差界时，必须转向 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md)、[`rosser-schoenfeld-1962-prime-formulas`](./rosser-schoenfeld-1962-prime-formulas.md)、[`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md) 或 [`bellotti-2024-explicit-kv-zero-free`](./bellotti-2024-explicit-kv-zero-free.md)。
- **历史细节辨析**：$3+4\cos\theta+\cos 2\theta = 2(1+\cos\theta)^2 \ge 0$ 这一标准教科书精简式由 Mertens (1898) 提炼；Hadamard 1896 原文采用的是更原始但同源的 $\operatorname{Re}\log\zeta$ 余弦对比论证。
- **Crossref 书目卷号勘误**：Crossref 官方记录（`10.24033/bsmf.545`）将卷号字段误截断为 `"2"`，实际原刊卷号为 **24**（1896 年，199–220 页），引用时请务必写 `Bull. Soc. Math. France 24 (1896), 199–220`。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11A 经典支柱独立核查（`DOI: 10.24033/bsmf.545` · `OpenAlex: W1546795849` + 与 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) 交叉核对 + [`verify_batch_11a.py`](../checks/verify_batch_11a.py) §1 独立断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 实时核验书目元数据（`W1546795849`，被引 491 次，并检出 Crossref 卷号截断伪影）、与 Titchmarsh / Davenport 及 [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) 历史谱系的交叉校对，以及纯标准库 Python 对 $3\text{-}4\text{-}1$ 三角正性、截断 Dirichlet 级数 $-\zeta'/\zeta$ 与欧拉乘积收敛的独立数值复算；未对 1896 年法文原刊 PDF 进行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_11a.py`](../checks/verify_batch_11a.py) `[PASS 1]`）**：
  - **三角正性恒等式全网格校验**：在 $720$ 个等距角 $\theta = 2\pi k / 720$ 上精确验证 $3 + 4\cos\theta + \cos(2\theta) = 2(1 + \cos\theta)^2 \ge 0$（误差 `< 1e-13`），且唯一零点精确位于 $\theta = \pi$（$k = 360$）；
  - **截断对数导数级数 $3\text{-}4\text{-}1$ 非负性校验**：在 $N = 10{,}000$ 截断的 $-\frac{\zeta'}{\zeta}(s) = \sum_{n \le N} \Lambda(n) n^{-s}$ 上，遍历 $\sigma \in \{1.1, 1.3, 1.5\}$ 与 $t \in \{0.5, 5.0, 14.134725, 21.022040, 30.0\}$（含前两个非平凡零点高度 $\gamma_1, \gamma_2$）共 15 组参数，验证 $\operatorname{Re}(-3\frac{\zeta'}{\zeta}(\sigma) - 4\frac{\zeta'}{\zeta}(\sigma+it) - \frac{\zeta'}{\zeta}(\sigma+2it))$ 与逐项三角和恒等（最大误差 `2.0e-14`）且严格为正（最小值 `2.2145 > 0`）；
  - **乘法欧拉乘积不等式与收敛性**：在 $P = 2{,}000$ 截断欧拉乘积上，全部 15 组 $(\sigma, t)$ 均满足 $|\zeta_P(\sigma)|^3 |\zeta_P(\sigma+it)|^4 |\zeta_P(\sigma+2it)| \ge 1$（最小值 `2.4017`）；在 $P = 10{,}000$ 上验证 $\sigma = 1.5, 2.0, 3.0$ 处欧拉乘积与 Dirichlet 级数高度一致，其中 $\zeta_P(2)$ 与精确值 $\pi^2/6$ 误差仅 `1.61e-05`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $\zeta(1+it) \neq 0$ 对一切实数 $t \neq 0$ 无例外成立；
  - `log_and_boundary_terms`: `PASS` — $\sigma \to 1^+$ 极点系数 $3 - 4m \le -1$ 符号与边界极限严谨无误；
  - `sign_and_parity`: `PASS` — $3 + 4\cos\theta + \cos 2\theta = 2(1+\cos\theta)^2 \ge 0$ 符号恒正；
  - `effectiveness_clarity`: `CAVEAT` — 1896 原文仅证明定性非零与渐近 PNT，无显式误差常数（定量界见 `dlvp-1899-zeta-zero-free`）；
  - `circularity_hidden_assumptions`: `PASS` — 纯无条件复解析证明，无循环假设；
  - `scaling_edge_cases`: `PASS` — $\sigma > 1$ 绝对收敛与 $\sigma \to 1^+$ 过渡无边界遗漏；
  - `citation_and_errata`: `CAVEAT` — 需警惕 Crossref 卷号截断为 `"2"`（实为卷 24）及 3-4-1 精简式归属 Mertens (1898) 的历史辨析；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_11a.py` `[PASS 1]` 全部断言通过。

## 7. L3 正文与源码获取指引

- 官方 DOI（SMF / Numdam）：`https://doi.org/10.24033/bsmf.545`
- OpenAlex 书目记录：`https://openalex.org/W1546795849`
- 关联经典谱系：[`riemann-1859-primzahlen`](./riemann-1859-primzahlen.md) · [`dlvp-1899-zeta-zero-free`](./dlvp-1899-zeta-zero-free.md) · [`mossinghoff-trudgian-yang-2024-zero-free`](./mossinghoff-trudgian-yang-2024-zero-free.md) · [`titchmarsh-1986-riemann-zeta-monograph`](./titchmarsh-1986-riemann-zeta-monograph.md)
- 版权提示：1896 年公版历史文献；本仓坚持严格非营利公益学术定位，仅收录独立撰写的数学摘要、核查单与官方书目指针，绝不镜像原 PDF。
