# The conjectures of Leopoldt and Gross–Kuz'min (`openai-2026-leopoldt-gross-kuzmin`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-leopoldt-gross-kuzmin`
- **轨道 / 类型**：`frontier` / `preprint`（Family `382-7`，发布版标注 December 11, 2026 edition，TeX 内文日期 December 8, 2026，2026-12-12 发布，83 页，7,696 行 LaTeX 源码）
- **作者与出处**：OpenAI，`github.com/openai/math`（锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，路径 `preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/`；Lean `v4.34.1` 挑战 `ComparatorChallenges/PadicLogarithms.{lean,json}` 及主模块 `OAI.NumberTheory.Transcendence.PadicLogarithms.AlgebraicIndependence`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS` · `HIGH_RISK_PREPRINT_OR_AI`（`unrefereed: true`；未同行评审的 AI 生成预印本，已审读原生 `.tex` / `README.md` / Lean 主声明并经纯标准库 Python 验证 $p$-adic 对数、Leopoldt、指数收敛盘与 Gross–Kuz'min 算例；关键排雷：Gross $p$-adic Artin $L$ 函数首项公式被明确排除在 Lean Comparator 挑战之外，且未本地编译 Lean 4.34.1 源码）
- **核心假设与有效性**：无条件（`unconditional`，核心依赖未评审前作 `openai-2026-arithmetic-tensor-geometry`）；非有效（`constants_effective: false`，多项式代数无关测度 Theorem 3.5 的高度阈值 $H_0$ 明确非有效）
- **关联本仓障碍与工具模块**：障碍 `[]`；模块 `PadicOrbitIndexKit`、`PadicThreeKit`、`PadicValSumMinKit`、`CyclotomicFactorKit`、`CyclotomicValuationKit`、`ReciprocityKit`、`DirichletLRealNonvanishingKit`、`DirichletLRightHalfPlaneKit`、`COMMUNITY_TOOLS_CATALOG`

## 2. 核心问题与一页导读

取定素数 $p$ 并将 Iwasawa $p$-adic 对数 $\log_p : \mathbb{C}_p^\times \to \mathbb{C}_p$ 归一化为 $\log_p p = 0$。对任意数域 $F$（实/复嵌入签名 $(r_1, r_2)$，位于 $p$ 之上的素位集合记为 $S_p(F)$）：

- **Leopoldt 猜想**：单位群的 $p$-adic 对数映射 $\mathcal{O}_F^\times \otimes_\mathbb{Z} \mathbb{Q}_p \to \prod_{v \mid p} F_v$ 是否单射（秩等于 Dirichlet 单位秩 $r_1 + r_2 - 1$）？
- **Gross–Kuz'min 猜想**：$p$-单位局部范数对数映射 $\mathcal{O}_F[1/p]^\times \otimes_\mathbb{Z} \mathbb{Q}_p \to \mathbb{Q}_p^{S_p(F)}$（$u \mapsto (\log_p N_{F_v/\mathbb{Q}_p}(u))_{v\mid p}$）之像是否充满和为零的超平面 $\sum_{v\mid p} x_v = 0$（即秩为 $|S_p(F)| - 1$）？

本预印本（Family `382-7`，83 页，15 节，分 Part I 与 Part II）基于伴随稿 `openai-2026-arithmetic-tensor-geometry` 的几何张量泛函与双误差矩阵乘积障碍，先证明**弱 $p$-adic Schanuel 猜想**（Theorem 1.1），再统一推出全数域全素数的 Leopoldt 与 Gross–Kuz'min 猜想（Theorem 1.2）、收敛盘上的 $p$-adic 四指数猜想（Corollary 1.3）、Calegari–Mazur 强 Leopoldt 猜想（§14）以及全实域上全奇 Artin 表示的 Gross $p$-adic $L$ 函数零点阶与首项公式（§§13, 15）。

## 3. 核心定理、边界与定量结果

| 编号 / 标签 | 宣称主结论 | 常数有效性 | Lean `PadicLogarithms.lean` 覆盖状态 |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** (`thm:padic-logarithms`) | 弱 $p$-adic Schanuel：非零代数数之 $\mathbb{Q}$-线性无关 $p$-adic 对数在 $\overline{\mathbb{Q}}$ 上代数无关（特例 $\{\log_p \ell : \ell \neq p \text{ 素数}\}$）；一般情形多项式关系理想由 $\mathbb{Q}$-线性关系生成 | 定性定理 | ✅ 覆盖：`algebraicIndependent_logarithms`、`logarithmRelationIdeal` |
| **Theorem 1.2** (`thm:regulator-ranks`) | 对一切数域 $F$ 与一切素数 $p$：(i) Leopoldt 调节子秩为 $r_1 + r_2 - 1$；(ii) Gross–Kuz'min 局部范数对数像为 $\sum_{v \mid p} x_v = 0$，秩为 $|S_p(F)| - 1$ | 定性定理 | ✅ 覆盖：`leopoldt`、`grossKuzmin_localNormLog` |
| **Corollary 1.3** (`cor:four-exponentials`) | 若 $x_1, x_2 \in \mathbb{C}_p$ 与 $y_1, y_2 \in \mathbb{C}_p$ 各自 $\mathbb{Q}$-线性无关且 $|x_i y_j|_p < p^{-1/(p-1)}$，则 $\exp_p(x_i y_j)$ 中至少一个超越 | 定性定理 | ✅ 覆盖：`fourExponentials`（使用 `expRadius p = p^(-1/(p-1))`） |
| **Theorem 3.5** (`thm:polynomial-measure`) | 固定次数 $k \ge 2$，存在 $C > 0$ 与非有效阈值 $H_0$，使高 $\le H$ 的非零整系数（或有界次代数系数）多项式满足 $-\log_2 |A_0(L)|_p \le 2^{(\log_2 H)^C}$ | **明确非有效**（正文 L1702 明示阈值非有效） | ✅ 覆盖（整系数版）：`logarithmMeasure` |
| **Part II** (`applications:gross:order`, `ranks:strong`, `determinants:joint`, `artin:coefficient`) | 全实域全奇 Artin 表示的 Gross 零点阶 $\operatorname{ord}_{s=0} L_p(\rho\otimes\omega,s) = \sum_{v\mid p}\dim \rho^{G_{F_v}}$ 与首项公式 $a_p(V) = \iota_p(A(V)) R_p(V)$；Calegari–Mazur 强 Leopoldt；子域调节子行列式关系 | 定性 / 代数结构公式 | **⛔ 明确排除**：`lean/docs/382.md` 与 `PadicLogarithms.json` 确认 Lean 挑战仅含上述 6 条，**未形式化 Gross 首项公式**及 Part II 其余应用 |

## 4. 关键方法机制与本仓工具库衔接

1. **核心数学机制（Part I，§§3–11）**：
   - 若 $\mathbb{Q}$-线性无关的 $p$-adic 对数满足某非零多项式关系，经取共轭范数、去分母并齐次化后在对称幂空间中切出真超平面；
   - 借助 Kummer 理论构造良态特征基（Proposition 3.3 `prop:basis`），将多项式关系转化为具重复分块的代数矩阵乘积，在复嵌入下近似复制比特串并经中间节点记录（对应等边三角形半周长 $3/2$ 与线段长度 $1$ 的几何张量泛函差）；
   - 调用伴随稿 `openai-2026-arithmetic-tensor-geometry` 的双误差界与几何张量泛函（Theorem 1.1、Theorem 4.2、Theorem 5.8、Lemmas 16.2–16.3、Theorems 16.4 & 16.7、Lemma 17.1），推出有限素位障碍（Proposition 3.4 `prop:finite-transfer`），否定假设关系并同时给出非有效测度 Theorem 3.5。
2. **与本仓工具库衔接**：
   - 本仓已形式化的 $p$-adic 轨道指标与赋值基础设施（`PadicOrbitIndexKit`、`PadicThreeKit`、`PadicValSumMinKit`）、分圆域因子与赋值套件（`CyclotomicFactorKit`、`CyclotomicValuationKit`、`ReciprocityKit`）及 $L$-函数非零域模块（`DirichletLRealNonvanishingKit`、`DirichletLRightHalfPlaneKit`）与本文处理的分圆/Kummer $p$-adic 对数、$p$-单位范数及 Artin $p$-adic $L$ 函数特殊值处于邻近代数数论工具层。

## 5. 已知勘误、边界局限与排雷警示

- **关键范围警示（论文 vs Lean Comparator 缺口）**：`ComparatorChallenges/PadicLogarithms.lean` 与 `.json` 仅校验 6 条核心定理（弱 $p$-adic Schanuel、关系理想、多项式测度、$p$-adic 四指数、Leopoldt、Gross–Kuz'min），`lean/docs/382.md` 明确将 **Gross $p$-adic Artin $L$ 函数首项公式**排除在 Lean 形式化覆盖之外（Part II 的强 Leopoldt 与子域调节子定理亦不在该挑战清单中）。严禁误宣称 Gross 首项公式已具 Lean 证明。
- **未同行评审与强前作依赖**：本文属未经同行评审的 AI 生成预印本，Part I 核心论证重度依赖同批未评审前作 `openai-2026-arithmetic-tensor-geometry`（引用至少 7 处核心定理/引理）及 2026 年 11 月张量谱几何预印本。
- **非有效测度与日期微差**：Theorem 3.5 的高度阈值 $H_0$ 与指数 $C$ 均非有效；TeX 源码 `\date` 为 `December 8, 2026`，而仓库目录与 `README.md` 标为 `December 11, 2026 edition`（2026-12-12 释出）。
- **Lean 复核缺口**：上游工具链为 `v4.34.1`（旧于本仓 `v4.36.0`），PR #8 明示提交时未运行 Lean 与 Comparator，`lean/formalization.yaml` 标为 `review: status: unchecked`，`PadicLogarithms.json` 设置 `enable_nanoda: false`，且本仓未本地编译其 `OAI.NumberTheory.Transcendence` 证明树（该总目录含 11,724 个 `.lean` 文件）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 7B 文献与形式化审计（审读 `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 原生文件 + [`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py) 独立验算）
- **核查范围声明**：本次核查直接审读了锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1` 下的 `382-7` 主 `main.tex`（导言、Theorems 1.1–1.2、Corollary 1.3、§3 Theorem 3.5、Part II Gross 零点阶与首项推论及文献表）、`README.md`、`ComparatorChallenges/PadicLogarithms.{lean,json}`、`OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean` 及 `lean/formalization.yaml`。**鉴于本批次成果附带 Lean 形式化架构，本次未对 83 页正文全部 Kummer 基与张量输运引理作人工逐行笔证，亦未在本地编译 Lean `v4.34.1` 证明树或执行 Comparator/nanoda。**
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 归一化 $\log_p p = 0$、嵌入 $\iota_p: \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}_p$、收敛盘 $|x_i y_j|_p < p^{-1/(p-1)}$ 与有界系数域次数 $r_0$ 一致性均表述清晰；
  - `log_and_boundary_terms`: `PASS` — 严格开收敛盘 $v_p(z) > 1/(p-1)$ 排除边界发散点，$p$-adic 对数在单位根与 $p$ 处恒为零；
  - `sign_and_parity`: `PASS` — 全奇 Artin 表示复共轭取 $-1$ 迫使 $\chi^{-1}$-特征空间自然落入和为零超平面 $\sum_{w \mid p} x_w = 0$，推导无误；
  - `effectiveness_clarity`: `CAVEAT` — Theorem 3.5（`logarithmMeasure`）明确非有效（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — 核心张量障碍依赖未同行评审伴随稿 `openai-2026-arithmetic-tensor-geometry`；
  - `scaling_edge_cases`: `PASS` — Waldschmidt–Masser 零块秩阈值 $mn/(m+n)$ 在 $(2,2)$ 恰为 $1$（留空四指数）、$(2,3)$ 为 $6/5 > 1$（Serre 六指数）核对无误；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，Lean 挑战明确排除 Gross 首项公式，且 TeX 日期（Dec 8）与目录版本（Dec 11）微差；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 Lean 4.34.1；独立纯标准库 Python 脚本（[`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py)）全部断言通过（退出码 0）：
    - 在 $p \in \{3, 5, 7, 11\}$ 上以精确 `Fraction` 截断（认证截断余项赋值 $\ge 6$）验证 $\log_p(1) \equiv \log_p(-1) \equiv 0$ 及主单位与一般单位乘法同态律 $\log_p(uv) \equiv \log_p(u)+\log_p(v) \pmod{p^6}$；
    - 在 $\mathbb{Q}(\sqrt{2})$（$\varepsilon = 1+\sqrt{2}$）与 $\mathbb{Q}(\sqrt{5})$（$\eta = \varepsilon^3 = 2+\sqrt{5}$）上针对 $p \in \{3, 5, 7, 11\}$ 共 8 组域/素数对精确计算 $\mathcal{O}_F / p^3\mathcal{O}_F$ 幂次，借 $1 + p\mathcal{O}_{F_v}$ 上 $\log_p$ 等距性严格确证 $\log_p(\varepsilon) \neq 0$（Leopoldt 秩 $r_1+r_2-1=1$；并精确捕捉 $\mathbb{Q}(\sqrt{5}), p=3$ 因 $\eta=\varepsilon^3$ 导致 $v_3(\eta^8-1)=2$、$v_3(\varepsilon^8-1)=1$）；
    - 对 $p \in \{2, 3, 5, 7\}$ 与 $1 \le k \le 64$ 精确验证 Legendre 公式 $v_p(k!) = (k - s_p(k))/(p-1)$，确证边界 $v_p(z) = 1/(p-1)$ 在素数幂 $k=p^m$ 处恒为 $1/(p-1)$ 不发散至 $+\infty$，而开盘内项赋值趋于 $+\infty$；
    - 经精确 Hensel 提升核验 Gross–Kuz'min 超平面和为零律与精确秩 $|S_p(F)| - 1 = 1$：$\mathbb{Q}(\sqrt{2})$ 在分裂素数 $p=7$（$7=(3+\sqrt{2})(3-\sqrt{2})$，得 $\log_7(\sigma_+(3+\sqrt{2})) \equiv 9{,}051 \pmod{7^5} \not\equiv 0 \pmod{49}$）与 $\mathbb{Q}(\sqrt{5})$ 在分裂素数 $p=11$（$11=(4+\sqrt{5})(4-\sqrt{5})$，得 $\log_{11}(\sigma_+(4+\sqrt{5})) \equiv 39{,}226 \pmod{11^5} \not\equiv 0 \pmod{121}$）。

## 7. L3 正文与源码获取指引

- 锁定提交 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex`
- 锁定提交官方 PDF（83 页）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf`
- 锁定提交 Lean 主定理与 Comparator 配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PadicLogarithms/AlgebraicIndependence.lean` · `https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean`
- 伴随条目与验算脚本：`openai-2026-arithmetic-tensor-geometry` · [`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py)
