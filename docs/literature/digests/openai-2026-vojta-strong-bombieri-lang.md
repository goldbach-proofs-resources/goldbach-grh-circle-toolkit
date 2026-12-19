# Vojta's conjecture and strong Bombieri–Lang (`openai-2026-vojta-strong-bombieri-lang`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-vojta-strong-bombieri-lang`
- **轨道 / 类型**：`frontier` / `preprint`（Family `383-2`，December 11, 2026 edition，2026-12-12 发布，113 页，9,427 行 LaTeX 源码）
- **作者与出处**：OpenAI，`github.com/openai/math`（锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，路径 `preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/`；配套 Lean `v4.34.1` 目录 `lean/OAI/NumberTheory/Vojta/` 569 文件 + `EffectiveVojta/` 234 文件 = 合计 803 个 `.lean` 文件）
- **核查裁决**：`VERIFIED_WITH_CAVEATS` · `HIGH_RISK_PREPRINT_OR_AI`（`unrefereed: true`；未同行评审的 AI 生成预印本，已审读原生 `.tex` / `README.md` / Lean 主定理与求解器声明并经纯标准库 Python 验证特化与指数塔链，但未本地编译 803 个 Lean 4.34.1 文件）
- **核心假设与有效性**：无条件（`unconditional`，显式依赖未评审伴随稿 `openai-2026-adelic-tensor-comparison` Theorem A.1(1)–(3) 与 `openai-2026-abc-conjecture` 算术引理）；混合有效性（Theorem A 由无时间界证明搜索计算 $(Z,C)$，Appendix A Theorem A.1 给出显式 6 层指数塔，Theorem B/C 明确非有效）
- **关联本仓障碍与工具模块**：障碍 `B14-frey-curves-redei-theta3-walsh`、`B11-beyond-grh-zero-conjectures`；模块 `SmoothMoebiusKit`、`SquarefreeMobiusSieveKit`、`DirichletLRealNonvanishingKit`、`PARITY_BARRIERS_AND_2026_ROUTES`、`COMMUNITY_TOOLS_CATALOG`

## 2. 核心问题与一页导读

Vojta 截断高度猜想（1998，Conjecture 2.3）将 Nevanlinna 理论第二主定理类比至高维算术几何：对数域 $K$ 上光滑固有整簇 $X$、约化几何正规交叉除子 $D$、大线丛 $A$ 及有界次代数点 $[K(x):K] \le r$，除去某真闭子集 $Z$，每个与 $D$ 相交的有限素位只计一次（1 阶截断 $N^{(1)}_S(D, x)$），且对数根判别式 $d(F) = \frac{\log|\mathrm{Disc}\,F|}{[F:\mathbb{Q}]}$ 系数为 $1$。本预印本（Family `383-2`，113 页，16 节 + Appendices A–C）是伴随稿 [`openai-2026-abc-conjecture`](./openai-2026-abc-conjecture.md) 显式有效 $abc$ 界的直接逻辑基石，核心推进三条线：

1. **证明搜索驱动的有效截断 Vojta 不等式（Theorem A，§§2–13）**：不同于 `383-1` 需要无穷多分离高度违例三元组的直接反证，本文采用递归一阶理论（ZFC 限缩至 $\Sigma_{1000}$-替换公理 + 单目标算术张量障碍公理）的并行枚举证明搜索（Gödel 完备性 + 紧致性 + 可数饱和非标准模型 + Lean 侧 `HerbrandSearch/Completeness.lean`），将非标准模型中单个超标准高度违例点的矛盾转化为可计算真闭例外集 $Z$ 与加性常数 $C$。
2. **几何 Lang 猜想与强 Bombieri–Lang 猜想（Theorems B–C，§§14–16）**：对特征零代数闭域上对数一般型射影对 $(X, D)$，证明非对数一般型正维子簇之并 $E(X, D)$ 为真闭子集且一致斜率阈值 $\tau > 0$（Theorem 14.1），经维数递降得到 $U = X \setminus E(X,D)$ 上丰沛高度界（Theorem B），再以特化论证推出零特征有限生成域与环上有理点/整点有限性（Theorem C）。
3. **三标记射影直线特化与显式指数塔（Corollary 1.1 & Appendix A Theorem A.1）**：特化至 $(\mathbb{P}^1_\mathbb{Z}, [0]+[1]+[\infty])$ 得有界次数域有效 $abc$，且在 Appendix A 用显式有限估计替换非标准模型与证明搜索，直接证明 $c_0 \le \max\{\mathrm{tow}_6(10^{15} N), \mathrm{rad}(a_0 b_0 c_0)^{1+\eta}\}$ 并供 `383-1` Theorem A 直接调用。

## 3. 核心定理、边界与定量结果

| 编号 / 标签 | 宣称主结论 | 常数有效性 | 对应 Lean 4.34.1 声明 |
| :--- | :--- | :--- | :--- |
| **Theorem A** (`thm:vojta`, eq. `(1.1)`) | 给定光滑固有整簇 $X/K$、约化正规交叉除子 $D$、大线丛 $A$、高度表示与接触模型、$r \ge 1$、有理 $\varepsilon > 0$，存在算法计算真闭 $Z \supseteq D$ 与正整数 $C$ 使 $h_{K_X+D}(x) \le d(F) + N^{(1)}_S(D, x) + \varepsilon h_A(x) + C$（$\dim X > 0$ 时 $C$ 可任指定） | 可计算（`Partrec` 证明搜索，**无运行时间界**） | `OAI.NumberTheory.Vojta.truncated_height_inequality`（存在性）；`EffectiveVojta.Solvers.{coverage, solve_correct, prescribed_correct}`（部分递归求解器） |
| **Corollary 1.1** (`thm:abc`) | 对 $b \ge 1$、有理 $\eta > 0$ 可计算 $C(b,\eta)$，使任意次数 $\le b$ 的 $x \in \overline{\mathbb{Q}} \setminus \{0,1\}$ 与含 $x$ 的数域 $E$ 满足 $h(x) \le (1+\eta)(N^{(1)}_E([0]+[1]+[\infty], x) + d_E) + C(b,\eta)$ | 可计算（依赖 Theorem A） | 经 `P^1` 三标记模型特化 |
| **Theorem B** (`thm:open`, eq. `(1.3)`) | 对数一般型射影对 $(X,D)$、丰沛 $H$、几何开集 $U = X \setminus E(X,D)$ 及阈值 $\tau > 0$，对任意 $0 < c < \tau$ 有 $c\,h_H(x) \le d(F) + N^{(1)}_S(D, x) + O_{r,c}(1)$ | **非有效**（正文 L458–460 明示不给 $E(X,D)$ 算法） | `OAI.NumberTheory.Vojta.height_bound_on_open` |
| **Theorem C** (`thm:lang`) | 特征零有限生成域 $K$ 上对数一般型射影对 $(X,D)$，对任意有限生成扩域 $K'/K$：(i) $D = \varnothing \implies U(K')$ 有限；(ii) 对有限生成 $\mathbb{Z}$-代数 $A$（分式域 $K'$）及分离有限型 $A$-概形模型 $\mathcal{U}$，$\{x \in \mathcal{U}(A) : x_{K'} \in U(K')\}$ 有限 | **非有效**（不给点高或个数有效界） | `OAI.NumberTheory.Vojta.strong_bombieri_lang` |
| **Appendix A Theorem A.1** (`thm:tower`) | 对互素正整数 $a_0 + b_0 = c_0$ 与实 $\eta > 0$，$N = 1 + \lceil 1/\eta \rceil$，有 $c_0 \le \max\{\mathrm{tow}_6(10^{15}N),\,\mathrm{rad}(a_0 b_0 c_0)^{1+\eta}\}$ | **完全显式**（6 层指数塔，见 `tower:scales`） | 直接为 `383-1` Theorem A 提供数值阈值 |

### 关键结构核对要点

- **模拟素数单目标障碍（§§3–7）**：区别于 `383-1` 需用一长串违例三元组构造矩阵，本稿仅从非标准模型中的一个违例点出发，构造行支集不交的两个整数矩阵 $S_1$（无穷处元素小）与 $S_2$（元素最大公约数极大），并在大量模拟素数 $\ell$ 处用小矩阵 $D_i$ 高精度同余逼近 $S_1 - S_2 \pmod{\ell^b}$，随后调用 `openai-2026-adelic-tensor-comparison` 的 `Theorem A.1(1)–(3)` 导出单目标障碍（Theorem 3.1 / `thm:obs`）。
- **证明搜索与模型论机制（§2 Lemma 2.1 `lem:search`）**：因为 $X$ 不可约，有限个候选 $(Z_i, C_i)$ 可合并为 $(\bigcup Z_i, \max C_i)$ 且真闭性保持；若在递归理论 $\mathcal{T}$ 中始终搜不到证明，Gödel 完备性与紧致性给出可数饱和模型中的单个公共反例点，其高度 $H$ 超越全部标准整数，进而在小域上导出矛盾。

## 4. 关键方法机制与本仓工具库衔接

1. **形式化架构启示（`Vojta` + `EffectiveVojta` 共 803 文件）**：
   - 将抽象存在性（`OAI.NumberTheory.Vojta.Main`，在 Mathlib `Scheme.{0}` 与 `AlgPt` 上表述）与编码可计算性（`OAI.NumberTheory.EffectiveVojta.SolverTheorems`，经 `Input →. Cut × ℤ` 与 `Partrec` 封装并由 `HerbrandSearch/Completeness.lean` 驱动完备性证明搜索）清晰解耦；
   - 工程上注意到 `SolverTheorems.lean` 第 48 行通过 `run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}` 主动清空辅助引理环境缓存，并配 `set_option synthInstance.maxSize 1000` 应对大型 `Primcodable` 实例合成，这对超大规模 Lean 4 项目内核预算治理颇具参考意义。
2. **与本仓解析数论与工具模块衔接**：
   - **三标记特化与无平方因子/光滑结构**：$(\mathbb{P}^1, [0]+[1]+[\infty])$ 上 $K_{\mathbb{P}^1}+D \sim \mathcal{O}(1)$ 精确把 $N^{(1)}(D, [a:c])$ 化为互素不相交素集之和 $\log\mathrm{rad}(abc)$，衔接本仓 `SmoothMoebiusKit`、`SquarefreeMobiusSieveKit`；
   - **数域判别式与 Siegel 零点**：Corollary 1.1 正文（L346–347）明确引用 Granville–Stark（2000）的数域 $abc$ 推论，呼应本仓 `DirichletLRealNonvanishingKit` 与障碍 `B11-beyond-grh-zero-conjectures`、`B14-frey-curves-redei-theta3-walsh`。

## 5. 已知勘误、边界局限与排雷警示

- **强依赖链与潜在交叉引用核查要求**：正文第 5 节（L653、L1485、L2161）多处直接调用未评审前作 `openai-2026-adelic-tensor-comparison` 的 `Theorem A.1(1)–(3)`；同时正文 L366–368 声明使用了 `openai-2026-abc-conjecture` 中独立建立的算术引理，而 `383-1` Theorem A 又反向调用本稿 Theorem A 与 Appendix A。虽然文本宣称无逻辑循环，但在同行评审前必须将此跨稿依赖标记为高风险核查点。
- **元逻辑与可计算性局限**：Theorem A 的 `Partrec` 求解器基于 $\text{ZFC}|_{\Sigma_{1000}\text{-Repl}} + \text{Obs}$ 的枚举证明搜索，无运行时间或输出规模上界；Theorem B 与 Theorem C 则完全非有效。
- **Lean 形式化未复核与配置细节**：`Vojta`（569 文件）+ `EffectiveVojta`（234 文件）合计 803 个 Lean `v4.34.1` 文件；PR #8 声明未运行 Lean/Comparator；`formalization.yaml` 标注 `review: status: unchecked`；与 `ClassicalABC.json` 不同，`TruncatedVojta.json` 与 `EffectiveVojta.json` 甚至未显式写出 `enable_nanoda` 字段，且本仓尚未本地编译复现。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 7B 文献与形式化审计（审读 `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 原生文件 + [`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py) 独立验算）
- **核查范围声明**：本次核查直接审读了锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1` 下的 `383-2` 主 `main.tex`（导言、Theorems A–C、Corollary 1.1、§2 证明搜索机制、Appendix A `thm:tower` 尺度与增益链及文献表）、`README.md`、`OAI/NumberTheory/Vojta/Main.lean`、`OAI/NumberTheory/EffectiveVojta/SolverTheorems.lean`、`ComparatorChallenges/{TruncatedVojta,EffectiveVojta}.json` 及 `lean/formalization.yaml`，并经 Git Trees API 核实两个目录合计 803 个 `.lean` 文件（`sorry_hits=0`）。**鉴于本批次成果附带大规模 Lean 形式化，本次未对 113 页正文全部几何与张量引理做人工逐行笔证，亦未在本地编译 Lean `v4.34.1` 证明树或执行 Comparator/nanoda。**
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Theorem A–C 对域、模型、排除素集 $S$、次数界 $r$、有理/实容差 $\varepsilon$ 及依赖关系表述严谨；
  - `log_and_boundary_terms`: `PASS` — 扩域分歧损失 $\frac{1}{[E:\mathbb{Q}]}\sum_{u\mid w}(e_{u/w}-1)\log\#\kappa(u)$ 与相对差积（different）下界精确对齐；
  - `sign_and_parity`: `PASS` — $K_{\mathbb{P}^1}+D$ 次数 $-2 + 3 = 1$、曲线对数典范次数 $2g - 2 + \#D$ 及二元型斜率 $r - 2$ 符号完全准确；
  - `effectiveness_clarity`: `CAVEAT` — Theorem A 无运行时间界，Theorem B/C 非有效，仅 Appendix A 给出显式 6 层指数塔；
  - `circularity_hidden_assumptions`: `CAVEAT` — 依赖未评审伴随稿 `382-2`（Theorem A.1(1)–(3)）且与 `383-1` 存在跨稿互相引用不同章节，需独立验证无环；
  - `scaling_edge_cases`: `PASS` — $g=0$（$\#D \ge 3$）、$g=1$（$\#D \ge 1$）、$g \ge 2$（$\#D \ge 0$）边界及 $\varepsilon = \eta/(1+\eta)$ 换算全部吻合；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，依赖同批未评审前置预印本；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 803 个 Lean 4.34.1 文件；独立纯标准库 Python 脚本（[`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py)）全部断言通过（退出码 0）：
    - 在 $(\mathbb{P}^1, [0]+[1]+[\infty])$ 上遍历全部 $2 \le c \le 80$ 的 1,965 组互素正整数三元组（精确等于 $\sum_{c=2}^{80}\varphi(c)$），验证三接触素集两两不交、$h([a:c]) = \log c$ 且 $N^{(1)}(D, [a:c]) = \log\mathrm{rad}(abc)$；
    - 在 10 种扩域分裂型（次数 $2, 3, 4, 6$）上精确核验 $N^{(1)}$ 损失恒等于驯分歧差积增量，确证 $N^{(1)}_E + d_E \ge N^{(1)}_F + d_F$；
    - 穷举 $(g, \#D) \in \{0,\dots,6\}^2$ 验证 $2g-2+\#D > 0$ 判定阈值，并逐项核验 Appendix A eq. `(A.1)`（`tower:scales`）的指数塔支配链与余留增益 $\ge \frac{48}{50N} > \frac{1}{2N}$。

## 7. L3 正文与源码获取指引

- 锁定提交 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex`
- 锁定提交官方 PDF（113 页）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf`
- 锁定提交 Lean 形式化目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta` · `https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta`
- 伴随条目与验算脚本：[`openai-2026-abc-conjecture`](./openai-2026-abc-conjecture.md) · `openai-2026-adelic-tensor-comparison` · [`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py)
