# Statements Only: 41 Lean 4 Formal Statements (ERH, Artin, Dedekind, abc, Vojta, Bombieri–Lang, Class Groups, Erdős–Szemerédi) (`alpoge-2026-41-lean-statements-announcement`)

## 1. 元信息与适用定位

- **规范 ID**：`alpoge-2026-41-lean-statements-announcement`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`（**高风险「仅陈述、零证明」预告归档——全部 41 个文件均以 `:= sorry` 结尾，周更追踪**）
- **作者与出处**：Levent Alpöge、Anthropic Claude，个人压缩包归档 [`alpo.ge/statements_only.tar.gz`](https://alpo.ge/statements_only.tar.gz)（2026-12-07）；滑铁卢大学 Michael Rubinstein 等人主持的逐文件数学转写导读主页 [`math.uwaterloo.ca/~mrubinst/alpoge_41_statements/`](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/)（Draft 0.5，2026-12-07）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；**最高级别科学警示：归档内无任何公开证明，绝不可当作已证定理引用，且必须与 2026 年 11 月已 6 内核复验的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 严格区分**）
- **核心假设**：无条件陈述（`unconditional`——就 41 条声明本身而言均为无条件猜想的形式化表述，**但均未公开证明**）
- **关联本仓障碍与模块**：[`B09-grh-pointwise-single-log-gap`](../../route_barriers_2026.json)、[`B11-beyond-grh-zero-conjectures`](../../route_barriers_2026.json)、[`B12-green-tao-and-moments`](../../route_barriers_2026.json)、[`B14-frey-curves-redei-theta3-walsh`](../../route_barriers_2026.json) · [`GRH_EXPLICIT_BOUNDS.md`](../../research/GRH_EXPLICIT_BOUNDS.md)、[`build_grh_stub.py`](../../../scripts/build_grh_stub.py)、[`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`ZetaCriticalLineHadamardKit.lean`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)、[`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

2026 年 12 月 7 日，Levent Alpöge 发布压缩包 `alpo.ge/statements_only.tar.gz`，包含 41 份总计 7,424 行的 Lean 4 文件，声称他与一名未具名合作者在大量使用 Claude 的辅助下获得了涵盖 $abc$、有效 Roth/子空间定理、有效 Mordell/Shafarevich/Faltings、Vojta、Bombieri–Lang、混合 Shimura 簇有效 Zilber–Pink、候选概念「absolute shtuki」、扩展黎曼猜想（ERH）与 Artin/Dedekind 猜想以及 Skolem 问题可判定性等 8 大方向的成果。

然而与 2026 年 11 月完整释放源码并通过 6 个独立内核检验器复验的 Dirichlet GRH 证明（[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）截然不同，**本次 12 月 7 日归档名副其实仅包含「陈述」（statements only）：全部 41 个文件均以 `theorem statement : Statement := sorry` 收尾，没有任何证明代码，且公告列为关键的第 6 项核心定义（「absolute shtuki」）根本未出现在归档中**。Michael Rubinstein 于同日在滑铁卢大学发布 Draft 0.5 逐文件人类数学转写导读（由 Claude 起草，Codex 与 Gemini 独立三轮核对，但**未在 Lean 中编译**），旨在在证明尚未公开前精准固定每一条待检验陈述的确切含义与显式常数口径。

## 3. 核心定理、边界与定量结果

按 Michael Rubinstein 导读页（Draft 0.5）逐类盘点与解析数论及哥德巴赫研究最直接相关的陈述文件（**再次强调：以下全部为 `:= sorry` 未证陈述**）：

1. **Zeta 与 $L$-函数三件套（#1–#3，定性无常数）**：
   - **`ExtendedRiemannHypothesis.lean`（#1）**：对任意数域 $F$，$(s-1)\zeta_F(s)$ 解析延拓为整函数 $Z_F$，且 $Z_F(s)=0,\ \operatorname{Re} s > 0 \implies \operatorname{Re} s = 1/2$（直接基于 Mathlib Dedekind zeta 定义，不要求 $F/\mathbb{Q}$ Galois、全实或 CM）。
   - **`DedekindConjecture.lean`（#2）**：对任意数域扩张 $K/k$，$\zeta_K/\zeta_k$ 为整函数；伴随陈述为对 $\overline{\mathbb{Q}}$ 内任意两域 $K,M$，$\frac{\zeta_{KM}\zeta_{K\cap M}}{\zeta_K\zeta_M}$ 为整函数。
   - **`ArtinHolomorphy.lean`（#3）**：对任意 Galois 扩张 $L/K$ 与非平凡不可约复表示 $\rho$，Artin $L$-函数 $L(s,\rho)$（在全部素理想含分歧素理想处手工定义惯性不变子空间上的 Euler 因子）延拓为**全平面整函数**（含临界线 $\operatorname{Re} s = 1/2$）。**关键口径对比**：这一陈述在全纯性范围上明显强于 OpenAI 的 `openai-2026-erh-dedekind-zeta`（该条未涵盖 $\operatorname{Re} s = 1/2$ 处的一般 Artin 全纯性）；且若 #1 与 #3 均获证，将共同蕴含全部 Artin $L$-函数（含所有 Dirichlet 与有限阶 Hecke $L$-函数）的广义黎曼猜想。注：这是 41 个文件中唯一不使用通配 `import Mathlib` 而采用 Lean 新模块系统的文件。
2. **$abc$ 与 Szpiro 族（#4–#10，显式迭代指数 / Ackermann 常数）**：
   - **`AbcInequalityRationals.lean`（#4）**：对所有 $n \ge 0$ 及互素正整数 $a+b=c$，宣称 $c \le 2^{2^{2^{12n+90}}} \operatorname{rad}(abc)^{1+1/(n+1)}$（即 $\varepsilon = 1/(n+1)$ 下的三重指数常数）。
   - **`AbcInequalityFields.lean`（#5）** 与 **`AbcInequalityRelative.lean`（#6）**：给出数域上与相对扩张上的多种一阶最优与全次数一致形式（其中 #5 的第一式被第二式覆盖、#5 的第三式命名 `InequalityFixedDegree` 却实际覆盖所有次数，均被导读标为冗余或误导性命名）；可与 OpenAI `openai-2026-abc-conjecture` 对照追踪。
   - 另含 `SzpiroConjecture{,Sharp}.lean`（#7–#8）、`HeightConjecture.lean`（#9，使用 $\operatorname{Ack}(28, g+n+d+5)$）与 `BogomolovMiyaokaYau.lean`（#10，仅断言可计算常数）。
3. **数域计数、类群 $\ell$-挠与和积猜想（#34、#39 等推论）**：
   - **`ClassGroupsAndFields.lean`（#34）**：5 条带显式五重指数常数 $C = \exp_2^{(5)}(2^{7(d+4)^4}(g+1)^6)$（$\varepsilon = 1/(g+1)$）的计数声明，覆盖判别式重数猜想、弱 Malle 上界与 Brumer–Silverman 类群 $\ell$-挠猜想 $\#\mathrm{Cl}(K)[\ell] \le C |D_K|^\varepsilon$。
   - **`ErdosSzemeredi.lean`（#39）**：在次数 $\le d$ 的数域 $F$ 上宣称 $h$ 重和积猜想 $\max(\#(A+\cdots+A), \#(A\cdots A)) \ge c^{-1} (\#A)^{h-1/(n+1)}$，其中 $c = \exp_2^{(9)}(10^9 h^4 (n+1)^2 + d + 1)$（以及三集合版本）。导读指出，该陈述因常数依赖数域次数 $d$，故不与 2026 年 Bloom–Sawin–Schildkraut–Zhelezov 构造的次数按 $\log \#A$ 增长的代数整数反例矛盾。
4. **其余 28 份 Diophantine 几何与递推可判定性文件**：覆盖 `Effective{Roth,Ridout,Subspace}`（#11–#13）、`Mordell`/`Shafarevich`/`Faltings`/`UniformMordellCount`（#14–#23）、`Vojta`/`BombieriLang`（#24–#28）、`ZilberPink`（#29–#30）、`LangSilverman`/`Torsion`/`SerreUniformity`/`FourTermEquation`/`FueterPolya`/`PolynomialValues`（#31–#33, #35–#38）与 `Skolem{Problem,Positivity}`（#40–#41）。全集常数分布：33 份全显式（迭代指数 $\exp_2^{(k)}$ 或 Ackermann 函数 $\operatorname{Ack}(m,\cdot)$，$m \in [6, 32]$）、1 份部分显式、3 份仅断言可计算、4 份无常数。

## 4. 关键方法机制与本仓工具库衔接

- **严格区分「已证底座」与「未证预告」**：
  - 本仓的解析数论与 GRH 工程底座（[`GRH_EXPLICIT_BOUNDS.md`](../../research/GRH_EXPLICIT_BOUNDS.md)、[`build_grh_stub.py`](../../../scripts/build_grh_stub.py)、[`DirichletLRightHalfPlaneKit.lean`](../../../lean/GoldbachCircleToolkit/DirichletLRightHalfPlaneKit.lean)、[`ZetaCriticalLineHadamardKit.lean`](../../../lean/GoldbachCircleToolkit/ZetaCriticalLineHadamardKit.lean)）仅对接 2026 年 11 月已完整公开源码并经 6 个独立内核检验器复验的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)（及其导读 [`rubinstein-2026-alpoge-grh-exposition`](./rubinstein-2026-alpoge-grh-exposition.md) 与审计 [`schiller-2026-alpoge-lean-audit`](./schiller-2026-alpoge-lean-audit.md)）；
  - 本条目（2026-12-07 `statements_only.tar.gz`）在公开证明与独立内核核验出现之前，**绝对禁止**作为下游任何证明的前提或外部工具底座引入（参见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) 信任门槛）。
- **对哥德巴赫障碍的前瞻评估**：即使未来本归档中的 ERH、Dedekind、Artin 全纯性与显式 $abc$ 全部获证并经独立内核复核，也仅进一步强化零点非零域与 Diophantine 丢番图工具，仍不直接消除二元哥德巴赫单点次弧单对数缺口（[`B09`](../../route_barriers_2026.json)）或突破 [`B11`](../../route_barriers_2026.json)/[`B12`](../../route_barriers_2026.json)/[`B14`](../../route_barriers_2026.json) 的单点奇偶与无穷复杂度障碍。

## 5. 已知勘误、边界局限与排雷警示

- **全部为 `:= sorry`、零公开证明**：`alpo.ge/statements_only.tar.gz` 中全部 41 个文件（7,424 行）均以 `theorem statement : Statement := sorry` 结束；Rubinstein 导读页在页首警示：*"Nothing on this page is evidence that the statements are true."*
- **核心定义缺席与侦探笔记性质**：公告宣称的关键新概念「absolute shtuki」（第 6 项）完全未出现在归档中，文件内无注释、无中间引理（仅在 `SharpMordellConjecture.lean` 等处留有 `MilnorWood`、`VojtaInequality` 等内部命名痕迹）；滑铁卢主页附带的 22 页 `forty-one-statements-detective.pdf` 明示全文纯属推测性重建，不证明任何宣称结果。
- **未在 Lean 中编译且大量手工定义未经核对**：Mathlib 缺乏曲线亏格、Kodaira 维数、Néron 模型、Faltings 高度、椭圆曲线导子与 Shimura 簇等概念，41 份文件通过手工间接定义（如用带整数结构常数的李代数刻画 Shimura 簇、用赋值环替代 Néron 模型）绕过缺失库；Rubinstein 导读明确说明**未编译这些文件，也未验证手工定义是否等价于标准数学概念**。
- **已知冗余与命名瑕疵**：作者本人在公告中承认归档含「some garbage」；Rubinstein 导读 Section XI 列出十余处逻辑冗余（如 `AbcInequalityFields` 第一式被第二式覆盖、`UniformMordellCount` 被 `UniformMordellCountSharp` 覆盖、`EffectiveFaltings` 完全包含于 `EffectiveFaltingsCosets`）及多处误导性内部命名（`HasLargeHeight` 实为亏格 $\ge 2$、`InequalityFixedDegree` 实为全次数界、`FourTermEquation` 无说明排除 $N=8$ 等）。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `alpo.ge/statements_only.tar.gz` 公告定位与 Michael Rubinstein 滑铁卢大学逐文件导读页（Draft 0.5，2026-12-07）；归档本身全部为 `:= sorry`、不含任何公开证明，亦未在本地编译外部 Lean 源码。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据与科学边界核查
- **核对清单与实证**：
  - 完整核对本地抓取的 `rubinstein_alpoge_41.html`（Draft 0.5，2026-12-07），确认 41 个 Lean 文件名、总行数 7,424 LOC、每份文件末尾 `theorem statement : Statement := sorry` 的事实、8 项公告目录中第 6 项「absolute shtuki」缺席、以及 33 显式 / 1 部分 / 3 可计算 / 4 无常数的统计分布；
  - 核对关键数论条目：`ExtendedRiemannHypothesis.lean`、`DedekindConjecture.lean`、`ArtinHolomorphy.lean`（含 $\operatorname{Re} s = 1/2$ 全纯性及与 `openai-2026-erh-dedekind-zeta` 的口径差异）、`AbcInequality{Rationals,Fields,Relative}.lean`、`ClassGroupsAndFields.lean` 与 `ErdosSzemeredi.lean`（$\exp_2^{(9)}$ 常数与 2026 BSSZ 增长次数反例的兼容边界）；
  - 核对与 2026 年 11 月已 6 内核证毕的 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) 的严格区分，确认本条目定位为周更追踪的未证预告归档。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 41 份文件含大量手工定义（亏格、Faltings 高度、Shimura 簇、一般型簇等），未验证与标准定义等价，且存在多处误导性内部命名；
  - `log_and_boundary_terms`: `CAVEAT` — 归档无任何证明，且声明本身未经 Lean 编译器检验；
  - `sign_and_parity`: `N/A` — 解析 $L$-函数与 Diophantine 几何声明归档，非筛法奇偶性估计；
  - `effectiveness_clarity`: `CAVEAT` — 虽有 33 份文件写出显式 $\exp_2^{(k)}$ / $\operatorname{Ack}(m,\cdot)$ 常数，但全部尚无公开证明，且数值量级不可实用；
  - `circularity_hidden_assumptions`: `CAVEAT` — 全部以 `:= sorry` 结尾且关键概念「absolute shtuki」未公开，无从审计证明依赖链；
  - `scaling_edge_cases`: `CAVEAT` — 导读记录多处未解释的边界排除或冗余（如 `FourTermEquation` 排除 $N=8$、`SharpMordellConjecture` 部分变体缺少 $2\gamma+n>3$）；
  - `citation_and_errata`: `CAVEAT` — 个人压缩包预告归档，作者明示含「some garbage」，导读与侦探笔记均为 AI 参与撰写的非同行评审工作草稿；
  - `empirical_or_formal_check`: `CAVEAT` — 全部 41 份文件均含 `sorry` 且连导读方都未在 Lean 中编译，零机器验证效力。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id alpoge-2026-41-lean-statements-announcement
```
- 原始「仅陈述」Lean 4 归档（全部 `:= sorry`）：`https://alpo.ge/statements_only.tar.gz`
- Michael Rubinstein 滑铁卢大学逐文件导读主页：`https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/`
- 41 份陈述转写 PDF（Draft 0.5）：`https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf`
- 伴随侦探式猜想笔记 PDF（22 页，纯推测不构成证明）：`https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf`
- 版权与合规说明：本仓仅保存官方链接与独立状态审计摘要，严禁镜像第三方压缩包、PDF 或 `.lean` 文件。
