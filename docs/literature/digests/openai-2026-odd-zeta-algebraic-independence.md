# Algebraic independence of odd zeta values (`openai-2026-odd-zeta-algebraic-independence`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-odd-zeta-algebraic-independence`
- **轨道 / 类型**：`frontier` / `preprint`
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026)（Family 382 / `382-6`，文内日期 December 9, 2026，2026-12-12 发布，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，18 页，LaTeX 源码 1,706 行）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（高风险未同行评审 AI 原始预印本 `HIGH_RISK_PREPRINT_OR_AI`；虽正文 18 页结构紧凑并配三组 Lean `v4.34.1` Comparator 挑战，但核心算术轨道界强依赖未审且不在 Comparator 范围的伴生预印本 `382-3`，且 PR #8 明示未运行 Lean/Comparator、`formalization.yaml` 为 `unchecked`、`enable_nanoda: false`）
- **核心假设**：主定理宣称无条件（`unconditional`），但核心算术步骤直接调用未审伴生预印本 *Monodromy and algebraic relations among periods*（`382-3`，Theorem 7.3）（标 `conditional-other`）；纯代数无关与维数定理（`constants_effective: null`）
- **关联本仓障碍与模块**：无直接对应的哥德巴赫筛/圆法障碍（`related_barriers: []`） · 关联本仓 `DirichletSeriesAbelTailKit`、`COMMUNITY_TOOLS_CATALOG`

## 2. 核心问题与一页导读

本预印本（仅 18 页，1,706 行 LaTeX）宣称一次性解决黎曼 $\zeta$ 函数整数值超越数论与多重 zeta 值（MZV）理论中的三项著名猜想：**$\pi, \zeta(3), \zeta(5), \zeta(7), \dots$ 在 $\overline{\mathbb{Q}}$ 上代数无关**、**Hoffman 词族 $\{2, 3\}^*$ 构成 MZV 代数在 $\mathbb{Q}$ 与 $\overline{\mathbb{Q}}$ 上的基**，以及 **Zagier 权重 $w$ 维数公式 $\sum_{w \ge 0} d_w t^w = 1/(1 - t^2 - t^3)$**。

自 Francis Brown（2012）证明动机多重 zeta 值代数 $\mathcal{H}$ 以 $\{2, 3\}^*$ 为基且 $\zeta^{\mathfrak{m}}(2), \zeta^{\mathfrak{m}}(3), \zeta^{\mathfrak{m}}(5), \dots$ 在 $\mathcal{H}$ 中代数无关之后，从动机层过渡到数值层的唯一缺口便是证明周期同态 $\mathrm{per} : \overline{\mathbb{Q}} \otimes_{\mathbb{Q}} \mathcal{H} \to \mathbb{C}$ 的**单射性**（Grothendieck 周期猜想在 $\mathrm{MT}(\mathbb{Z})$ 上的特例）。本文的核心贡献在于：
1. 将带切向基点的截断基本群路径动机 $M_N = W_{2N}\mathcal{O}(\Pi(-1_1, +1_0))$ 归约到普通有理端点相对上同调（Proposition 3.2），再通过 $u_i v_i = f_i$ 仿射悬置将其实现为光滑仿射簇普通上同调的直和项（Lemma 3.3）；
2. 利用 Rost–Voevodsky 范数剩余定理（Beilinson–Lichtenbaum 比较）与 $\mathbb{Q}(i)$ 上的 Bloch–Lichtenbaum 谱序列证明 $2$-adic 伽罗瓦表示像在动机伽罗瓦群 $H_{N, \mathbb{Q}_2}$ 中 Zariski 稠密（Lemma 4.1 与 Proposition 4.2）；
3. 调用同源伴生预印本 *Monodromy and algebraic relations among periods*（`382-3`，Theorem 7.3）的周期轨道下界，导出 $\mathrm{per}$ 单射性（Proposition 5.1 与 Corollary 5.2）。

## 3. 核心定理、边界与定量结果

1. **Theorem 1.1（`thm:headline`，奇 zeta 值与 $\pi$ 的代数无关性）**：$\pi, \zeta(3), \zeta(5), \zeta(7), \dots$ 在代数数域 $\overline{\mathbb{Q}}$ 上代数无关（特例包含 $\zeta(3)$ 超越性以及全部 $\zeta(2n+1)$ 的无理性与超越性）。
2. **Theorem 1.2（`thm:hoffman`，Hoffman 基定理）与 eq. (1.1)（`eq:zagier`，Zagier 维数公式）**：对 $E = \mathbb{Q}$ 或 $\overline{\mathbb{Q}}$，Hoffman 族 $(\zeta(u))_{u \in \{2, 3\}^*}$（含空词 $() \mapsto 1$）构成数值 MZV $E$-代数的基，且按权 $w$ 分级各自构成权 $w$ 子空间的基。特别地，权 $w$ 维数满足递推 $d_w = d_{w-2} + d_{w-3}$（$d_0 = 1, d_1 = 0, d_2 = 1$），即
   $$\sum_{w \ge 0} d_w t^w = \frac{1}{1 - t^2 - t^3}.$$
   例如权 $w = 12$ 共有 $2^{10} = 1{,}024$ 个可容许指标，但基仅含 $d_{12} = 12$ 个元素（全 $2$、全 $3$ 及 $(2, 2, 2, 3, 3)$ 的 $10$ 个排列）。
3. **关键结构定理**：
   - **Proposition 3.2（`prop:path-pair`）与 Lemma 3.3（`lem:path-suspension`）**：对普通端点 $o \ne r \in Y(\mathbb{Q})$，相对上同调 $H^j(Y^j, D_j)$ 兼容实现截断路径动机 $T_{\le j}(o, r; \Sigma)$，且经 $b = j+1$ 个方程 $u_i v_i = f_i$ 构造维数 $j+b$ 的光滑仿射簇 $Z$，满足 $H^j(Y^j, D_j)(-b) \simeq \epsilon H^{j+b}(Z)$；
   - **Lemma 4.1（`lem:higher-kummer`）与 Proposition 4.2（`prop:density`）**：在 $F_0 = \mathbb{Q}(i)$（$2$-上同调维数为 $2$）上，$B_n^1 = H^1_{\mathrm{mot}}(F_0, \mathbb{Z}(n))$ 作为有限生成群 $K_{2n-1}(F_0)$ 的子商有限生成，从而 $\mathrm{Ext}^1_{\mathcal{C}_N}(\mathbb{Q}(0), \mathbb{Q}(n)) \otimes \mathbb{Q}_2 \hookrightarrow H^1(F_0, \mathbb{Q}_2(n))$ 单射，进而证明 $\mathrm{Gal}(\overline{\mathbb{Q}}/F_0)$ 的 $2$-adic 像在 $H_{N, \mathbb{Q}_2}$ 中 Zariski 稠密；
   - **Corollary 5.2（`cor:eval`）**：$\mathrm{per} : E \otimes_{\mathbb{Q}} \mathcal{H} \xrightarrow{\sim} E[\mathrm{MZV}]$（$E = \mathbb{Q}, \overline{\mathbb{Q}}$）为环同构。
4. **Lean 4.34.1 Comparator 挑战静态审查（未本地编译）**：
   - `ComparatorChallenges.HoffmanBasis` ↔ `OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis`：`algebraicIndependent_pi_oddZeta`、`hoffman_basis_rat`、`hoffman_basis_alg`（均 0 `sorry`）；
   - `ComparatorChallenges.ZagierMZV` ↔ `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV`：`zagier_conjecture`（198 行，显式证明指标反转等价引理 `multiZeta_eq : multiZeta s = Hoffman.mzv s.reverse` 与幂级数系数引理 `coeff_eq`）；
   - `ComparatorChallenges.RiemannZetaValues` ↔ `OAI.NumberTheory.Transcendence.MixedTate.RiemannZetaValues`：`irrational_seven/nine/eleven`、`irrational_odd`、`transcendental_three`（均直接由 `algebraicIndependent_pi_oddZeta` 推出）。

## 4. 关键方法机制与本仓工具库衔接

1. **上游逻辑依赖链（诚实溯源）**：
   - 本文第 5 节 `Proposition 5.1`（`prop:evaluation`）最核心的一步直接调用伴生预印本 *Monodromy and algebraic relations among periods*（`382-3`，`Theorem 7.3`）的周期轨道下界；
   - 伴生预印本 `382-3` 又依赖 [`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md)（`382-2`）与 [`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md)（`382-1`），但 `382-3` 本身**既不在 Lean Comparator 覆盖范围内，又因核心主题属混合 Hodge/单值性轨道理论而未独立收入本哥德巴赫文献库**；
   - 因此，阅读或评估本文的可靠性时，必须将其与 `382-3` → `382-2` → `382-1` 视为同一逻辑风险链。
2. **两种 MZV 指标顺序的精确对齐**：
   - 正文（§1.1）与 `HoffmanBasis.lean` 采用递增下标约定 $\zeta(n_1, \dots, n_r) = \sum_{0 < m_1 < \cdots < m_r} m_1^{-n_1}\cdots m_r^{-n_r}$（末位 $n_r \ge 2$，此时 $\zeta(1, 2) = \zeta(3)$）；
   - `ZagierMZV.lean`（与 Zagier 1994 传统）采用递减下标约定 $\zeta_{\mathrm{Zag}}(s_1, \dots, s_k) = \sum_{n_1 > \cdots > n_k > 0} n_1^{-s_1}\cdots n_k^{-s_k}$（首位 $s_1 \ge 2$，此时 $\zeta_{\mathrm{Zag}}(2, 1) = \zeta(3)$）。`ZagierMZV.lean` 的 `admissible_reverse` 与 `multiZeta_eq` 完整建立了二者的反转等价。
3. **本仓衔接**：本仓 `DirichletSeriesAbelTailKit` 处理 Dirichlet 级数尾项估计，`COMMUNITY_TOOLS_CATALOG` 追踪前沿数论与形式化工具；本文与二元哥德巴赫猜想无直接定理依赖，收录用于完善 `openai/math` Family 382 在 $\zeta(s)$ 特殊值方向的全景审计。

## 5. 已知勘误、边界局限与排雷警示

- **上游伴生依赖未审且缺 Comparator**：本文自身 18 页虽然论证紧凑，但最关键的超越数论算术输入完全外包给了 10,231 行的伴生预印本 `382-3`（*Monodromy and algebraic relations among periods*），而 `382-3` 未经同行评审且无独立 Comparator 目标（虽 `OAI/NumberTheory/Transcendence/` 目录下共有 11,724 个 `.lean` 文件作为总支撑，但均未经外部独立复验）。
- **Lean 形式化未运行与工具链差异**：仓库 PR #8 明示 *"Lean and Comparator were not run while preparing this PR"*；`lean/formalization.yaml` 标注 `review: status: unchecked`；三份 Comparator JSON（`HoffmanBasis.json`、`ZagierMZV.json`、`RiemannZetaValues.json`）均设 `"enable_nanoda": false`；工具链为 Lean `v4.34.1`（低于本仓 `v4.36.0`），且本次核查未在本机编译。
- **注意 MZV 下标反转**：引用具体 MZV 等式（如 $\zeta(2, 1) = \zeta(3)$ 对比 $\zeta(1, 2) = \zeta(3)$）时，务必标明采用递减下标（Zagier/`ZagierMZV.lean`）还是递增下标（正文/`HoffmanBasis.lean`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Batch 7A 审计（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 全文 1,706 行 LaTeX + 3 组 Lean Comparator 静态审计 + [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py) 独立验算）
- **核查范围声明**：本次核查通读了 `382-6` 全部 1,706 行 LaTeX 源码（含 §§1–5 与 Appendix A 全部证明及参考文献）以及 6 份 Lean/JSON 文件（`ComparatorChallenges/{HoffmanBasis,ZagierMZV,RiemannZetaValues}.{lean,json}` 与 `OAI/NumberTheory/Transcendence/MixedTate/{HoffmanBasis,ZagierMZV,RiemannZetaValues}.lean`，解答文件静态扫描均 0 `sorry`），并以纯标准库 Python 对 Hoffman 词计数与 6 组经典 MZV 恒等式做了独立精确/高精度验算。**本次核查未审计上游伴生预印本 `382-3`（*Monodromy and algebraic relations among periods*）的 10,231 行源码，亦未在本机编译 `OAI/NumberTheory/Transcendence/` 下的 11,724 份 Lean `v4.34.1` 文件或运行 Comparator**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 代数无关性、权重 $w$ 分级基及 $E \in \{\mathbb{Q}, \overline{\mathbb{Q}}\}$ 量词表述清晰无歧义；
  - `log_and_boundary_terms`: `PASS` — 空词权重 $0$ 赋值 $1$、可容许条件（末位 $\ge 2$ 或首位 $\ge 2$）及 $N \ge 1$ 截断边界处理清晰；
  - `sign_and_parity`: `N/A` — 混合 Tate 动机周期与超越数论，非筛法奇偶性问题；
  - `effectiveness_clarity`: `PASS` — 纯代数无关与向量空间维数定理，无虚假有效常数宣称；
  - `circularity_hidden_assumptions`: `CAVEAT` — 周期单射性关键一步强依赖未审伴生预印本 `382-3`（Theorem 7.3），后者进一步依赖 `382-2` 与 `382-1`；
  - `scaling_edge_cases`: `PASS` — 权 $0$（$d_0 = 1$）、权 $1$（$d_1 = 0$）、空词、偶 zeta 经 $\pi^2 = 6\zeta(2)$ 归约均边界完备；
  - `citation_and_errata`: `CAVEAT` — 原始未审 AI 预印本，PR #8 未运行 Lean/Comparator，`formalization.yaml` 为 `unchecked`，`enable_nanoda: false`；且须注意 `HoffmanBasis.lean` 与 `ZagierMZV.lean` 指标顺序互反；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 Lean `v4.34.1`；Python 脚本（[`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)）独立验证并断言：
    - Hoffman 词 $\{2, 3\}^*$ 穷举计数、Padovan 移位递推 $d_w = d_{w-2} + d_{w-3}$ 与精确有理幂级数 $(1 - t^2 - t^3)^{-1}$ 系数在全部 $w = 0, \dots, 25$ 上 **100% 精确相等**（$d_{12} = 12$ 含 1 个全 $2$、1 个全 $3$ 与 10 个 $(2,2,2,3,3)$ 排列，对应 $2^{10} = 1{,}024$ 个可容许指标；$d_{25} = 465$，比值 $d_{25}/d_{24}$ 逼近塑胶常数 $\rho \approx 1.324718$）；
    - 有限截断精确 `Fraction` stuffle 恒等式与 Zagier/Hoffman 反转等价成立；
    - 6 组经典 MZV 关系式（$\zeta(2)^2 = \frac{5}{2}\zeta(4)$、$\zeta(4) = \frac{2}{5}\zeta(2)^2 = \frac{\pi^4}{90}$、$\zeta_{\mathrm{Zag}}(2, 1) = \zeta(3)$、$\zeta(2)\zeta(3) = \zeta_{\mathrm{Zag}}(2, 3) + \zeta_{\mathrm{Zag}}(3, 2) + \zeta(5)$、$\zeta_{\mathrm{Zag}}(2, 2) = \frac{3}{4}\zeta(4)$、$\zeta(3)^2 = 2\zeta(3, 3) + \zeta(6)$）经 Euler–Maclaurin 尾项加速核验，最大数值误差仅 `1.91e-14 < 1e-7`。

## 7. L3 正文与源码获取指引

- 锁定提交预印本目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026`
- 原生 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex`
- Lean `v4.34.1` 解答与 Comparator 路径：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate`
- 未收录上游伴生预印本（`382-3`，外部参考）：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026`
- 关联知识库条目：[`openai-2026-adelic-tensor-comparison`](./openai-2026-adelic-tensor-comparison.md) · [`openai-2026-arithmetic-tensor-geometry`](./openai-2026-arithmetic-tensor-geometry.md) · 独立验算脚本 [`verify_batch_7a_openai_erh.py`](../checks/verify_batch_7a_openai_erh.py)
- 版权与合规说明：Apache-2.0 开源仓库；本仓仅存索引、审慎摘要与独立 Python 验算脚本，绝不镜像第三方 PDF/TeX/`.lean` 源码。
