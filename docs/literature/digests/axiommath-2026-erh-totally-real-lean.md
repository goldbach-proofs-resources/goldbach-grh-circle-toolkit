# The extended Riemann hypothesis for totally real fields (Lean 4) (`axiommath-2026-erh-totally-real-lean`)

## 1. 元信息与适用定位

- **规范 ID**：`axiommath-2026-erh-totally-real-lean`
- **轨道 / 类型**：`frontier` / `lean4_toolkit`
- **作者与出处**：Axiom Math，[`AxiomMath/erh-totally-real`](https://github.com/AxiomMath/erh-totally-real)（Apache-2.0，锁定提交 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`，**2,613 个 `.lean` 文件**，工具链 **`leanprover/lean4:v4.36.0`**——与本仓精确一致！配套预印本仓 [`AxiomMath/erh-preprint`](https://github.com/AxiomMath/erh-preprint) 提交 `529cccf451fb`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（结构清晰、公理隔离透明的 Lean v4.36.0 超大规模形式化工程，将全实/CM/中心共轭数域 ERH 严格归约至 `external.lean` 中仅有的 3 条外部文献公理；**诚实核查边界**：本次仅直读顶层源码与构建清单，**未在本地编译全部 2,613 个 `.lean` 文件**，3 条外部公理中 `dkswDyadicUnits` 系未同行评审 arXiv 预印本，且顶层声明使用自定义 `entireRayHeckeL`）
- **核心假设**：条件于 `external.lean` 中声明的 3 条已发表/预印数论定理公理（`conditional-other`）；定性非零定理（`constants_effective: null`）
- **关联本仓障碍与模块**：障碍 `B09-grh-pointwise-single-log-gap`、`B10-even-odd-character-covariance`、`B11-beyond-grh-zero-conjectures`；模块 `GRH_EXPLICIT_BOUNDS`、`build_grh_stub`、`DirichletLRightHalfPlaneKit`、`COMMUNITY_TOOLS_CATALOG`、`PARITY_BARRIERS_AND_2026_ROUTES`；核心横向对照 [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)、[`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) 与 [`liu-2026-erh-totally-real-cm`](./liu-2026-erh-totally-real-cm.md)

## 2. 核心问题与一页导读

在 Levent Alpöge 与 Claude 的 Dirichlet $L$-函数 GRH Lean 4 形式化（[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)）公开之后，`AxiomMath/erh-totally-real` 将该证明骨架推广至数域层面，在 Lean `v4.36.0` 中以 **2,613 个 `.lean` 文件**形式化地证明了：**每一全实数域、每一 CM 数域，乃至每一具备嵌入无关复共轭自同构的数域，其去极点 Dedekind $\zeta$ 函数及全部范数复合 Dirichlet 扭转 $L$-函数（含全实域上一致符号窄射线类特征）在右半平面 $\operatorname{Re} s > 1/2$ 上均无零点**。

与宣称「完全无外部公理」但工具链为 `v4.35.0` 的 `lsernau/grh-lean`（仅覆盖 $\mathbb{Q}$ 上 Dirichlet $L$-函数）以及宣称覆盖任意数域但未经运行检验的 `openai/math`（`v4.34.1`，631 文件，见 [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md)）相比，本仓采取了极度透明的**条件公理隔离设计**：全仓明确规定**唯有 `external.lean` 一处允许声明数学 `axiom`**，将证明所依赖的 3 条重大外部算术定理（Yuan–Zhang 平均 Colmez、Dasgupta–Kakde 奇素数强 Brumer–Stark 与 DKSW 整数上 2-adic Brumer–Stark）与其原文出处、定理号及特化词典逐一对齐注释，并配套了 LaTeX 预印本仓 `AxiomMath/erh-preprint`（含 Elkies–Klagsbrun–Li 曲线精确 Mordell–Weil 秩 32 的无 BSD 应用）。

## 3. 核心定理、边界与定量结果

### 3.1 `main.lean` 导出的 7 条公开主定理（命名空间 `LiteratureERH`，均在 `1 / 2 < ρ.re` 上成立）

其中 `entireRayHeckeL` 移除了主特征在 $s=1$ 处的极点（非 $\Gamma$-完备化 $L$-函数），定义源自依赖包 `AxiomMath/DedekindZetaZeroFree`（`rev = 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`）：

| Lean 4 定理名 | 精确数学陈述（对一切 `1 / 2 < ρ.re`） |
| :--- | :--- |
| `totallyReal_normTwist` | 对全实域 `k` 与任意模 `q ≥ 1` 的 Dirichlet 特征 `χ`，`entireRayHeckeL k (normRayClassChar k χ) ρ ≠ 0` |
| `totallyReal_poleRemovedZeta` | 对全实域 `k`，去极点 Dedekind $\zeta$ 函数 `(s-1) ζ_k(s) ≠ 0`（特化 `q=1, χ=1`） |
| `totallyReal_uniformSign` | 对全实域 `k` 及全偶或全奇窄射线类特征 `χ`（`ERH.IsUniformSign χ`），`entireRayHeckeL k χ ρ ≠ 0` |
| `cm_normTwist` | 对 CM 域 `K`（`[IsCMField K]`）与 Dirichlet 特征 `χ`，`entireRayHeckeL K (normRayClassChar K χ) ρ ≠ 0` |
| `cm_poleRemovedZeta` | 对 CM 域 `K`，去极点 Dedekind $\zeta$ 函数 `(s-1) ζ_K(s) ≠ 0` |
| `centralConj_normTwist` | 对存在中心复共轭自同构（`∀ x, ∃ y, ∀ φ : K →+* ℂ, φ y = star (φ x)`）的数域 `K`，范数复合扭转非零 |
| `centralConj_poleRemovedZeta` | 同上中心复共轭条件下的去极点 Dedekind $\zeta$ 函数非零 |

### 3.2 `external.lean` 中隔离声明的精确 3 条外部公理（连同标准三公理 `propext`, `Classical.choice`, `Quot.sound`）

1. **`External.averagedColmez`**：X. Yuan & S.-W. Zhang, *On the averaged Colmez conjecture*, *Ann. of Math.* **187**(2) (2018), 533–638, **Theorem 1.1**（`DOI: 10.4007/annals.2018.187.2.4`；并明确查阅 2023 年勘误 *Ann. of Math.* **198**(2), 867–878, `DOI: 10.4007/annals.2023.198.2.8`，其修复了原证中用到的 Theorem 2.7）；特化于 `BottomCMModelFamily` 中构造的 CM 阿贝尔簇族。
2. **`External.dasguptaKakde`**：S. Dasgupta & M. Kakde, *On the Brumer–Stark conjecture*, *Ann. of Math.* **197**(1) (2023), 289–388, **Theorem 1.3 (Strong Brumer–Stark), eq. (6)**（`DOI: 10.4007/annals.2023.197.1.5`）；特化于奇素数 $\ell \neq 2$ 的分圆 CM 层 $H = E(\mu_{\ell^b}) / F$，系数环为 $\mathbb{Z}[1/2][\operatorname{Gal}(H/F)]/(1+c)$。
3. **`External.dkswDyadicUnits`**：S. Dasgupta, M. Kakde, J. Silliman & J. Wang, *The Brumer–Stark Conjecture over $\mathbb{Z}$*, **`arXiv:2310.16399v1`**（2023-10-25），**Theorem 1.1, eq. (3)**；特化于 2-adic 层 $H = E(\mu_{2^b})/F$，$S = S_\infty \cup \{v \mid 2\},\ T = \{q\}$。**（注意：三条公理中仅此条目前仍为 arXiv 预印本，而非 *Annals* 正式刊发论文！）**

## 4. 关键方法机制与本仓工具库衔接

1. **公理封装与规约架构（直读 `main.lean` & `external.lean`）**：
   - `main.lean` 将 `External.dkswDyadicUnits` 与 `External.dasguptaKakde` 分别经由已证适配器（`New.OddPart.localizedAnnihilation_of_brumerStark`、`ERHLiteratureInputs.oddInput_of_external`）组合为 `ERH.IntegralBrumerStarkInput k`，再连同 `ERHLiteratureInputs.averagedColmez_from_external` 喂给 `ERH.main_of_thetaModel_cubicalSections`（以及 `ERH.uniformSign_of_thetaModel_cubicalSections`）得到全实域结论；
   - CM 域与中心共轭域结论则通过 `ERH.main_cm_of_totallyReal` 与 `ERH.main_of_centralConj_of_totallyReal` 归约为极大实子域 `F` 上模 `4 * q` 的全实范数扭转（可见 `main.lean` 第 65–67 行与 82–84 行）。
2. **三足鼎立横向对比（2026 年末 GRH/ERH Lean 4 生态）**：
   - [`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md)：仅证 $\mathbb{Q}$ 上 Dirichlet GRH，**零自定义公理**、6 独立内核复验通过，但锁定 `Lean v4.35.0`；
   - **本仓 `AxiomMath/erh-totally-real`**：证全实/CM/中心共轭数域 ERH，**精确锁定 `Lean v4.36.0`（与本仓一致）**，显式隔离 3 条文献公理（2 篇 *Annals* + 1 篇 arXiv 预印本），2,613 文件，Apache-2.0；
   - [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md)：宣称证任意数域 ERH，Stepanov/张量新路线，`Lean v4.34.1`（631 文件），但 PR #8 明示未运行 Lean/Comparator 且标为 `unchecked`。
3. **与本仓工具库衔接**：对应 `GRH_EXPLICIT_BOUNDS`、`build_grh_stub`、`DirichletLRightHalfPlaneKit`、`COMMUNITY_TOOLS_CATALOG` 与 `PARITY_BARRIERS_AND_2026_ROUTES`；对于二元哥德巴赫问题，尽管工具链 `v4.36.0` 完美兼容，但 $\mathbb{Q}$ 上 Dirichlet GRH 已有零外部公理底座（`sernau-alpoge-2026-grh-lean`），且 ERH 本身仍不突破 `B09`–`B11` 屏障。

## 5. 已知勘误、边界局限与排雷警示

1. **【诚实审计边界】本次核查未在本地克隆编译 2,613 个 `.lean` 文件**：`lakefile.toml` 设置了高栈与高心跳上限（`moreLeanArgs = ["--tstack=400000"]`、`maxHeartbeats = 4000000`），且依赖 `mathlib@fc4f59e577fe` 与 `AxiomMath/DedekindZetaZeroFree@15f9d0d31f23`；本次仅直读根目录核心源码并校验结构与数学逻辑，未在本地执行 `lake build` 或 `#print axioms` / `nanoda` 内核回放。
2. **三条外部公理的信任分层与适配器审计需求**：
   - `External.dkswDyadicUnits` 依赖尚未见正式期刊刊载的 `arXiv:2310.16399v1`（对比 [`liu-2026-erh-totally-real-cm`](./liu-2026-erh-totally-real-cm.md) v2 亦曾因 DKSW 新版本而紧急修订）；
   - 任何以 `axiom` 形式化的外部文献定理都存在「Lean 类型陈述是否 100% 忠实于原论文假设与归一化」的语义对齐风险（如 `docs/averaged-colmez.md` 与 `DasguptaKakdeLiteral` 的 Faltings 度量与容许性词典），需由数论专家独立核验。
3. **非 Mathlib 原生接口与版权红线**：顶层定理绑定于第三方包 `DedekindZetaZeroFree` 的 `entireRayHeckeL`（去极点整函数），在对接 Mathlib 原生 `dedekindZeta` / `DirichletCharacter.LFunction` 前须补齐等价性桥接定理；同时严格遵守零镜像原则，严禁拷贝本仓任何 `.lean` 源码入本仓。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9B 形式化工具与数学核查（锁定提交 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` 源码直读 + [`verify_batch_9b.py`](../checks/verify_batch_9b.py) §6 数值验证）
- **核查范围声明**：本次核查直接读取了锁定提交 `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` 下的 `README.md`、`main.lean`、`external.lean`、`lakefile.toml`、`lean-toolchain` 与根目录清单，核实了全部 7 条主定理签名、3 条外部公理精确出处及 `Lean v4.36.0` 工具链，并用 Python 独立数值验算了全实二次域与 CM 域 Dedekind $\zeta$ 及范数复合扭转分解恒等式；**明确声明：本次未在本地克隆编译全部 2,613 个 `.lean` 文件，未运行 `lake build` 或独立内核检查器，亦未逐行审计 `lean/` 与 `DedekindZetaZeroFree` 内部实现**。
- **源码与 Python 实测摘要（[`verify_batch_9b.py`](../checks/verify_batch_9b.py) §6）**：
  - 源码清单校验：根目录含 `LICENSE`、`NOTICE`、`ATTRIBUTION.md`（Apache-2.0）、`lean-toolchain`（精确为 `leanprover/lean4:v4.36.0`）、`lakefile.toml`（`name = "GRH"`, `defaultTargets = ["LiteratureInputs"]`, `roots = ["external", "main"]`, `mathlib@fc4f59e577fe`, `AxiomMath/DedekindZetaZeroFree@15f9d0d31f23`）；
  - 范数复合与 CM 分解数值检验（直接检验 `totallyReal_normTwist`、`totallyReal_poleRemovedZeta`、`cm_poleRemovedZeta` 背后的数论恒等式，截断 $25{,}000$，测试点 $s \in \{3, 3+2i, 2.5-1.5i\}$）：
    - $\zeta_{\mathbb{Q}(\sqrt{5})}(s) = \zeta(s)L(s,\chi_5)$ 与 $\zeta_{\mathbb{Q}(\sqrt{2})}(s) = \zeta(s)L(s,\chi_8)$；
    - 范数复合 Dirichlet 扭转 $L_{\mathbb{Q}(\sqrt{5})}(s, \chi_{-4}\circ N_{\mathbb{Q}(\sqrt{5})/\mathbb{Q}}) = L(s,\chi_{-4})L(s,\chi_{-20})$；
    - 4 次 CM 域 $K = \mathbb{Q}(\sqrt{5}, i)$（极大实子域 $K^+ = \mathbb{Q}(\sqrt{5})$）：$\zeta_K(s) = \zeta_{\mathbb{Q}(\sqrt{5})}(s)\, L_{\mathbb{Q}(\sqrt{5})}(s, \chi_{-4}\circ N) = \zeta(s)L(s,\chi_5)L(s,\chi_{-4})L(s,\chi_{-20})$；
    - 全部理想范数 Dirichlet 级数、素理想分裂 Euler 乘积与因子乘积三方误差最大值仅为 `6.24e-08 < 1e-6`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — `main.lean` 对全实域、CM 域、中心共轭域、任意模 `q ≥ 1` 与 `1/2 < ρ.re` 强类型精确量化；
  - `log_and_boundary_terms`: `PASS` — 明确声明 `entireRayHeckeL` 去除主极点且非 $\Gamma$-完备化；
  - `sign_and_parity`: `N/A` — $L$-函数非零性形式化，非筛法问题；
  - `effectiveness_clarity`: `PASS` — 定性非零定理，无虚假有效常数宣称；
  - `circularity_hidden_assumptions`: `CAVEAT` — 显式依赖 `external.lean` 的 3 条外部公理（其中 `dkswDyadicUnits` 为 arXiv 预印本）及 `DedekindZetaZeroFree` 外部定义；
  - `scaling_edge_cases`: `PASS` — `cm_normTwist` 中 `4 * q` 模数传递（含 `NeZero (4 * q)` 实例）与 `q=1, χ=1` 退化处理严密；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 2026-12 形式化工程，且 `dkswDyadicUnits` 原文版本敏感；
  - `empirical_or_formal_check`: `CAVEAT` — Python 验证了全实/CM/范数扭转 $L$-函数分解（误差 $6.24\times 10^{-8}$），但未在本地编译全部 2,613 个 `.lean` 文件或执行多内核回放。

## 7. L3 正文与源码获取指引

- 锁定提交仓库浏览：`https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301`
- 配套预印本仓：`https://github.com/AxiomMath/erh-preprint/tree/529cccf451fb`
- 同生态对照：[`sernau-alpoge-2026-grh-lean`](./sernau-alpoge-2026-grh-lean.md) · [`openai-2026-erh-dedekind-zeta`](./openai-2026-erh-dedekind-zeta.md) · [`liu-2026-erh-totally-real-cm`](./liu-2026-erh-totally-real-cm.md)
- **版权红线说明**：Apache-2.0 开源仓库；本仓严格遵守非营利公益学术边界，绝不镜像任何第三方 `.lean` 源码，仅保存官方指针、公理边界审计与独立验算记录。
