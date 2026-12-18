# The abc conjecture (`openai-2026-abc-conjecture`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-abc-conjecture`
- **轨道 / 类型**：`frontier` / `preprint`（Family `383-1`，December 11, 2026 edition，2026-12-12 发布，82 页，7,129 行 LaTeX 源码）
- **作者与出处**：OpenAI，`github.com/openai/math`（锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Apache-2.0，路径 `preprints/The-abc-conjecture-December-11-2026/`；配套 Lean `v4.34.1` 目录 `lean/OAI/NumberTheory/ABC/` 共 332 个 `.lean` 文件）
- **核查裁决**：`VERIFIED_WITH_CAVEATS` · `HIGH_RISK_PREPRINT_OR_AI`（`unrefereed: true`；未同行评审的 AI 生成预印本，已审读原生 `.tex` / `README.md` / Lean 主声明并经纯标准库 Python 抽验代数与数值样本，但未本地编译 Lean 4.34.1 源码，且存在明确的论文与 Lean 指数塔常数分歧）
- **核心假设与有效性**：无条件（`unconditional`，但强依赖同批未评审前作 `openai-2026-vojta-strong-bombieri-lang` 与 `openai-2026-adelic-tensor-comparison`）；混合有效性（Theorem A 显式 $\mathrm{tow}_6(10^{15}N)$ 与 Theorem D 显式 $C = 10^{12}$ 有效，Theorem B/C 明确非有效）
- **关联本仓障碍与工具模块**：障碍 `B14-frey-curves-redei-theta3-walsh`、`B11-beyond-grh-zero-conjectures`；模块 `SmoothMoebiusKit`、`SquarefreeMobiusSieveKit`、`LargeValuesRankinSieveKit`、`PolynomialMoebiusKit`、`PARITY_BARRIERS_AND_2026_ROUTES`、`COMMUNITY_TOOLS_CATALOG`

## 2. 核心问题与一页导读

对互素正整数 $a + b = c$，记无平方因子根基 $\mathrm{rad}(m) = \prod_{p \mid m} p$。Masser–Oesterlé $abc$ 猜想断言对每个 $\varepsilon > 0$ 存在常数 $K_\varepsilon$ 使得 $c \le K_\varepsilon \mathrm{rad}(abc)^{1+\varepsilon}$。本预印本（Family `383-1`，82 页，17 节 + Appendix A）给出两条相对独立的论证路线：

1. **有效 $abc$ 与最优乘子算法（Theorem A，§13.2）**：将三点标记射影直线 $(\mathbb{P}^1_\mathbb{Z}, D = [0]+[1]+[\infty])$ 代入伴随论文 [`openai-2026-vojta-strong-bombieri-lang`](./openai-2026-vojta-strong-bombieri-lang.md) 的 Theorem A 与 Appendix A Theorem A.1，宣称给出显式 6 层基 2 指数塔阈值 $\mathrm{tow}_6(10^{15} N)$（$N = 1 + \lceil 1/\varepsilon \rceil$），并在有理 $\varepsilon > 0$ 时证明最小乘子 $K_\varepsilon$ 经有限整数检索可计算。
2. **独立直接证明与数域/曲线推广（Theorems B–D，§§2–17）**：不依赖有效 Vojta 证明搜索，先通过 Witt 向量坐标双权（度权 $p^j$ 与能量权 $j p^j$）、极化、射流包解码、有理 Hermite 输运以及算术张量几何的有限障碍（Theorem 2.1）直接界定例外二进对数高度区间个数（Theorem D），再借代数坐标消去与线性投影推至数域移动二元型（Theorem B，含定数域 $abc$）与带标光滑曲线（Theorem C）。

> **非同行评审与复核边界提示**：本文稿与伴随 Lean `v4.34.1` 证明均由 AI 辅助生成并作为原始研究预印本一次性释出；PR #8 明确声明提交准备时未运行 Lean 与 Comparator，上游 `lean/formalization.yaml` 标记为 `review: status: unchecked`，本仓未本地编译其 332 个 `.lean` 文件。

## 3. 核心定理、边界与定量结果

| 编号 / 标签 | 宣称主结论 | 常数有效性 | 与 Lean 形式化对照 |
| :--- | :--- | :--- | :--- |
| **Theorem A** (`thm:abc`, eq. `(1.1)`) | 令 $\varepsilon > 0$，$N = 1 + \lceil 1/\varepsilon \rceil$。对一切互素正整数 $a+b=c$，有 $c \le \max\{\mathrm{tow}_6(10^{15}N),\,\mathrm{rad}(abc)^{1+\varepsilon}\}$；有理 $\varepsilon > 0$ 时最优 $K_\varepsilon$ 可计算 | 显式 6 层指数塔（理论有效、现实不可搜） | **显著版本差异**：Lean `EffectiveABC.lean` 采用不同 4 层指数塔 `cutoff δ = 3^(heightThreshold (eta δ))`（见下与 §5） |
| **Theorem B** (`thm:binary`, §§14–16) | 固定 $d \ge 1, r \ge 3, \eta > 0$，对次数 $\le d$ 的数域 $K$、无平方因子 $r$ 次二元型 $F/K$ 与 $P \in \mathbb{P}^1(K) \setminus \{F=0\}$，$(r - 2 - \eta)h(P) \le N^{(1)}_K(F,P) + C_{d,r,\eta}(1 + h(F) + \delta_K)$ | **非有效**（正文 L372 明示不主张有效常数） | 未见对应 `ComparatorChallenges` 独立挑战 |
| **Theorem C** (`thm:curves`, §17) | 对光滑几何整曲线 $C \subset \mathbb{P}^m_K$（次数 $N$、亏格 $g$）与 Galois 稳定标记集 $D$，$\bigl(\frac{2g-2+\#D}{N} - \eta\bigr)h(P) \le N^{(1)}_{D,K}(P) + O(\mathcal{H} + \delta_K)$ | **非有效**（正文 L372 明示） | 未见对应 `ComparatorChallenges` 独立挑战 |
| **Theorem D** (`thm:scales`, §13) | 令 $\mathcal{I}_j = [2^{2^j}, 2^{2^{j+1}})$，水平 $\eta \in (0,1)$ 处含 $\log\mathrm{rad}(abc) \le (1-\eta)\log c$ 三元组的例外指标 $j$ 至多 $\exp(\exp(\exp(C/\eta)))$ 个，可取 $C = 10^{12}$ | 有效计数（仅限个数，不限最大指标位置） | 对应直接有限障碍主线（`ClassicalABC.lean` / `OAI.NumberTheory.ABC.Main` 证明非有效古典 $abc$ 三变体） |

### 关键发现：论文 Theorem A 与 Lean `EffectiveABC.lean` 的常数体系分歧

- **论文 `383-1` 正文（Theorem A 与 §13.2 `sec:constant`）**：记 $\mathrm{tow}_0(t) = t$，$\mathrm{tow}_{j+1}(t) = 2^{\mathrm{tow}_j(t)}$。主界为 6 层指数塔 $\mathrm{tow}_6(10^{15}(1+\lceil 1/\varepsilon \rceil))$；求最优乘子 $K_\varepsilon$ 时在 $\varepsilon/2$ 处套用 (1.1) 得到截断 $B_\varepsilon = \max\{\mathrm{tow}_6(10^{15}(1+\lceil 2/\varepsilon \rceil)),\,2^{\lceil 2+\varepsilon \rceil}\}$，使得 $c > B_\varepsilon$ 时 $c/\mathrm{rad}(abc)^{1+\varepsilon} \le c^{-\varepsilon/(2+\varepsilon)} < 2^{-\varepsilon} = \mathrm{ratio}(\varepsilon, (1,1,2))$。
- **Lean `ComparatorChallenges/EffectiveABC.lean` & `OAI/NumberTheory/ABC/Effective/Main.lean`**：其模块文档注释仍引用早先草稿标题 *Effective abc and exceptional hypersurfaces for higher sums*，使用截然不同的 4 层指数塔与参数映射：
  - `eta δ = δ / (1 + 2 * δ)`（恒满足 $(1+\delta)(1-\eta) = 1 + \delta^2/(1+2\delta) > 1$）；
  - `wittLength η = 2 ^ ⌈64000 / η⌉₊`，`digitCount η = 2 ^ ((wittLength η) ^ 50)`，`heightThreshold η = 2 ^ ((digitCount η) ^ 3)`，`cutoff δ = 3 ^ (heightThreshold (eta δ))`；
  - 形式化了 6 条定理：`log_radical_bound`、`explicit_abc_bound`、`strict_cutoff`、`optimal_multiplier`、`primrec_maximizers` 与 `primrec_optimum`（后两条在有理 $\delta = p/q$ 上给出原始递归函数枚举全部最优三元组并输出 $K_\delta^q \in \mathbb{Q}$ 与任意二进精度）。
- **量级实算对比**（$\varepsilon = \delta = 1$）：Lean 端 $\eta(1) = 1/3$、$\lceil 64000/\eta \rceil = 192{,}000$，得 4 层迭代对数 $\log_2^{(4)}(\mathrm{cutoff}(1)) = 50 \times 192{,}000 + \log_2 3 + o(1) \approx 9.60000158 \times 10^6$；而论文端 $\mathrm{tow}_6(2 \times 10^{15})$ 是 6 层指数塔，仅 $\log_2^{(6)}$ 就已达 $2 \times 10^{15}$，比 Lean 端高出两个完整指数层级。

## 4. 关键方法机制与本仓工具库衔接

1. **核心数学机制（§1.5 与 §§2–12）**：
   - 将每个三元组的 $a, b, c$ 按素数幂次模 $E$ 分组写成 $x = \prod_{e=1}^E G_{x,e}^e$，再将 $G_{x,e}$ 在基 $\lceil \exp(H/k) \rceil$ 下展开为小整数数字元组 $z_i$；
   - 在截断 Witt 环上赋予双权（度权 $p^j$ 与能量权 $j p^j$），构造在 $X, Y, X+Y$ 三个方向同时高阶消没的辅助多项式与积分探针矩阵 $S_{i,1}, S_{i,2}, S_{i,3}$，使各素位取极小范数后总和打破乘积公式达 $-\eta H_i / 4$；
   - 经极化与 Koszul 复形、上单位三角群中心平移射流包解码器、有理 Hermite 输运及 `openai-2026-adelic-tensor-comparison` 的几何张量泛函 $H$（Adelic 比较定理），由有限障碍（Theorem 2.1）导出矛盾。
2. **与本仓解析数论及哥德巴赫路线的衔接**：
   - **Frey–Hellegouarch 曲线与障碍 `B14-frey-curves-redei-theta3-walsh`**：正文 §1.4 显式以 $y^2 = x(x-a)(x+b)$ 为动机，给出精确判别式 $\Delta = 16(abc)^2$ 与 $c_4 = 16(a^2+ab+b^2)$（对所有互素 $(a,b)$ 恒有 $v_2(c_4) = 4$）。在哥猜二元表法 $a + b = N$ 中，Frey 曲线根数/模形式路线同样受限于互反交叉符号对消（见 `PARITY_BARRIERS_AND_2026_ROUTES`）。
   - **数域 $abc$ 与 Siegel 零点（`B11-beyond-grh-zero-conjectures`）**：Theorem B（取 $F = XY(X+Y)$ 给出定数域 $abc$）通过 Granville–Stark（2000）直接关联负判别式二次特征 $L$ 函数无 Siegel 零点。
   - **光滑/无平方因子根基结构**：$abc$ 根基 $\mathrm{rad}(abc)$ 与本仓 `SmoothMoebiusKit`、`SquarefreeMobiusSieveKit`、`LargeValuesRankinSieveKit`、`PolynomialMoebiusKit`（对应 Mason–Stothers 多项式模型）形成概念与接口呼应。

## 5. 已知勘误、边界局限与排雷警示

- **严禁将未评审预印本或未复核 Lean 文件视作已认证公理**：本文稿未经数学界同行评审；核心障碍依赖同批未评审的 `openai-2026-adelic-tensor-comparison`（`Theorem A.1(1)–(3)`）与 `openai-2026-vojta-strong-bombieri-lang`（Theorem A / Appendix A）。
- **论文—Lean 常数与标题漂移**：`OAI/NumberTheory/ABC/Effective/Main.lean` 注释指向旧草稿标题且形式化 4 层指数塔 `cutoff(δ)`，与正文 `383-1` Theorem A 的 6 层指数塔 `tow_6(10^15 N)` 不一致；引用具体显式界时必须明确区分 TeX 版本与 Lean 版本。
- **Lean 工具链与验证状态缺口**：上游锁定 `leanprover/lean4:v4.34.1`（旧于本仓 `v4.36.0`）；PR #8 明示未执行 Lean 编译与 Comparator；`lean/formalization.yaml` 标明 `review: status: unchecked`；`ClassicalABC.json` 与 `EffectiveABC.json` 均设 `enable_nanoda: false`；同族另有 `SharpHigherABC.lean` 与 `MinimalFourTermException.lean` 挑战文件。
- **Theorem B/C 非有效与实用性边界**：正文 L372 明确声明移动二元型与带标曲线定理不主张有效常数；即使 Theorem A 的 $\mathrm{tow}_6(10^{15}N)$ 在理论上可计算，也完全不可用于任何实际穷举。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 7B 文献与形式化审计（审读 `openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1` 原生文件 + [`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py) 独立验算）
- **核查范围声明**：本次核查直接审读了锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1` 下的 `383-1` 主 `main.tex`（重点核对导言、Theorems A–D、§13.2 `sec:constant` 与文献表）、`README.md`、`ComparatorChallenges/{ClassicalABC,EffectiveABC}.{lean,json}`、`OAI/NumberTheory/ABC/{Main,Effective/Main}.lean` 及 `lean/formalization.yaml`，并经 Git Trees API 核实 `lean/OAI/NumberTheory/ABC/` 含 332 个 `.lean` 文件（代码搜索 `sorry_hits=0`、`axiom_hits=0`）。**鉴于本批次成果附带 Lean 形式化架构且体量庞大，本次未对 82 页论文全部中间引理作人工逐行笔证，亦未在本地编译 Lean `v4.34.1` 证明树或运行 Comparator/nanoda。**
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — Theorem A–D 与 Lean 声明对 $\varepsilon, \eta, d, r$ 及互素正整数条件量词界定清晰；
  - `log_and_boundary_terms`: `PASS` — $\mathrm{rad}(abc) \ge 2$ 避开 $\log 1 = 0$ 退化，`ClassicalABC.lean` 显式用 `Nat.one_lt_cast` 证 $\log c > 0$；
  - `sign_and_parity`: `PASS` — Frey 曲线 $c_4 = 16(a^2+ab+b^2)$ 模 2 恒为奇数（$v_2(c_4)=4$），$1+(3^{2^j}-1)=3^{2^j}$ 精确验证 2-adic 赋值 $j+2$；
  - `effectiveness_clarity`: `CAVEAT` — Theorem A 与 Theorem D 有效、Theorem B/C 非有效，且论文 $\mathrm{tow}_6$ 与 Lean 4 层塔存在版本分歧；
  - `circularity_hidden_assumptions`: `CAVEAT` — Theorem A 显式界依赖未评审伴随稿 `383-2` 与 `382-2`（Adelic 比较定理），全依赖图尚未经人类同行评审验证无隐含缺口；
  - `scaling_edge_cases`: `PASS` — $1+(2^m-1)=2^m$ 与 $1+(3^{2^j}-1)=3^{2^j}$ 边界样本及 $(1,1,2)$ 比值 $2^{-\varepsilon}$ 均检验无误；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，Lean 注释保留旧稿标题，且存在论文与 Lean 常数不一致；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译 Lean 4.34.1；独立纯标准库 Python 脚本（[`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py)）全部断言通过（退出码 0）：
    - 在 13 个有理 $\delta \in [10^{-3}, 100]$ 上精确核验 Lean `eta(δ)=δ/(1+2δ)` 满足 $(1+\delta)(1-\eta) = 1 + \delta^2/(1+2\delta) > 1$ 及 `strict_cutoff` 对数界（$\eta H \log 3 > 70{,}311 \gg \log 2$），并核验 §13.2 的 $1-(1+\varepsilon)/(1+\varepsilon/2) = -\varepsilon/(2+\varepsilon)$；
    - 实算对比 $\varepsilon = \delta = 1$ 处 Lean 4 层塔 $\log_2^{(4)}(\mathrm{cutoff}(1)) \approx 9{,}600{,}001.58$ 与论文 6 层塔 $\mathrm{tow}_6(2 \times 10^{15})$ 的两层指数差距；
    - 精确分解并验证 6 组著名高质 $abc$ 三元组（全部 $q > 1.4$，含 Reyssat $2 + 3^{10}\cdot 109 = 23^5$ 达 $q = 1.62991$），验证 $1 \le j \le 6$ 时 $v_2(3^{2^j}-1) = j+2$，穷举 $(\mathbb{Z}/2\mathbb{Z})^2 \setminus \{(0,0)\}$ 证明 $v_2(c_4) = 4$ 并核对全部 6 组三元组的 $\Delta = 16(abc)^2$，以及验证 Mason–Stothers 若干多项式族 Wronskian 次数精确界。

## 7. L3 正文与源码获取指引

- 锁定提交 LaTeX 源码：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex`
- 锁定提交官方 PDF（82 页）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf`
- 锁定提交 Lean 形式化目录：`https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC`
- 伴随条目与验算脚本：[`openai-2026-vojta-strong-bombieri-lang`](./openai-2026-vojta-strong-bombieri-lang.md) · `openai-2026-adelic-tensor-comparison` · [`verify_batch_7b_openai_abc_padic.py`](../checks/verify_batch_7b_openai_abc_padic.py)
