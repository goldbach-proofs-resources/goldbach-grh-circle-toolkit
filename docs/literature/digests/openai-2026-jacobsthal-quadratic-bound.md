# A quadratic bound for Jacobsthal's function (`openai-2026-jacobsthal-quadratic-bound`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-jacobsthal-quadratic-bound`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 021（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；预印本 `2026-09-25` `paper.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；绝对常数 $C > 0$ 非显式；本次按约定免做纸笔重证与本地 Lean 编译）
- **核心假设**：无条件（`unconditional`）；绝对常数 $C > 0$ **非显式**（`constants_effective: false`）
- **关联障碍与模块**：无直接受阻哥猜障碍（`related_barriers: []`） · [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)、[`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

记 $h(k)$ 为使得**任意长度 $h(k)$ 的连续整数区间**都至少包含一个与给定正整数 $m$（满足 $\omega(m) \le k$，即至多含 $k$ 个不同素因子）互素的整数的最小长度。围绕 $h(k)$ 上界的 Jacobsthal 问题（亦称 Erdős 问题 #970）是筛法理论的经典基准：Iwaniec (1978) 借助移位线性筛将上界推进至 $h(k) \ll (k \log k)^2$（该 1978 经典定理已在 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 中以 Lean 4.35.0 完整形式化），此后近半个世纪未能消去其中的 $(\log k)^2$ 对数损失。

OpenAI Math Release 家族 021 预印本（2026 年 9 月 25 日）宣称不仅彻底消除 $(\log k)^2$ 损失、肯定回答 Jacobsthal 的二次上界猜想 $h(k) \ll k^2$，而且进一步导出带迭代对数平方节省的加强界：
$$h(k) \le \frac{C k^2}{(\log\log(3k))^2} \qquad (\forall k \ge 1),$$
且对任意素数集合与任意有符号整数起点区间一致成立，并配套 819 个 `.lean` 文件的形式化工程。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/021.md` 与 `cfg_Jacobsthal` Comparator 配置：

1. **带迭代对数节省的 Jacobsthal 上界（主强化定理）**：
   - 存在绝对常数 $C > 0$，使得对一切 $k \ge 1$、一切至多含 $k$ 个不同素因子的正模数以及起始于任意有符号整数的连续区间，均满足
     $$h(k) \le \frac{C k^2}{(\log\log(3k))^2};$$
   - Comparator 校验定理：`OAI.Erdos970.Erdos970Final.erdos_970_iterated_log`（`ComparatorChallenges.JacobsthalImproved` $\leftrightarrow$ `OAI.NumberTheory.Jacobsthal.Main`）。
2. **二次上界独立声明与范围边界**：
   - `lean/docs/021.md` 同时保留独立的二次上界 Comparator 目标 `ComparatorChallenges.Jacobsthal`（`lean/ComparatorChallenges/Jacobsthal.lean`，对应 $h(k) \le C k^2$）；
   - 区间起点允许为任意有符号整数（$\mathbb{Z}$）；
   - $h(k)$ 的最优增长阶仍未确定，且绝对常数 $C > 0$ 非显式（`constants_effective: false`）。
3. **工程规模与公理设置**：
   - 目录 `OAI/NumberTheory/Jacobsthal/` 共 **819 个 `.lean` 文件**（Lean `v4.34.1`）；
   - `cfg_Jacobsthal` 公理白名单严格为 `["propext", "Quot.sound", "Classical.choice"]`，但 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **与 Iwaniec (1978) 线性筛路线的直接承继**：Iwaniec (1978) 通过移位线性筛得到 $h(k) \ll (k\log k)^2$（详参本仓已审校条目 [`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) 与筛法专著 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)）；本条目在渐近阶上完整越过 $(\log k)^2$ 门槛并额外获得 $(\log\log(3k))^{-2}$ 节省。
- **与本仓工具库衔接**：
  - 对应本仓 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`SelbergSieveWheelKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean)（筛法轮盘互素间隔结构）及 [`ExplicitChebyshevMertensKit`](../../../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean)（Mertens 乘积与小素数局部密度工具）；
  - 与 `jasondavies/iwaniec-linear-sieve`（83 文件、Lean `v4.35.0`、Palomar 注册）形成鲜明对比：前者体量小且已有独立登记与论文勘误复验，本条目则给出强得多的渐近界但属尚未人工审校的 819 文件 AI 产出形式化。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 未评审预印本与未启用 `nanoda`**：`provenance_tier` 为 `HIGH_RISK_PREPRINT_OR_AI`，`formalization.yaml` 标记 `review: status: unchecked`，`cfg_Jacobsthal` 设 `enable_nanoda: false`。
2. **常数非显式且最优阶未知**：绝对常数 $C$ 仅为存在性常数（`constants_effective: false`），无法直接用于小 $k$ 显式互素间隔认证；`lean/docs/021.md` 亦明确说明最优增长阶尚未解决。
3. **工具链版本差异**：819 个 `.lean` 文件锁定 Lean `v4.34.1`（早于本仓 `v4.36.0` 与 `jasondavies/iwaniec-linear-sieve` 的 `v4.35.0`），严禁镜像源码。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/021.md` 形式化边界与 Comparator JSON 配置（`cfg_Jacobsthal`），未通读 `paper.pdf` 全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — `lean/docs/021.md` 明确对任意 $k \ge 1$、任意素数集（至多 $k$ 个素因子）及任意有符号整数起点区间一致成立，但未逐行核对 Lean 声明；
  - `log_and_boundary_terms`: `CAVEAT` — $\log\log(3k)$ 在 $k = 1$ 时有 $\log\log 3 \approx 0.094 > 0$ 避免除零奇点，但未审读正文推导；
  - `sign_and_parity`: `N/A` — 经典下界筛选与互素元素存在性问题，不涉及奇偶符号抵消；
  - `effectiveness_clarity`: `CAVEAT` — 常数 $C > 0$ 为非显式存在性常数（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 配置限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑；
  - `scaling_edge_cases`: `CAVEAT` — 移位写法 $\log\log(3k)$ 在 $k = 1$ 处良定义且允许负整数起点，但未逐行核对 Lean 中 $h(k)$ 与区间边界编码；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，须每周跟踪更新；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与 819 文件规模，未本地编译亦未做 Python 验算。

## 7. L3 正文与源码获取指引

- 预印本 PDF（`2026-09-25`）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/021.md`（模块 `OAI/NumberTheory/Jacobsthal/`）
- 关联条目：[`jasondavies-2026-iwaniec-linear-sieve`](./jasondavies-2026-iwaniec-linear-sieve.md) · [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
