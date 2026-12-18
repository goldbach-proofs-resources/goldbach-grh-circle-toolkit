# Weighted dilation graphs, smooth shifted primes and totient fibers (`openai-2026-weighted-dilation-shifted-primes`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-weighted-dilation-shifted-primes`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出三篇联动预印本，**未经同行评审，且当前无任何 Lean 形式化！**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 011（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；主预印本 `2026-09-24` + 两篇姊妹预印本 `2026-09-24` / `2026-09-17`；**无 Lean Comparator 形式化**）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`，`text_provenance: metadata_and_secondary_verified`；**最高风险警示**：本条目为 Batch 8A 唯一没有 Lean 形式化与 Comparator 校验的家族，仅核对了 `CONTENTS.md` 摘要与 `README` 元数据）
- **核心假设**：无条件（`unconditional`）；全部渐近常数**非显式**（`constants_effective: false`）
- **关联障碍与模块**：[`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json)、[`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) · [`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`LiouvillePrimeMultiplierKit`](../../../lean/GoldbachCircleToolkit/LiouvillePrimeMultiplierKit.lean)、[`TotientReciprocalSumKit`](../../../lean/GoldbachCircleToolkit/TotientReciprocalSumKit.lean)、[`SmoothMoebiusKit`](../../../lean/GoldbachCircleToolkit/SmoothMoebiusKit.lean)

## 2. 核心问题与一页导读

移位素数 $p - 1$ 的素因子统计——包括光滑移位素数（$P^+(p-1) \le x^\delta$）、欧拉函数 $\varphi$ 的最大原像纤维、有序归一化对数素因子的 Poisson–Dirichlet 极限定律，以及 $p - 1$ 素因子个数的奇偶性（$\mu(p-1) = 1$）——长期处于算术级数分布水平与筛法奇偶障碍的交汇地带。OpenAI Math Release 家族 011 将三篇围绕 $p - 1$ 乘性结构的预印本归并为一族，以**加权伸缩图（weighted dilation graphs）**为核心机制，宣称一举解决 Erdős 欧拉函数大纤维猜想、Ford–Konyagin–Luca 猜想及 $\mu(p-1) = 1$ 无穷多素数问题。

对本仓哥德巴赫路线地图而言，本家族直接对应 [`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md) 中重点剖析的加权伸缩图破奇偶框架与候选靶点 [`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json) / [`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json)。但**务必高度警惕**：与同批其余 7 个 OpenAI 条目不同，家族 011 在锁定提交 `0a7d702ba75d` 中**尚无任何 Lean 4 形式化或 Comparator 校验**，目前纯粹是未经审稿的 AI 预印本，必须以最高审慎级别使用。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`（Family 011）及 `011a`/`011b` `README.md` 摘要，本家族包含三篇预印本：

1. **主预印本：`Weighted dilation graphs, smooth shifted primes and totient fibers`（2026-09-24）**：
   - **Erdős 欧拉函数大纤维猜想**：对任意 $\varepsilon > 0$，存在无穷多个正整数 $n$，使其在欧拉函数 $\varphi$ 下的原像个数超过 $n^{1-\varepsilon}$；
   - **任意光滑指数移位素数下界**：对任意固定 $\delta > 0$，区间 $(2x, 5x]$ 内至少存在 $x^{1-o(1)}$ 个素数 $p$，满足 $p - 1$ 无超过 $x^\delta$ 的素因子（即 $P^+(p-1) \le x^\delta$）。
2. **姊妹预印本 1：`The Poisson-Dirichlet law for prime predecessors`（2026-09-24）**：
   - **Ford–Konyagin–Luca 猜想**：在 $3 \le p \le x$ 中均匀随机选取素数 $p$，将 $p - 1$ 的素因子按降序（计重数）排列后取对数并除以 $\log(p-1)$，当 $x \to \infty$ 时其全部有限维联合分布收敛至参数为 $1$ 的 Poisson–Dirichlet 分布 $\mathrm{PD}(1)$。
3. **姊妹预印本 2：`Prime Predecessors with an Even Number of Prime Factors`（2026-09-17）**：
   - **移位素数奇偶破冰**：存在无穷多个素数 $p$ 使 $p - 1$ 无平方因子且恰含偶数个素因子，等价于存在无穷多个素数 $p$ 满足 $\mu(p - 1) = 1$。
4. **形式化状态（关键缺失）**：`openai/math@0a7d702ba75d` 中 Family 011 标记 **`lean=False`、`doc=None`**，既无 `lean/docs/011.md` 亦无 Comparator 挑战/解模块。

## 4. 关键方法机制与本仓工具库衔接

- **加权伸缩图与本仓破奇偶靶点**：本家族标题直接点明 `weighted-dilation-graph` 机制，与 [`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md)（家族 007）及 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 处于同一 2026 破奇偶方法脉络。其中「无穷多素数使 $\mu(p-1) = 1$」直观展示了在**固定移位 $p - 1$** 场景下如何借助小素因子伸缩自由度突破奇偶盲区。
- **与本仓模块衔接**：
  - 路线与障碍对照：[`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md) 及 [`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json)、[`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json)、[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json)；
  - 初等代数与算术工具对照：[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`LiouvillePrimeMultiplierKit`](../../../lean/GoldbachCircleToolkit/LiouvillePrimeMultiplierKit.lean)、[`TotientReciprocalSumKit`](../../../lean/GoldbachCircleToolkit/TotientReciprocalSumKit.lean)（欧拉函数倒数和基础设施）与 [`SmoothMoebiusKit`](../../../lean/GoldbachCircleToolkit/SmoothMoebiusKit.lean)（光滑数与 Möbius 工具）。
- **面向哥猜 $N - p$ 的精确鸿沟**：三篇预印本均围绕固定前驱 $p - 1$（固定平移 $-1$）；一旦替换为给定偶数 $N$ 下的 $N - p$ 并要求同时控制双素数 $N = p + q$，共享余因子同余升级为模 $N$ 方程，且素数集合缺乏小块素因子退化问题（本仓 `B06`/`C01`/`P04`）仍未解决。

## 5. 已知勘误、边界局限与排雷警示

1. **【核心警示】完全缺乏 Lean 4 形式化**：在 `openai/math@0a7d702ba75d` 中，家族 011 是本批 8 个条目中**唯一没有 Lean 源码与 Comparator 检验**的家族（`lean=False`），同时亦无同行评审，其结论可信度显著低于已具备 Lean Comparator 证明的条目；在未独立通读 PDF 并做纸笔/形式化审计前，**严禁**将三篇预印本的定理当作已确证无条件引理直接调用。
2. **仅覆盖固定移位 $p - 1$，不覆盖 $N - p$**：$\mu(p-1) = 1$ 与光滑 $p - 1$ 均属固定移位问题，切勿混同于反射型 $\mu(N-p)$ 或二元强哥德巴赫猜想。
3. **常数与收敛速率非显式**：$x^{1-o(1)}$、$n^{1-\varepsilon}$ 及 $\mathrm{PD}(1)$ 弱收敛均未给出有效常数（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要（`CONTENTS.md` Family 011 与 `011a`/`011b` `README.md`）；**特别确认 Family 011 在该提交下不存在 `lean/docs/` 文档或任何 Lean Comparator 配置**，且未通读三篇预印本 PDF 正文（`text_provenance: metadata_and_secondary_verified`）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 仅由摘要核对量词陈述（如 $(2x, 5x]$ 与任意固定 $\delta, \varepsilon > 0$），未审读 PDF 正文定理条件；
  - `log_and_boundary_terms`: `CAVEAT` — 未审读正文对数因子与 $o(1)$ 误差项；
  - `sign_and_parity`: `CAVEAT` — 姊妹篇宣称突破 $p - 1$ 奇偶性（$\mu(p-1) = 1$），但未做纸笔校验亦无 Lean 形式化护航；
  - `effectiveness_clarity`: `CAVEAT` — 全部结论为非显式渐近陈述（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — 无 Lean 公理白名单检验，无法排除未通读 PDF 中潜在隐藏依赖或缝隙；
  - `scaling_edge_cases`: `CAVEAT` — 仅核对 $3 \le p \le x$（使 $\log(p-1) > 0$）等摘要陈述，未核查正文边界；
  - `citation_and_errata`: `CAVEAT` — AI 产出的未经同行评审预印本且无 Lean 形式化，须高频率跟踪上游是否补充 Lean 或勘误；
  - `empirical_or_formal_check`: `CAVEAT` — **既无上游 Lean 形式化，亦按约定未做纸笔重证或 Python 验算**，高风险标记已如实落档。

## 7. L3 正文与源码获取指引

- 主预印本 PDF（`2026-09-24`，加权伸缩图、光滑移位素数与欧拉函数大纤维）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/paper.pdf`
- 姊妹预印本 1（`2026-09-24`，Ford–Konyagin–Luca $\mathrm{PD}(1)$ 定律）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Poisson-Dirichlet-Law-for-Prime-Predecessors-September-24-2026/paper.pdf`
- 姊妹预印本 2（`2026-09-17`，$\mu(p-1) = 1$ 无穷多素数）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Prime-Predecessors-with-an-Even-Number-of-Prime-Factors-September-17-2026/paper.pdf`
- 关联条目：[`openai-2026-ordinary-two-point-chowla-elliott`](./openai-2026-ordinary-two-point-chowla-elliott.md) · [`openai-2026-joint-dickman-consecutive`](./openai-2026-joint-dickman-consecutive.md) · [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md)
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF。
