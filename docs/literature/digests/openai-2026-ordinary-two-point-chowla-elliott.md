# Ordinary two-point correlations of multiplicative functions (`openai-2026-ordinary-two-point-chowla-elliott`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-ordinary-two-point-chowla-elliott`
- **轨道 / 类型**：`frontier` / `preprint`（AI 产出预印本 + 推理轨迹 + Lean 4 形式化，**未经同行评审**）
- **作者与出处**：OpenAI，[`openai/math`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) 家族 007（Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`；预印本 `2026-09-24` `final.pdf` + 推理轨迹 `reasoning_traces/ordinary-two-point-correlations.pdf`；Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`HIGH_RISK_PREPRINT_OR_AI`，`unrefereed: true`；上游 `formalization.yaml` 标记 `review: status: unchecked`，Comparator 配置设 `enable_nanoda: false`；隐含常数与节省幂次 $c$ 非显式；严格限于固定仿射型，不可直接外推至增长反射位移 $h = N$）
- **核心假设**：无条件（`unconditional`）；常数与幂次 $c > 0$ **非显式**（`constants_effective: false`）
- **关联障碍与模块**：[`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json)、[`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json)、[`P01-lemma-M-liouville-prime-multipliers`](../../route_barriers_2026.json) · [`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md)、[`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`LiouvillePrimeMultiplierKit`](../../../lean/GoldbachCircleToolkit/LiouvillePrimeMultiplierKit.lean)、[`SmoothMoebiusKit`](../../../lean/GoldbachCircleToolkit/SmoothMoebiusKit.lean)、[`COMMUNITY_TOOLS_CATALOG`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

二点 Chowla 猜想（如 $\sum_{n \le X} \lambda(n)\lambda(n+1) = o(X)$）及其推广——修正的二元 Elliott 猜想——是解析数论中检验**破奇偶障碍（parity barrier）**的核心试金石。此前经典突破仍受制于两类平均弱化：[`matomaki-radziwill-tao-2015-averaged-chowla`](./matomaki-radziwill-tao-2015-averaged-chowla.md) 需要对平移参数 $h$ 取平均，而 [`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) 则必须加权对数平均 $\sum_{n \le X} \frac{\lambda(n)\lambda(n+1)}{n} = o(\log X)$ 以调用熵减法。

OpenAI Math Release 家族 007 预印本（2026 年 9 月 24 日）宣称**彻底移除对数加权与位移平均**，在**常平均（ordinary average）**下证毕：(1) 沿任意一对固定非比例仿射型，Liouville 关联和在每个截断 $X$ 处均有绝对幂次对数节省 $O(X / (\log X)^c)$；(2) 对任意两个模长 $\le 1$ 的复乘性函数，只要至少一个原始因子对全部固定 Dirichlet 特征扭转 $\chi(n)n^{it}$（$|t| \le X$）一致非伪装，其平移与固定非比例仿射二点常平均关联均趋于 $0$（亦覆盖固定剩余类）。在 2026 年二点 Chowla 前沿谱系中，本条目与量化至 $O_\varepsilon(x/(\log x)^{1-\varepsilon})$ 的 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 及探讨反射型 $\sum \lambda(n)\lambda(N-n)$ 的 [`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md) 构成直接对照，并为本仓 [`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) 标注了「固定仿射型」到「随尺度增长反射位移 $h = N$」的精确分水岭。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/007.md` 及 `cfg_Elliott` / `cfg_TwoPt` Comparator 配置：

1. **常平均二点 Chowla（绝对对数幂节省）**：
   - 对任意固定的一对非比例仿射型，Liouville 函数 $\lambda$ 截至 $X$ 的常平均二点关联和满足 $O(X / (\log X)^c)$，其中 $c > 0$ 为绝对常数（隐含常数依赖所选仿射型）；
   - Comparator 校验定理：`OAI.OrdinaryTwoPointCorrelations.liouville_log_saving`（`ComparatorChallenges.OrdinaryTwoPointCorrelations` $\leftrightarrow$ `OAI.NumberTheory.TwoPointCorrelations.FinalMain`）。
2. **常平均二元修正 Elliott 猜想（平移型与非比例仿射型）**：
   - 对两个 $1$-有界复乘性函数，若至少一个因子对所有固定 Dirichlet 特征扭转 $\chi(n)n^{it}$（$|t| \le N$）一致非伪装，则其常平均平移与非比例仿射关联除以 $N$ 趋于 $0$（含固定剩余类陈述，无需对数平均）；
   - Comparator 校验定理：`OAI.OrdinaryCorrelations.binary_corrected_elliott`（`ComparatorChallenges.OrdinaryElliott` $\leftrightarrow$ `OAI.NumberTheory.OrdinaryCorrelations.Elliott.Main`），以及 `OAI.OrdinaryTwoPointCorrelations.binary_corrected_elliott`、`OAI.OrdinaryTwoPointCorrelations.affine_corrected_elliott`。
3. **工程规模与配套材料**：
   - Lean 形式化横跨三个目录，共 **2,319 个 `.lean` 文件**（Lean `v4.34.1`）：`OAI/NumberTheory/OrdinaryCorrelations/`（637）、`OAI/NumberTheory/TwoPoint/`（1,465）与 `OAI/NumberTheory/TwoPointCorrelations/`（217）；
   - 公理白名单严格为 `["propext", "Quot.sound", "Classical.choice"]`，但 `enable_nanoda: false`；
   - 另附公开推理轨迹 `reasoning_traces/ordinary-two-point-correlations.pdf`。

## 4. 关键方法机制与本仓工具库衔接

- **由对数平均迈向常平均的破奇偶路径**：在 [`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) 与 [`matomaki-radziwill-tao-2015-averaged-chowla`](./matomaki-radziwill-tao-2015-averaged-chowla.md) 之后，2026 年通过加权伸缩图、双线性 Type-II 色散与 Ramaré 拆分移除对数加权，与同仓家族 011（[`openai-2026-weighted-dilation-shifted-primes`](./openai-2026-weighted-dilation-shifted-primes.md)）及 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 形成方法共振。
- **与本仓障碍与工具库的精确衔接**：
  - 本仓 [`PARITY_BARRIERS_AND_2026_ROUTES`](../../research/PARITY_BARRIERS_AND_2026_ROUTES.md) 与 [`RamareParityIdentityKit`](../../../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean)、[`LiouvillePrimeMultiplierKit`](../../../lean/GoldbachCircleToolkit/LiouvillePrimeMultiplierKit.lean)、[`SmoothMoebiusKit`](../../../lean/GoldbachCircleToolkit/SmoothMoebiusKit.lean) 已形式化外围初等恒等式与 Liouville 素数乘子框架；
  - 关键边界对照：本条目的仿射型隐含常数**依赖仿射型参数**，属于固定位移框架（对照 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 的固定 $h = 1$），而哥德巴赫相关反射和 $\sum_{n < N} \lambda(n)\lambda(N - n)$ 的位移 $h = N$ 随截断同步增长（参见 [`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md) 与本仓 [`P04-fixed-N-moebius-and-reflected-chowla`](../../route_barriers_2026.json) / [`C01-cofactor-prime-shifted-and-goldbach`](../../route_barriers_2026.json)），因此常平均二点 Chowla 本身并不自动穿透固定偶数 $N$ 的二元哥德巴赫奇偶障碍。

## 5. 已知勘误、边界局限与排雷警示

1. **AI 未评审预印本与未复审标记**：`provenance_tier` 为 `HIGH_RISK_PREPRINT_OR_AI`，`formalization.yaml` 标记 `review: status: unchecked`，`cfg_Elliott` 与 `cfg_TwoPt` 均设 `enable_nanoda: false`。
2. **禁止误推至反射型 $h = N$（`P04` 红线）**：`lean/docs/007.md` 明确限定仿射型固定且隐含常数依赖仿射型；切勿将常二点 Chowla 或仿射修正 Elliott 误述为对随目标增长的 $(n, N - n)$ 一致成立。
3. **非显式指数与定量对比**：节省幂次 $c > 0$ 为非显式绝对常数（`constants_effective: false`），且修正 Elliott 为定性 $o(N)$ 结论；在固定 $h = 1$ 的 $\mu(n)\mu(n+1)$ 量化速率上可进一步对照 [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) 的 $O_\varepsilon(x/(\log x)^{1-\varepsilon})$。
4. **工具链与体量限制**：2,319 个 `.lean` 文件锁定 Lean `v4.34.1`（早于本仓 `v4.36.0`），严禁镜像源码。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch 8A 元数据与形式化边界核查（`openai/math@0a7d702ba75db81ba09de7600adeefcd637588c1`）
- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/007.md` 形式化边界与 Comparator JSON 配置（`cfg_Elliott`、`cfg_TwoPt`），未通读 `final.pdf` 与推理轨迹全文，亦未在本地编译外部 Lean 源码。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 明确限定固定非比例仿射型与固定剩余类，对增长反射位移 $h = N$ 不一致，且未人工核查 Lean 中非伪装一致量词的定义细节；
  - `log_and_boundary_terms`: `CAVEAT` — $O(X/(\log X)^c)$ 处于合理量级，但未通读正文误差项拼接；
  - `sign_and_parity`: `CAVEAT` — 核心涉及破奇偶机制，但本次未审读正文 Type-II 色散与双线性估计；
  - `effectiveness_clarity`: `CAVEAT` — 指数 $c > 0$ 与隐含常数均非显式（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — Comparator 配置限定标准三公理，但 `review: status: unchecked`、`enable_nanoda: false` 且未本地重跑；
  - `scaling_edge_cases`: `CAVEAT` — 固定非比例仿射型与 $|t| \le N$ 截断已由 `lean/docs/007.md` 写明，未逐行复核 Lean 边界条件；
  - `citation_and_errata`: `CAVEAT` — 未经同行评审的 AI 预印本，须与 Lichtman / Lin 2026 同步跟踪勘误；
  - `empirical_or_formal_check`: `CAVEAT` — 仅核对上游 Comparator JSON 配置与 2,319 文件规模，未本地编译亦未做 Python 验算。

## 7. L3 正文与源码获取指引

- 预印本 PDF（`2026-09-24`）：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf`
- 推理轨迹 PDF：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/reasoning_traces/ordinary-two-point-correlations.pdf`
- Lean 形式化说明与目录：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/007.md`（`OrdinaryCorrelations` / `TwoPoint` / `TwoPointCorrelations`）
- 关联条目：[`tao-2016-log-averaged-chowla`](./tao-2016-log-averaged-chowla.md) · [`matomaki-radziwill-tao-2015-averaged-chowla`](./matomaki-radziwill-tao-2015-averaged-chowla.md) · [`lichtman-2026-binary-chowla`](./lichtman-2026-binary-chowla.md) · [`lin-2026-reflected-binary-chowla`](./lin-2026-reflected-binary-chowla.md) · [`openai-2026-weighted-dilation-shifted-primes`](./openai-2026-weighted-dilation-shifted-primes.md)
- 版权与合规说明：Apache-2.0 开源发布；本仓严格遵守非营利学术定位与零镜像原则，不存储第三方 PDF 或 `.lean` 源码。
