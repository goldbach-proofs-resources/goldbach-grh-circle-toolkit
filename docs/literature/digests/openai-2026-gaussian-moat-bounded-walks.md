# Bounded-Step Walks on Gaussian Primes (`openai-2026-gaussian-moat-bounded-walks`)

## 1. 元信息与适用定位

- **规范 ID**：`openai-2026-gaussian-moat-bounded-walks`
- **轨道 / 类型**：`frontier` / `preprint`（**未经同行评审的 AI 数学预印本与 Lean 4 形式化发布，周更追踪**）
- **作者与出处**：OpenAI，`openai/math` Family 028（2026-09-26，Apache-2.0，锁定提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，Lean `v4.34.1`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（`provenance_tier: "HIGH_RISK_PREPRINT_OR_AI"`，`unrefereed: true`；已收录于 `lean/formalization.yaml`，但全仓 `review.status` 为 `unchecked`、关闭 `nanoda`，且本次按约定未做纸笔重证与本地编译）
- **核心假设**：无条件（`unconditional`）
- **关联本仓障碍与模块**：无直接关联哥德巴赫障碍（`related_barriers: []`） · [`SelbergSieveKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md)

## 2. 核心问题与一页导读

1962 年 Basil Gordon 提出的高斯护城河问题（Gaussian moat problem）追问：是否存在一条经过互异高斯素数（$\mathbb{Z}[i]$ 中素元）且每步欧氏长度有界（$\le D$）的无穷游走？在一维整数素数中由中国剩余定理极易造出任意长合数区间（护城河），但在二维高斯整数环 $\mathbb{Z}[i]$ 中，任何有限步长 $D$ 是否必然被宽度大于 $D$ 的合数护城河完全隔断长期悬而未决（此前仅数值验证至 $D \le \sqrt{26}$ 等有限步长）。

OpenAI Math Release 的 **Family 028**（2026-09-26）宣称不仅否定了无穷有界步长游走的存在性，而且证明了更强的**一致有限连通分支界**：对每个实步长上界 $D$，以距离 $\le D$ 连边构成的高斯素数图的所有连通分支大小以及所有单射有界步长游走的长度，均受一个**仅依赖 $D$ 的单一有限上界**控制（涵盖坐标轴上的素数及全部相伴元）。摘要披露其核心机制为通过几何采样与信息论估计构造有限周期筛障碍，配套 41 个 Lean `v4.34.1` 文件并列入 `lean/formalization.yaml`。

## 3. 核心定理、边界与定量结果

依据 `openai/math@0a7d702ba75d` 中 `CONTENTS.md`、`lean/docs/028.md`、`lean/formalization.yaml` 与 `ComparatorChallenges/GaussianMoat.json`：

1. **高斯护城河猜想与一致有限分支主定理（`OAI.GaussianMoat.fullMain`）**：对任意实数步长上界 $D$，存在仅依赖 $D$ 的有限上界，同时限制：
   - 距离 $\le D$ 的高斯素数图的每一个连通分支基数；
   - 每一条经过互异高斯素数、步长 $\le D$ 的单射游走的长度。
   该界对所有起始高斯素数一致成立，明确包含坐标轴素数与全部 4 个相伴元（associates），从而直接推出不存在任何有界步长无穷游走。
2. **显式性边界**：摘要与 `lean/docs/028.md` 均明示该上界关于 $D$ **非显式**（*"No explicit function of $D$ is supplied"*, `constants_effective: false`）。
3. **Comparator 形式化架构**：
   - 挑战模块：`ComparatorChallenges.GaussianMoat`；
   - 解答模块：`OAI.NumberTheory.GaussianMoat.Main`（`OAI/NumberTheory/GaussianMoat/` 共 41 个 `.lean` 文件）；
   - 本条目是本批 6 项 OpenAI 家族中**唯一列入 `lean/formalization.yaml`** 的项目，但该目录全仓标记 `review: status: unchecked`，且 `GaussianMoat.json` 配置 `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]` 与 `enable_nanoda: false`。

## 4. 关键方法机制与本仓工具库衔接

- **摘要披露的方法轮廓**：`CONTENTS.md` 摘要指出，证明利用几何采样（geometric sampling）与信息论估计（information-theoretic estimates）构造了一个有限周期筛障碍（finite periodic sieve obstruction），以此在全平面上阻断步长 $\le D$ 的连通路径。
- **与本仓工具库的边界关系**：在筛法周期障碍构造方面与本仓 [`SelbergSieveKit.lean`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 等经典筛法基础设施存在高层次概念对照；但本条目处理的是 $\mathbb{Z}[i]$ 上的二维几何连通性阻断，且仅需合数覆盖而无需奇偶性分辨，与本仓二元哥德巴赫筛法奇偶屏障（`B01`–`B08`）无直接耦合。
- **独立复验可行性提示**：相较于动辄数千文件的其他家族（如 Family 023 的 3,579 个文件），Family 028 仅有 41 个 `.lean` 文件，未来若需对 `openai/math` 做抽样独立编译与 `nanoda` 核验，属于体量最紧凑的候选目标之一（参见 [`COMMUNITY_TOOLS_CATALOG.md`](../../tooling/COMMUNITY_TOOLS_CATALOG.md) 外部工具评估规范）。

## 5. 已知勘误、边界局限与排雷警示

- **未经同行评审且 `review.status: unchecked`**：尽管已编入 `lean/formalization.yaml`，但该清单明确标注自动化生成且未经人工审校（`review: status: unchecked`），同时 `GaussianMoat.json` 关闭了 `nanoda` 独立复核。
- **非显式常数界**：关于步长 $D$ 的连通分支上界是非显式的，不提供具体步长（如 $D = 6$ 或 $D = 10$）的有限搜索半径或护城河位置界。
- **版本与合规边界**：上游锁定 Lean `v4.34.1`（低于本仓 `v4.36.0`），严禁将第三方 `.lean` 代码拷入本仓。

## 纸笔核查记录

- **核查范围声明**：按用户约定免做人工纸笔重证与 Python 验算脚本，本次仅核对 `openai/math@0a7d702ba75d` 原始目录/README/摘要、`lean/docs/028.md` 形式化边界与 Comparator JSON 配置（未在本地编译外部 Lean 源码）。
- **核查日期 / 审校者**：`2026-12-13` · Wave 8 Batch B 元数据边界核查
- **核对清单与实证**：
  - 核对 `preprints/Bounded-Step-Walks-on-Gaussian-Primes-September-26-2026/README.md`、`CONTENTS.md`（Family 028）与 `lean/docs/028.md`，确认日期（2026-09-26）、一致有限分支界、坐标轴素数与相伴元覆盖及非显式性声明；
  - 核对 `ComparatorChallenges/GaussianMoat.json` 与 `lean/formalization.yaml`，确认 `OAI.GaussianMoat.fullMain` 位于 `OAI/NumberTheory/GaussianMoat/Main.lean`、标准三公理、`enable_nanoda: false`，以及全仓 `review: status: unchecked`。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `CAVEAT` — 摘要与 `lean/docs/028.md` 写明对所有步长 $D$ 与起点一致，但未逐行审阅 `GaussianMoat.lean` 与 `paper.pdf`；
  - `log_and_boundary_terms`: `CAVEAT` — 免做人工纸笔重证与信息论/周期筛界核验；
  - `sign_and_parity`: `CAVEAT` — 涉及周期筛障碍构造，但本次未审阅 `paper.pdf` 全文证明；
  - `effectiveness_clarity`: `PASS` — 摘要与 `lean/docs/028.md` 均清晰诚实标明上界关于 $D$ 非显式（`constants_effective: false`）；
  - `circularity_hidden_assumptions`: `CAVEAT` — 配置仅允标准三公理，但未本地编译或核查高斯素数/距离定义是否与经典约定完全一致；
  - `scaling_edge_cases`: `CAVEAT` — 文档说明包含坐标轴素数与所有相伴元，但未逐行验证 `GaussianMoat.lean`；
  - `citation_and_errata`: `CAVEAT` — 未同行评审 AI 预印本，`formalization.yaml` 标为 `unchecked`；
  - `empirical_or_formal_check`: `CAVEAT` — 未本地编译外部 Lean `v4.34.1` 源码、`enable_nanoda: false`，且按约定跳过 Python 验算脚本。

## 7. L3 正文与源码获取指引

```bash
python scripts/lit_fetch.py --id openai-2026-gaussian-moat-bounded-walks
```
- 预印本 PDF（锁定提交 `0a7d702ba75d`）：`https://github.com/openai/math/raw/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Bounded-Step-Walks-on-Gaussian-Primes-September-26-2026/paper.pdf`
- 形式化范围文档：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/028.md`
- Comparator 挑战与配置：`https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/GaussianMoat.lean` · `GaussianMoat.json`
- 版权与合规说明：上游为 Apache-2.0 开源仓库，本仓仅保存索引与边界审计摘要，绝不镜像第三方 PDF 或 `.lean` 文件。
