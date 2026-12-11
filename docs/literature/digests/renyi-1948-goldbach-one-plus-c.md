# On the representation of an even number as the sum of a single prime and a single almost-prime number (`renyi-1948-goldbach-one-plus-c`)

## 1. 元信息与适用定位

- **规范 ID**：`renyi-1948-goldbach-one-plus-c`
- **轨道 / 类型**：`classic` / `journal_paper`（俄文原刊，AMS 1962 英译本）
- **作者与出处**：Alfréd Rényi，*Izvestiya Akademii Nauk SSSR. Seriya Matematicheskaya* 12(1) (1948), 57–78（俄文题名：*О представлении четного числа в виде суммы одного простого и одного почти простого числа* · [`Zbl 0031.10403`](https://zbmath.org/0031.10403) · `MR0024755`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（首次无条件确立哥德巴赫 $1+c$ 定理并开启大筛—Bombieri–Vinogradov 路线的里程碑之作；其定量常数 $c$ 已被 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 的 $1+2$ 全面超越）
- **核心假设**：无条件（`unconditional`），阈值与 $c$ 均**非显式/非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json) · [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean)

## 2. 核心问题与一页导读

自 [`brun-1920-crible-goldbach`](./brun-1920-crible-goldbach.md) 证明 $9+9$ 之后近三十年间，筛法专家不断将 $(a, b)$ 推进至 $7+7, 6+6, 5+5, 4+4$，却始终无法将其中任意一侧压到精确素数 $1$——因为直接对移位素数集合 $\mathcal{A} = \{2N - p : p < 2N\}$ 施筛，必须控制素数在等差数列 $p \equiv 2N \pmod d$ 中的分布误差 $\sum_{d \le Q} |\pi(2N; d, 2N) - \operatorname{Li}(2N)/\varphi(d)|$ 到幂次水平 $Q = N^\theta$（$\theta > 0$），而单模 Siegel–Walfisz 定理仅覆盖对数高度 $d \le (\log N)^B$！Alfréd Rényi（师从 Linnik）在 1948 年实现了历史性突破：他将 Linnik 的大筛（large sieve）改造成概率型正交估计，借此证明了**史上第一个关于模数平均的素数等差数列分布定理**（Bombieri–Vinogradov 定理的直接先驱，达某个正水平 $\theta > 0$），并与 Brun 组合筛联用，**首次无条件证明了 $1+c$ 定理**：每个充分大偶数 $2N$ 均可表为一个素数与一个至多含 $c$ 个素因子的殆素数之和。

## 3. 可复用定理与引理清单

- **Rényi $1+c$ 哥德巴赫定理**：存在绝对常数 $c \in \mathbb{N}$，使得每个充分大偶数 $2N$ 均可写成
  $$2N = p + P_c \qquad (p \text{ 为素数},\; P_c \ge 2,\; \Omega(P_c) \le c).$$
- **Rényi 大筛平均素数分布定理（Bombieri–Vinogradov 先驱）**：存在绝对常数 $\theta > 0$，使得对任意固定 $A > 0$，等差数列素数分布误差在模长 $q \le x^\theta$ 上满足平均意义下的幂次/任意对数节省，从而首次为 $\mathcal{A} = \{2N - p : p < 2N\}$ 提供幂次级分布水平 $D = N^\theta$。
- **从 Brun $9+9$ 到陈景润 $1+2$ 的百年桥梁谱系**：
  - [`brun-1920-crible-goldbach`](./brun-1920-crible-goldbach.md)（$9+9$）$\to$ Rényi (1948, **$1+c$**，首次将一侧压为素数) $\to$ 潘承洞 Pan (1962, $1+5 \to 1+4$，显式化分布水平 $\theta = 1/3$) $\to$ Barban / 王元 Wang / Buchstab ($1+3$) $\to$ [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)（$\theta = 1/2$ 均值定理）$\to$ [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)（**$1+2$**，配合陈氏转换原则触及奇偶壁垒前的极限）。

## 4. 核心证明思路与形式化切入点

1. **「对移位素数施筛」的标准范式**：Rényi (1948) 奠定了此后全部 $1+c$ 证明的统一三步架构：
   - 构造待筛序列 $\mathcal{A} = \{2N - p : p \le 2N\}$，其同余计数 $|\mathcal{A}_d| = \pi(2N; d, 2N)$；
   - 以大筛（+ 零点密度）证明平均余项 $\sum_{d \le N^\theta} \mu^2(d)\,\omega(d)\,|r(\mathcal{A}, d)| \ll N / (\log N)^A$；
   - 将分布水平 $\theta > 0$ 输入组合/线性筛，立刻得到筛限 $z = N^{\theta'}$ 的下界，从而保证未被筛去的数 $2N - p$ 至多含 $c = \lfloor 1/\theta' \rfloor$ 个素因子。
2. **与本仓 Lean 4 模块的衔接**：
   - [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 提供基础筛法框架；
   - [`LargeValuesRankinSieveKit`](../../../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) 承接大值与大筛型平均控制；
   - 完整历史脉络与现代精简推导参见本仓收录的 [`pan-pan-1992-goldbach-conjecture`](./pan-pan-1992-goldbach-conjecture.md) 与 [`wang-2002-goldbach-conjecture`](./wang-2002-goldbach-conjecture.md)。

## 5. 已知勘误、边界局限与排雷警示

- **定量结论已被全面超越**：本文仅确立存在未明示的绝对常数 $c$；实际应用中应直接引用 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)（$1+2$）、[`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 或显式版本 [`bordignon-johnston-starichkova-2022-explicit-chen`](./bordignon-johnston-starichkova-2022-explicit-chen.md)，均值分布工具则应直接引用 [`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)（$\theta = 1/2$）。
- **奇偶性屏障边界（[`B01-rough-pigeonhole`](../../route_barriers_2026.json)）**：即便把 Rényi 的小 $\theta > 0$ 一直提升到 $\theta = 1/2$（Bombieri–Vinogradov）甚至假定 $\theta = 1$（Elliott–Halberstam），单层下界筛仍止步于 $1+2$，无法压到 $1+1$。
- **实证计数中谨防 $2N - p = 1$ 的单位边界**：当 $2N - 1$ 本身为素数时（如 $2N = 5000$ 处 $4999$ 为素数），$2N - 4999 = 1$ 虽满足 $\Omega(1) = 0 \le 2$，但 $1$ 并非素数或半素数；形式化与数值脚本中应显式要求 $m = 2N - p \ge 2$。
- **版权红线**：本仓仅维护非营利学术摘要与官方书目指针，不镜像俄文原刊或 AMS 英译 PDF。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`Zbl 0031.10403` + `MR0024755` + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §4）
- **核查范围声明**：本次核查基于 `Zbl 0031.10403` / `MR0024755` 官方书目元信息、权威中文/英文专著（潘承洞–潘承彪、王元 *The Goldbach Conjecture*）对 $1+c$ 历史主线的核实，以及 Python `verify_batch_6a.py` 对全部偶数 $4 \le 2N \le 20{,}000$ 的 $1+2$（从而强于 $1+c$）实证核验，未对 1948 年俄文原刊执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 4]`）**：
  - **全区间零例外核验**：对全部 $9{,}999$ 个偶数 $4 \le 2N \le 20{,}000$（严格排除 $2N - p = 1$ 的单位项），均显式验证存在 $2N = p + m$（$m \ge 2,\; \Omega(m) \le 2$），从而 $1+c$ 对任意 $c \ge 2$ 在该区间内零例外成立；
  - **有序表法计数 $r_{1+1}(2N)$ 与 $r_{1+2}(2N)$ 对比**：
    - $2N = 1{,}000$：$r_{1+1} = 56$，$r_{1+2} = 122$（比值 $2.179\times$）；
    - $2N = 10{,}000$：$r_{1+1} = 254$，$r_{1+2} = 762$（比值 $3.000\times$）；
    - $2N = 20{,}000$：$r_{1+1} = 462$，$r_{1+2} = 1{,}301$（比值 $2.816\times$），数值与本仓 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) 核查记录精确吻合。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 存在性量词 $\exists c$ 对一切充分大偶数一致成立；
  - `log_and_boundary_terms`: `PASS` — 主项与大筛余项对数阶匹配严谨；
  - `sign_and_parity`: `CAVEAT` — 借大筛把一侧锁定为素数，但受 `B01` 限制不能将 $c$ 压至 $1$；
  - `effectiveness_clarity`: `CAVEAT` — 常数 $c$ 与起始阈值 $N_0$ 均非显式且受 Siegel–Walfisz 非有效性制约；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件；
  - `scaling_edge_cases`: `PASS` — 显式排查 $2N - p = 1$ 的单位边界；
  - `citation_and_errata`: `PASS` — `Zbl 0031.10403` / `MR0024755` 与 1962 AMS 英译本信息核清；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §4 全区间与多尺度计数比值断言全部通过。

## 7. L3 正文与源码获取指引

- 官方书目索引：zbMATH `https://zbmath.org/0031.10403` · MathSciNet `https://mathscinet.ams.org/mathscinet-getitem?mr=0024755`
- 推荐现代精读文献：[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md)、[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)、[`pan-pan-1992-goldbach-conjecture`](./pan-pan-1992-goldbach-conjecture.md)、[`wang-2002-goldbach-conjecture`](./wang-2002-goldbach-conjecture.md)。
- 版权提示：请通过机构图书馆或正版渠道查阅俄文原刊或 AMS Translations 英译本。
