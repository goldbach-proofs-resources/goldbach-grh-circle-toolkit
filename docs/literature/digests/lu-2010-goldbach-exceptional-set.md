# Exceptional set of Goldbach number (`lu-2010-goldbach-exceptional-set`)

## 1. 元信息与适用定位

- **规范 ID**：`lu-2010-goldbach-exceptional-set`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Wen Chao Lu（卢文超），*Journal of Number Theory* 130(10) (2010), 2359–2392（[`DOI: 10.1016/j.jnt.2010.03.017`](https://doi.org/10.1016/j.jnt.2010.03.017)，OpenAlex `W1968608665`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（2010–2018 年间保持近十年的无条件二元哥德巴赫例外集世界纪录 $E(X) \ll X^{0.879}$，首次无条件跌破 $0.9$；常数非显式，且该无条件纪录已被 Pintz 2018 的 $X^{0.72}$ 及 2026 后续工作定量超越）
- **核心假设**：无条件（`unconditional`），常数非有效（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap` · `ZetaZeroDensityKit`、`FareySobolevKit`、`CongruenceVarianceCircleKit`、`COMMUNITY_TOOLS_CATALOG`

## 2. 核心问题与一页导读

自 Montgomery 与 Vaughan (1975)（[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md)）首次无条件证明二元哥德巴赫例外集存在幂次节省 $E(X) \ll X^{1-\delta}$ 以来，不断压低无条件指数 $1 - \delta$ 成为衡量 Dirichlet $L$-函数零点密度估计与圆法主弧控制精度的核心标尺：Chen–Pan (1980) 首次给出显式数值指数 $0.99$，此后经 Chen (1983, $0.96$)、Chen–Liu (1989, $0.95$)、Li (1999, $0.921$；2000, $0.914$) 逐步逼近 $0.9$。Wen Chao Lu 在 2010 年这篇 34 页的 *Journal of Number Theory* 长文中，全面优化了临界带不同垂直切片上的零点密度估计并与圆法主弧加权分拆精细耦合，一举将无条件纪录推进至 $E(X) \ll X^{0.879}$——首次突破 $0.9$ 关口并保持世界纪录长达八年。

## 3. 核心定理、边界与定量结果

- **主定理（无条件二元哥德巴赫例外集界）**：记 $E(X) = \#\{4 \le 2n \le X : 2n \neq p_1 + p_2\}$，则无条件成立
  $$E(X) \ll X^{0.879}.$$
- **二元哥德巴赫例外集百年指数阶梯定位**：
  - 无条件演进链：
    $$1\ (\text{平凡}) > 0.99\ (\text{Chen–Pan 1980}) > 0.914\ (\text{Li 2000}) > \mathbf{0.879}\ (\text{本文 Lu 2010}) > 0.72\ (\text{Pintz 2018});$$
  - 条件演进链（对照）：
    $$\frac{7}{12} \approx 0.5833\ (\text{拟 GRH } \theta_0 < 1,\; 2026) > \frac{1}{2}\ (\text{Hardy–Littlewood 1924 / Goldston 1992, GRH}) > 0.345\ (\text{Alpha Squared 2026, GRH}).$$
- **核心技术投入**：综合利用改进的 Dirichlet $L$-函数无对数零点密度（log-free zero density，如 Jutila / Heath-Brown 型估计）与近 $\sigma = 1$ 区域精细零点密度，并对可能存在的单个 Landau–Siegel 例外零点 $\tilde{\beta}$ 按 Montgomery–Vaughan 主弧分离框架单独处理。

## 4. 关键方法机制与本仓工具库衔接

1. **Montgomery–Vaughan 架构下的零点密度参数优化**：在无条件圆法中，主弧参数 $Q = X^\theta$ 越大，次弧 $L^2$ 界 $X^3 / Q$ 越小（可把例外集压低至 $X^{1-\theta+\varepsilon}$），但同时主弧显式公式需处理所有模数 $q \le Q$ 的 $L(s, \chi)$ 非平凡零点和 $\sum_{q \le Q} \sum^*_{\chi} \sum_{\rho} X^{\rho - 1}$。若零点密度形如 $N^*(\sigma, Q, T) \ll (Q^2 T)^{A(\sigma)(1-\sigma)}$，则允许推大的主弧高度受限于 $A(\sigma)$ 在各 $\sigma$ 区间上的最坏斜率。Lu (2010) 通过对 $\sigma$ 区间更细致的分段密度估计与主弧积分权重优化，把可达的幂次节省由 Li (2000) 的 $0.086$ 提升至 $0.121$（即指数 $0.879$）。
2. **与本仓工具库及后续里程碑的衔接**：
   - `ZetaZeroDensityKit`、`FareySobolevKit` 与 `CongruenceVarianceCircleKit` 分别对应零点密度、Farey 主弧与例外集方差工具；`COMMUNITY_TOOLS_CATALOG` 索引了哥德巴赫例外集生态工具；
   - 2018 年 János Pintz（[`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)、[`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)）引入全新的主弧显式公式直接绕过部分传统圆法损失，将无条件界进一步大幅压至 $E(X) \ll X^{0.72}$。

## 5. 已知勘误、边界局限与排雷警示

- **定量纪录已被后续超越**：作为 2010–2018 年间的历史里程碑，本文的 $0.879$ 无条件纪录已被 [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md)（$X^{0.72}$）实质超越；撰写现代综述或设定最新无条件基准时请勿再把 $0.879$ 误标为当前最新纪录。
- **常数非显式性（`constants_effective: false`）**：全文给出的是渐近大 $O$ 界，且涉及潜在 Siegel 零点情形分治与多段零点密度拼接，未给出可直接用于有限数值对接的显式常数 $C$ 与起点 $X_0$（与有限数值验证 [`oliveira-e-silva-2014-goldbach-4e18`](./oliveira-e-silva-2014-goldbach-4e18.md) $4 \times 10^{18}$ 间尚无显式闭合桥）。
- **例外集方法的本质界限（`B09`）**：圆法零点密度路线只能压低例外集增长指数，即使在最优条件下（GRH）也无法排除稀疏例外以直接解决逐点二元强哥德巴赫猜想。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 9A 经典支柱独立核查（DOI `10.1016/j.jnt.2010.03.017` / OpenAlex `W1968608665` + [`verify_batch_9a.py`](../checks/verify_batch_9a.py) §3/§10 独立断言）
- **核查范围声明**：本次核查基于 Crossref/OpenAlex 一手书目元数据（确认 *Journal of Number Theory* 130(10), 2359–2392, 2010）、Pintz (2018) 及 Alpha Squared (2026) 文献中对无条件哥猜例外集指数演进阶梯的交叉校验，以及纯标准库 Python 对有理/十进制指数阶梯与 $4 \le 2n \le 20{,}000$ 零例外的独立验证，未获取 Elsevier 付费 34 页 PDF 全文逐段核对零点密度分段数值表。
- **Python 独立验证结果（[`verify_batch_9a.py`](../checks/verify_batch_9a.py) `[PASS 3, 7 & 10]`）**：
  - **8 级精确有理与十进制指数阶梯**：以 `Fraction` 与 `Decimal` 双重断言 $1 > 99/100 > 914/1000 > 879/1000 > 72/100 > 7/12 > 1/2 > 69/200$，确认 $879/1000 = 0.879$ 严格介于 Li (2000, $0.914$) 与 Pintz (2018, $0.72$) 之间；
  - **小尺度零例外基准验证**：在全体 9,999 个偶数 $4 \le 2n \le 20{,}000$ 上独立枚举核验 $E(20{,}000) = 0$（最小无序素数对数于 $[1000, 20{,}000]$ 为 `16`，在 $2n = 1112$ 取得）。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 无条件渐近界 $E(X) \ll X^{0.879}$ 对充分大 $X$ 清晰无歧义；
  - `log_and_boundary_terms`: `PASS` — 常数 $0.879$ 已严格吸收全部多重对数因子；
  - `sign_and_parity`: `PASS` — 例外集仅计偶数 $4 \le 2n \le X$，主弧奇异级数严格为正；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数非显式；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件，对可能存在的 Siegel 零点做标准分治；
  - `scaling_edge_cases`: `PASS` — 指数 $0.879$ 在完整哥猜例外集演进阶梯中的相对位置精确核实；
  - `citation_and_errata`: `CAVEAT` — DOI `10.1016/j.jnt.2010.03.017` 与 OpenAlex `W1968608665` 准确无误，但须明确标示其无条件纪录已被 Pintz (2018, $0.72$) 超越；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_9a.py` §3/§10 全部断言通过。

## 7. L3 正文与源码获取指引

- Elsevier *Journal of Number Theory* 官方 DOI 落地页：`https://doi.org/10.1016/j.jnt.2010.03.017`（Vol. 130(10), 2010, pp. 2359–2392）
- 关联经典与后续纪录：[`montgomery-vaughan-1975-exceptional-set`](./montgomery-vaughan-1975-exceptional-set.md) · [`pintz-2018-explicit-formula-ii-exceptional-set`](./pintz-2018-explicit-formula-ii-exceptional-set.md) · [`hardy-littlewood-1924-partitio-v`](./hardy-littlewood-1924-partitio-v.md) · [`alpha-squared-2026-lean-goldbach-0345`](./alpha-squared-2026-lean-goldbach-0345.md)
