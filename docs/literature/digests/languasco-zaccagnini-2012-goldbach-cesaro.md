# The number of Goldbach representations of an integer (`languasco-zaccagnini-2012-goldbach-cesaro`)

## 1. 元信息与适用定位

- **规范 ID**：`languasco-zaccagnini-2012-goldbach-cesaro`
- **轨道 / 类型**：`classic` / `journal_paper`
- **作者与出处**：Alessandro Languasco, Alessandro Zaccagnini，*Proceedings of the American Mathematical Society* **140** (2012), no. 3, 795–804（`DOI: 10.1090/s0002-9939-2011-10957-2` · `arXiv:1011.3198v1` · `OpenAlex: W2164447510`）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（在 RH 下建立二元哥德巴赫累计表示数的尖锐零点显式公式并开启后续 Cesàro 平均谱系；排雷重点在于 $R(n)$ 必须使用含素数幂的 von Mangoldt 卷积而非纯素数权、隐含常数非有效且平均结果无法突破单点二元哥猜 `B09` 屏障）
- **核心假设**：黎曼猜想（`rh`）；常数**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap`、`B11-beyond-grh-zero-conjectures` · `MontgomeryExplicitFormulaKit`、`GRH_EXPLICIT_BOUNDS`；经典与前沿对照 [`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md)、[`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)

## 2. 核心问题与一页导读

单个偶数 $n$ 的二元哥德巴赫表示数 $R(n) = \sum_{h+m=n} \Lambda(h)\Lambda(m)$ 随算术奇异级数 $\mathfrak{S}(n)$ 剧烈起伏，逐点估计长期卡在经典圆法单点屏障（`B09`）。然而对 $n \le N$ 取累计平均（即 $k=0$ 阶 Cesàro 平均）时，局部算术奇异因子被平滑掉，其涨落竟然完全受**黎曼 $\zeta$ 函数非平凡零点** $\rho = \frac{1}{2} + i\gamma$ 的显式公式主宰！

在 Fujii (1991) 在 RH 下证得余项 $O((N\log N)^{4/3})$、Granville (2007/2008) 改进为 $O(N^{1+\varepsilon})$ 之后，Languasco 与 Zaccagnini (2012) 利用生成函数 $S(\alpha) = \sum_{n=1}^{\infty} \Lambda(n) e^{-n/N} e(n\alpha)$（或直接结合显式公式与圆法积分）将 RH 下的余项一举压低至 **$O(N \log^3 N)$**，从而在主项 $\frac{N^2}{2}$ 之后清晰地分离出 $O(N^{3/2})$ 量级的 $\zeta$ 零点次主振荡 $-2\sum_{\rho}\frac{N^{\rho+1}}{\rho(\rho+1)}$。这一 $k=0$ 基石结果直接催生了作者后续一整套高阶 Cesàro 平均显式公式（$k \ge 1$ 无条件、$k > 0$ 在 RH 下），将加性哥德巴赫卷积与零点谱理论紧密对接。

## 3. 核心定理、边界与定量结果

- **主定理（Languasco–Zaccagnini 2012，RH 下 $k=0$ 阶累计显式公式）**：设 $N \ge 2$，记 $R(n) = \sum_{h+m=n}\Lambda(h)\Lambda(m)$。假设黎曼猜想（RH）成立，则
  $$\sum_{n=1}^{N} R(n) = \frac{N^2}{2} - 2 \sum_{\rho} \frac{N^{\rho+1}}{\rho(\rho+1)} + O\!\left(N \log^3 N\right),$$
  其中 $\rho = \frac{1}{2} + i\gamma$ 遍历 $\zeta(s)$ 的全部非平凡零点。
- **Cesàro 权重族统一推广结构（$k \ge 0$）**：对一般阶 $k \ge 0$ 的归一化 Cesàro 平均，
  $$\frac{1}{\Gamma(k+1)} \sum_{n=1}^{N} R(n) (N - n)^k \sim \frac{N^{k+2}}{\Gamma(k+3)} - 2 \sum_{\rho} \frac{\Gamma(\rho)}{\Gamma(\rho + k + 2)} N^{\rho + k + 1} - \frac{2\log(2\pi)}{\Gamma(k+2)} N^{k+1} + \cdots,$$
  其中由 $\frac{1}{k!}\int_0^1 (1-t)^k t\,dt = \frac{1}{(k+2)!}$ 给出主项系数 $\frac{1}{\Gamma(k+3)}$；当 $k=0$ 时精确退化为主定理的 $\frac{N^2}{2} - 2\sum_\rho \frac{N^{\rho+1}}{\rho(\rho+1)}$，而当 $k \ge 1$ 时零点权重按 $|\rho|^{-(k+2)}$ 绝对收敛加速衰减。
- **确定性边界次主项**：在 $\psi(u) = u - \sum_\rho \frac{u^\rho}{\rho} - \log(2\pi) + o(1)$ 中，常数极点残数 $-\frac{\zeta'(0)}{\zeta(0)} = -\log(2\pi)$ 在卷积积分中贡献确定性偏移 $-\frac{2\log(2\pi)}{\Gamma(k+2)} N^{k+1}$（对裸主项的相对偏移量为 $-\frac{2\log(2\pi)(k+2)}{N}$），数值上在中等 $N$ 处随 $k$ 线性放大，扣除该项后高阶 Cesàro 平均对零点振荡的抑制效应立刻显现。

## 4. 关键方法机制与本仓工具库衔接

1. **卷积–显式公式分部积分机理**：记 $\psi(u) = u + E(u)$，由 $\sum_{n \le N} R(n) = \int_0^N \psi(N-u)\,d\psi(u)$ 展开为四项：主项 $\int_0^N (N-u)\,du = \frac{N^2}{2}$；两个一次交叉项 $\int_0^N (N-u)\,dE(u) + \int_0^N E(N-u)\,du = 2\int_0^N E(u)\,du = -2\sum_\rho \frac{N^{\rho+1}}{\rho(\rho+1)} + O(N)$；以及二次交叉误差项 $\int_0^N E(N-u)\,dE(u)$。本文核心技术贡献是在 RH 下借助截断显式公式与 Parseval/大筛均值估计将该二次交互余项精确压至 $O(N\log^3 N)$。
2. **与本仓工具库衔接**：
   - 本仓 `MontgomeryExplicitFormulaKit` 提供了显式公式零点求和与配对关联的基础抽象，可直接用于理解与形式化上述一次零点主项 $-2\sum_\rho \frac{N^{\rho+1}}{\rho(\rho+1)}$；
   - `GRH_EXPLICIT_BOUNDS` 汇总了 RH/GRH 下的误差尺度规范，提醒工程上须严格区分「对 $n \le N$ 累加/Cesàro 光滑平均」与「固定单点 $2N$ 的二元表示数」两类不同量级的问题；
   - 与 [`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md) 形成对照：后者处理固定 $N$ 宽主弧上全部 Dirichlet $L$-函数零点的贡献，而本文聚焦平均和从而只涉及主特征对应的 $\zeta(s)$ 零点。

## 5. 已知勘误、边界局限与排雷警示

1. **【关键定义排雷】$R(n)$ 必须包含素数幂（$\Lambda(h)\Lambda(m)$），不可替换为纯素数权**：若把 $R(n)$ 误写为仅含素数的 $\sum_{p_1+p_2=n}\log p_1 \log p_2$，则丢失的素数平方交叉和 $2\sum_{p^2 \le N} (\log p)\theta(N - p^2) \sim \frac{4}{3} N^{3/2}$ 恰与 RH 零点项 $O(N^{3/2})$ 同阶且远大于 $O(N\log^3 N)$！如 [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §1 实证，在 $N=2000$ 时该素数幂差值高达 $1.2024 \times \frac{4}{3} N^{3/2}$，是 $\Lambda$-和残差的 5 倍以上。
2. **中等 $N$ 下 Cesàro 裸相对误差的 $(k+2)$ 边界偏移现象**：对裸主项 $\frac{N^{k+2}}{\Gamma(k+3)}$ 而言，虽然相对误差随 $N$ 严格递减，但在固定 $N=2000$ 处由于 $(N-n)^k$ 将权重向小 $n$ 集中，确定性偏移 $-\frac{2\log(2\pi)(k+2)}{N}$ 随 $k$ 略微增大（$k=0,1,2$ 分别为 `0.00302`, `0.00531`, `0.00734`）；一旦计入该次主项，剩余零点振荡相对误差随 $k$ 急剧骤降（`0.000659` $\to$ `0.000207` $\to$ `0.000014`）。
3. **严格依赖 RH 与单点不可外推（`B09`）**：2012 PAMS 原文 $k=0$ 情形严格依赖 RH 且 $O(N\log^3 N)$ 常数非有效；即便在 RH 下将余项做到最优，平均和公式仍无法通过简单差分推出任意固定偶数 $R(2N) > 0$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10B 审计（`DOI: 10.1090/s0002-9939-2011-10957-2` · `arXiv:1011.3198v1` · `OpenAlex: W2164447510` + 第一性原理分部积分推导 + [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §1 独立复算）
- **核查范围声明**：本次核查基于经过实时校验的 `arXiv:1011.3198v1` 摘要/元数据与 PAMS 2012 / OpenAlex `W2164447510` 书目信息，独立重推了卷积–显式公式主项与次主项并用纯标准库 Python 对 $N \in \{500, 1000, 2000\}$、$k \in \{0, 1, 2\}$ 完成精确数值验算；**未逐页下载并审读 PAMS 2012 完整 10 页正文中的二次误差项技术引理**。
- **Python 独立验算摘要（[`verify_batch_10b.py`](../checks/verify_batch_10b.py) §1）**：
  - 精确有理数归一化断言：$\frac{1}{k!}\int_0^1 (1-t)^k t\,dt = \frac{1}{(k+2)!}$ 对 $k=0,1,2,3$ 成立；
  - $N \in \{500, 1000, 2000\}$ 裸主项相对误差随 $N$ 严格单调收敛（$N=2000$ 时 $k=0: 0.00302,\ k=1: 0.00531,\ k=2: 0.00734$）；
  - 扣除精确次主项 $-\frac{2\log(2\pi)}{\Gamma(k+2)}N^{k+1}$ 后，$N=2000$ 处零点振荡残差随 $k$ 严格骤降：`0.000659` ($k=0$) $>$ `0.000207` ($k=1$) $>$ `0.000014` ($k=2$)；
  - `cmath` 复数验证前 5 对 $\zeta$ 零点项量级与 $O(N^{3/2})$ 一致，并实证纯素数权缺失差值达 $1.2024 \times \frac{4}{3}N^{3/2}$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 明确限定 $N \ge 2$ 及 RH 前提；
  - `log_and_boundary_terms`: `PASS` — 主项 $N^2/2$、零点项 $O(N^{3/2})$ 与 $O(N\log^3 N)$ 余项层次清晰，已补充次主边界项 $-\frac{2\log(2\pi)}{\Gamma(k+2)}N^{k+1}$ 数值验证；
  - `sign_and_parity`: `CAVEAT` — 必须使用含素数幂的 von Mangoldt 卷积 $R(n)$，剔除素数幂会产生 $O(N^{3/2})$ 偏置；
  - `effectiveness_clarity`: `CAVEAT` — $O(N\log^3 N)$ 隐含常数非有效；
  - `circularity_hidden_assumptions`: `PASS` — RH 依赖显式声明无隐藏假设；
  - `scaling_edge_cases`: `PASS` — $N \to \infty$ 与 $k=0,1,2$ 标度律精确自洽；
  - `citation_and_errata`: `PASS` — PAMS 140 (2012) 正式发表版与 `arXiv:1011.3198v1` 一致（OpenAlex 标注在线优先年份 2011）；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_10b.py`](../checks/verify_batch_10b.py) §1 全部断言通过。

## 7. L3 正文与源码获取指引

- arXiv 主页与 LaTeX 源码：`https://arxiv.org/abs/1011.3198` · `https://arxiv.org/e-print/1011.3198` · `https://arxiv.org/pdf/1011.3198.pdf`
- PAMS 正式出版页：`https://doi.org/10.1090/s0002-9939-2011-10957-2`
- 关联文献：[`hardy-littlewood-1923-partitio-iii`](./hardy-littlewood-1923-partitio-iii.md) · [`pintz-2018-explicit-formula-goldbach`](./pintz-2018-explicit-formula-goldbach.md)
- **版权红线说明**：本仓严格遵守非营利公益学术边界，绝不镜像原文 PDF/TeX，仅保存官方指针与独立验算记录。
