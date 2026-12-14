# 超平方根素因子对奇偶改权的检验（`bai-2026-super-sqrt-parity-reweighting-iii`）

## 1. 元信息与适用定位

- **规范 ID**：`bai-2026-super-sqrt-parity-reweighting-iii`
- **轨道 / 类型**：`frontier` / `preprint`（中文独立研究稿 **Paper III**，`III.tex` 共 224 行）
- **作者与出处**：Mengruan Bai（白梦阮），Independent Research Archive (`bmryggdrasil/goldbach-research`；联系邮箱：`zhuyf58@mail2.sysu.edu.cn`；稿件日期 2026-12-14）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（**二元哥德巴赫猜想仍完全开放，且一般可调奇偶改权族尚未被整体排除**；固定大偶数 $H$，在单标记合数端 $m$ 与含超平方根素因子 $q \in (H^\beta, 2H^\beta]$（$1/2 < \beta < 17/33$）的合数端 $n = H - m$ 上定义双合数奇偶检验量 $T_\beta(\omega)$，结合 Bettin–Chandee (`arXiv:1502.00769` Thm 1) 三线性 Kloosterman 分式界、Dickman 函数导数 $t\rho'(t) = -\rho(t-1)$ 与显式保留的特征和假设 `III:input`，推导出硬截断改权模型 $\omega_0 = 1 - \lambda(n)\lambda(m)R_Z(n)$ 必须支付至少 $H\exp(-(1-\beta+o(1))u\log u)$ 的修补费用，并在 $\beta = 0.514$ 处用精确有理间距 $1/1000 > 0.0003$ 排除了特定半长补偿方案 `[C]`；**关键边界**：**Paper III 无 Lean 4 形式化**，核心三线性与特征和归约及内部假设 `III:input`/`III:repair` 全为未评审纸笔推导，双合数切片不直接统计素数对，且强制费用小于任意对数负幂）
- **核心假设**：分层假设（`conditional-other` + `grh`）：§§1–4 定理 `III:cost` **不预设 GRH**（改用 Landau–Page 规避周期权 $W(n)$），但显式保留来自内部稿 `[Z, §§2–3]` 的特征和与大筛假设 `III:input` 及 Bettin–Chandee (`arXiv:1502.00769` Thm 1)；§5 推论在大多数中心上额外依赖基于 Dirichlet 无零前提的内部补偿构造 `[C]` 与预算假设 `III:repair`（`[C],[L]`）；起算点**非有效**（`constants_effective: false`）
- **关联本仓障碍与模块**：`B04-eh-parity-shrink`、`B05-pan-double-moebius-region-Q`、`B13-kloosterman-fractions-and-level-gt-half` · `KloostermanDispersionKit`、`DickmanBuchstabDualityKit`、`MoebiusDivisorComplementKit`、`SmoothMoebiusKit`；核心对照 [`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md)（纠正 `VERIFICATION.md` 表格归属误植）、[`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md)、[`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) 与 [`friedlander-iwaniec-1985-incomplete-kloosterman`](./friedlander-iwaniec-1985-incomplete-kloosterman.md)

## 2. 核心问题与一页导读

为检验各种绕开奇偶性障碍的“再加权模型”（即在固定偶数 $H$ 的真实整数对 $(n, m)$，$n + m = H$ 上构造非负权 $\omega(n, m)$ 以模拟或抵消 $\lambda(n)\lambda(m)$ 符号），Paper III 提出了一项**双合数超平方根切片检验**：
- 在 $m$ 端取唯一小标记权 $D_1(m) = \sum_{V < b \le V^2,\, b\nmid H} (\log b)\mathbf{1}_{S_Y(m)=b}$（其中 $V = \exp(\sqrt{L}/\ell^3), Y = V^2$）；
- 在 $n$ 端要求含有唯一超平方根素因子 $q \in \mathcal{Q} = (H^\beta, 2H^\beta]\cap\{q\in\mathbb{P} : q\nmid H\}$，其中固定 $1/2 < \beta < 17/33$（唯一性由 $\beta > 1/2$ 免费保证）；
- 定义周期加权奇偶读数 $T_\beta(\omega) = \sum_{n\in\mathcal{N}} W(n) D_1(m)\lambda(m)\omega(n, m)$，比较真实单位表 $\omega = 1$ 与硬截断表 $\omega_0(n, m) = 1 - \lambda(n)\lambda(m)R_Z(n)$（$Z = H^{1/u},\ u = \ell^3$）。

关键发现是：真实读数 $T_\beta(1)$ 因 Bettin–Chandee 三线性 Kloosterman 界而在单个 $H$ 上达到次指数相消 $H\exp(-cL^{1/4})$；而硬截断差值 $\omega_0 - 1$ 在 $n = qj$ 上把 $q$ 素因子的负号翻转为 $+\lambda(j)R_Z(j)$，由 Dickman 导数产生**负号主项** $-H\exp(-(1-\beta+o(1))u\log u)$。由于 $1 - \beta < 1/2$，任何只在平方根以内（$d \le \sqrt{H}$）作半长补偿的指定方案 `[C]` 若未能命中超平方根窄带 $\beta = 0.514$，其对 $T_{0.514}$ 的修补量 $\exp(-(0.5-o(1))u\log u)$ 将远小于硬截断暴露出的 $0.486$ 级信号。

## 3. 核心定理、边界与定量结果

以下全部陈述均直接核对自 `III.tex`（224 行）、`check_constants.py` 与 `VERIFICATION.md`：

- **Theorem `III:cost`（硬截断的必要补偿费用，不预设 GRH）**：对紧子区间内的 $1/2 < \beta < 17/33$，选定避开至多一枚导子 $\le P = \exp(\ell^{12})$ Landau–Page 例外二次特征的周期权 $W(n)$（$r \ge 11$ 时精确满足 $\sum_{a\bmod r} W(a)\chi_r(a) = \sum_{a\bmod r} W(a)\chi_r(H-a) = 0$），在显式特征和与大筛假设 `III:input`（引自内部稿 `[Z, §§2–3]`）及 Bettin–Chandee (`arXiv:1502.00769` Thm 1) 下，
  $$|T_\beta(1)| \ll H\exp(-cL^{1/4}), \qquad T_\beta(\omega_0) - T_\beta(1) = -H\exp\!\bigl(-(1 - \beta + o(1))u\log u\bigr).$$
  由此任何满足 $|T_\beta(\omega)| \le H\exp(-\ell^4)$ 的表 $\omega$ 必付出加权绝对修补费用
  $$\sum_{n\in\mathcal{N}} D_1(m)|\omega(n, m) - \omega_0(n, m)| \ge H\exp\!\bigl(-(1 - \beta + o(1))u\log u\bigr).$$
- **上限 $17/33$ 的来源（§3.1 三线性 Kloosterman 指数）**：对非对角不同素数 $a \ne b$ 及 $q \ne q'$，经 Poisson 求和转化为三线性 Kloosterman 分式和，调用 Bettin–Chandee 定理 1 得到相对 $X = H/B$ 的两项误差指数
  $$e_1(\beta) = \frac{33\beta - 17}{20}, \qquad e_2(\beta) = \frac{15\beta - 8}{8}.$$
  两者同时严格为负要求 $\beta < \min(17/33, 8/15) = 17/33 \approx 0.51515$；在特例 $\beta = 0.514$ 处，精确有理值分别为 $e_1(0.514) = -19/10000 = -0.0019 < 0$ 与 **$e_2(0.514) = -29/800 = -0.03625 < 0$**。
- **§5 推论（特定半长补偿方案 `[C]` 在 $\beta = 0.514$ 处的暴露）**：在内部稿 `[C]` 构造存在的绝大多数中心（使用 Dirichlet 无零前提），附加非单位行预算假设 `III:repair`（逐点改变量 $\le \exp(-(0.5 - o(1))u\log u)$，引自 `[C]` 与 `[L]`）及单位行 `[C, §7]` 的四类显式因子形状（中心集合 $\{0.18, 0.19, 0.20, 0.21, 0.22\}$ 及其交叉对 $(1+y-x)/2 \in \{0.505, 0.510, 0.515, 0.520\}$、三因子 $1/3, 2/3$、五因子消元 $\ge 0.57$、固定一枚四因子消元 $\ge 0.52$）：
  - 所有单位行大素数指数轴与 $\beta = 0.514$ 的精确最小距离为 **$1/1000 = 0.001 > 0.0003$**（最近轴为 $0.515$），故单位行完全脱靶；
  - 因 $1 - 0.514 = 0.486 < 0.5$，非单位行补偿被指数级压制，得到 $T_{0.514}(\widetilde{\omega}) = -H\exp(-(0.486 + o(1))u\log u)$。
- **机器检查范围分层**：**Paper III 没有任何 Lean 4 形式化文件**；仅有 `check_constants.py` 第 62–73 行的精确 `Fraction` 支撑间距算术检验（已由 [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §10 独立复现并扩展）。

## 4. 关键方法机制与本仓工具库衔接

1. **三线性 Kloosterman 分式实现单偶数超平方根突破（§3）**：通过 $m = bh$ 归组与 $h$ 端 Cauchy–Schwarz，将不同素数 $a \ne b$ 的同余耦合 $bq'j \equiv -H(a-b) \pmod{aq}$ 经 Poisson 求和精确化为 Bettin–Chandee (`arXiv:1502.00769` Thm 1) 的三线性 Kloosterman 形式，全程**不对偶数 $H$ 取平均**，直接在固定 $H$ 上把素因子尺度推过 $H^{1/2}$ 至 $H^{17/33-\varepsilon}$。
2. **Dickman 导数与负号主项提取（§4.2）**：借助有序分解与积分恒等式 $t\rho'(t) = -\rho(t-1)$，将粗糙 Liouville 和 $\sum_{j\in\mathcal{J}} \lambda(j)R_Z(j)$ 化为 $-\int_{\mathcal{J}} \rho(\frac{\log x}{\log Z} - 1)\frac{\mathrm{d}x}{\log x}$ 的严格负主项，并由迭代上下界给出 $\log\rho(t_0) = -(1+o(1))t_0\log t_0$，精准锚定指数 $1 - \beta$。
3. **跨稿勘误核查与本仓衔接**：本轮核查发现 `VERIFICATION.md` 第 55 行将 Bettin–Chandee 误列为英文稿 Paper B 的外部依赖（实际 Paper B 仅用 Lichtman `2309.08522` + 自证四阶 Kloosterman 矩），真正系统调用 Bettin–Chandee 定理 1 的正是本篇 **Paper III**；方法直接对接本仓 `B13-kloosterman-fractions-and-level-gt-half` 及 `KloostermanDispersionKit`、`DickmanBuchstabDualityKit`、`MoebiusDivisorComplementKit` 与 `SmoothMoebiusKit`。

## 5. 已知勘误、边界局限与排雷警示

1. **【未排除一般可调权族，不直接数素数对，二元哥猜仍完全开放】**：作者在 §1 与 §6 反复诚实界定：(a) 切片 $(n, m)$ 两端均为合数，检验本身不触及任一真素数位置；(b) 若改权方案把补偿质量改放到 $\log_H q$ 靠近 $0.514$ 的位置，§5 的形状脱靶论证即告失效；(c) 式 `III:fee` 强迫的绝对费用 $H\exp(-(1-\beta+o(1))u\log u)$ 甚至小于 $H L^{-A}$（任意固定 $A > 0$），无法单独与固定正比例的总预算形成矛盾；(d) §6 还区分了全位置改权 $\omega = 1 - \delta\lambda(n)\lambda(m)$ 与内部稿 `[F]` 的半长 Möbius 联合检验，说明两者均未将改权表转化为真实整数反例。
2. **【无 Lean 形式化且深度依赖未公开内部稿 `[Z],[C],[L],[F]`】**：Theorem `III:cost` 显式依赖内部稿 `[Z, §§2–3]` 的特征和与乘性大筛假设 `III:input`，§5 推论进一步依赖内部稿 `[C]`（含 Dirichlet 无零前提且仅在绝大多数中心成立）与 `[L]` 的预算假设 `III:repair`。这些内部稿及 §3–4 的三线性分部积分/移线细节均未经独立同行评审，亦无 Lean 形式化。
3. **【精确有理指数核对警示】**：在 $\beta = 0.514 = 257/500$ 处，第二项 Bettin–Chandee 指数 $(15\beta - 8)/8 = (7.71 - 8)/8 = -0.29/8 = -29/800 = -0.03625$（引用或复算时切勿误写为 $-29/8000$）；第一项指数 $(33\beta - 17)/20 = -19/10000 = -0.0019$。
4. **【起算点非有效】**：Landau–Page 异常特征规避及 Dickman 渐近中的 $o(1)$ 均未给出有效数值起点 $H_0$。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 11B 独立稿核查（`III.tex` 全文 224 行 + `check_constants.py` lines 62–73 + `scope.tex` + `VERIFICATION.md` 逐行审计 + [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §10 独立验算）
- **核查范围声明**：本次核查逐行审读了 `III.tex` 全部 6 节源码、`check_constants.py` Paper III 段与 `VERIFICATION.md` / `scope.tex`，并用纯标准库 `fractions.Fraction` 独立复证了 Bettin–Chandee 相对指数精确有理值、单位行四类因子形状的全部支撑轴与 $\beta = 0.514$ 的精确间距、以及周期权 $W(n)$ 在有限素数模下的二次特征正交性；**Paper III 无 Lean 源码，且本次核查未对 §3 三线性相位分部积分、§4 移线与 Dickman 误差或未公开内部稿 `[Z],[C],[L],[F]` 完成同行审稿级证明复核**。
- **Python 独立验算摘要（[`verify_batch_11b.py`](../checks/verify_batch_11b.py) `check_10_bai_paper_iii`，11 组断言全过）**：
  - 区间与 Bettin–Chandee 精确指数：确认 $1/2 < 514/1000 < 17/33 < 8/15$；精确核得 $(33\cdot 514/1000 - 17)/20 = -19/10000 < 0$ 与 $(15\cdot 514/1000 - 8)/8 = -29/800 < 0$（同步纠正草稿笔记中易混的 $-29/8000$ 笔误）；
  - 领先指数对比：$1 - 514/1000 = 243/500 = 0.486 < 1/2$，确保硬截断信号严格压倒非单位行 $0.5$ 级预算；
  - 单位行精确支撑间距：在全部 5 个中心 $\{18/100, \dots, 22/100\}$ 上穷举三因子 $\{1/3, 2/3\}$、五因子消元 $1 - x - y$、四因子对 $(1 - x - y)/2$ 与交叉消元 $(1 + y - x)/2$（以及补充 $(1 - x - r), (1 - y - r)$）及单中心四因子 $(1 - x)/3$ 与 $2(1 - x)/3$，精确确认最小距离 $\min |p - 514/1000| = 1/1000 > 3/10000$（最近点 $515/1000$）；
  - 周期权正交恒等式：在 $r \in \{11, 13, 17, 19\}$ 与全部 $H \not\equiv 0 \pmod r$ 上精确验证 $W(n) \in [0, 2]$、$W(n) = W(H-n)$、$\sum_{a\bmod r} W(a)\chi_r(a) = \sum_{a\bmod r} W(a)\chi_r(H-a) = 0$ 及 $c_W > 0$。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 清晰分层 §§1–4（固定 $H$、不预设 GRH）与 §5（大多数中心、依赖 GRH 构造 `[C]`）的量词范围；
  - `log_and_boundary_terms`: `PASS` — 三线性指数 $(33\beta-17)/20, (15\beta-8)/8$、Dickman 导数指数 $1-\beta$ 与支撑间距 $1/1000 > 0.0003$ 核算精确；
  - `sign_and_parity`: `PASS` — 明确限定为双合数切片检验，§6 主动澄清不排除一般可调权族也不直接数素数对；
  - `effectiveness_clarity`: `PASS` — Landau–Page 例外特征规避与非有效渐近表述诚实清晰；
  - `circularity_hidden_assumptions`: `CAVEAT` — 显式保留引自未公开内部稿 `[Z],[C],[L]` 的假设 `III:input` 与 `III:repair`，且 §5 依赖 Dirichlet 无零前提；
  - `scaling_edge_cases`: `PASS` — 正确验证 $\beta > 1/2$ 保证超平方根素因子 $q$ 唯一性、$r \mid H$ 退化分支与倍长窗宽 $(\log 2)/L$；
  - `citation_and_errata`: `CAVEAT` — 未同行评审独立研究稿，关键外部输入指向内部稿 `[Z],[C],[L],[F]`，且 `VERIFICATION.md` 表格曾将 Bettin–Chandee 误归给 Paper B；
  - `empirical_or_formal_check`: `CAVEAT` — [`verify_batch_11b.py`](../checks/verify_batch_11b.py) §10（11 组断言）与 `check_constants.py` 间距核验全过，但 Paper III 全篇无 Lean 形式化。

## 7. L3 正文与源码获取指引

- 公开归档源码、PDF 与算术核验脚本：`https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/III.tex` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/papers/chinese/paper-III.pdf` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/verification/python/check_constants.py` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/tex/goldbach-1214/scope.tex` · `https://github.com/bmryggdrasil/goldbach-research/blob/main/VERIFICATION.md`
- 本仓 L1 索引与验算脚本：[`bai-2026-super-sqrt-parity-reweighting-iii.json`](../index.d/bai-2026-super-sqrt-parity-reweighting-iii.json) · [`verify_batch_11b.py`](../checks/verify_batch_11b.py)
- 上下游关联文献：[`bai-2026-same-quotient-parity-overlap-i`](./bai-2026-same-quotient-parity-overlap-i.md) · [`bai-2026-fixed-even-reverse-correlation-ii`](./bai-2026-fixed-even-reverse-correlation-ii.md) · [`bai-2026-unconditional-forcing-goldbach`](./bai-2026-unconditional-forcing-goldbach.md) · [`deshouillers-iwaniec-1982-kloosterman`](./deshouillers-iwaniec-1982-kloosterman.md) · [`friedlander-iwaniec-1985-incomplete-kloosterman`](./friedlander-iwaniec-1985-incomplete-kloosterman.md)
- **版权红线说明**：本仓坚持严格非营利公益学术边界，绝不镜像原稿 PDF 或 TeX 源码，仅保存独立撰写的诚实核查摘要、公开归档指针与独立复算代码。
