# The general sieve-method and its place in prime number theory (`selberg-1950-general-sieve-parity`)

## 1. 元信息与适用定位

- **规范 ID**：`selberg-1950-general-sieve-parity`
- **轨道 / 类型**：`classic` / `book_chapter`（ICM 1950 大会报告，载于会议录第一卷）
- **作者与出处**：Atle Selberg，*Proceedings of the International Congress of Mathematicians (Cambridge, Mass., 1950)*, Vol. 1, AMS (1952), 286–292
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（筛法奇偶性障碍的诞生地；$1 \pm \lambda(n)$ 奇偶孪生构造与精确同余抵消机制完全成立并经独立数值检验，注意事项为 1950 宣讲 / 1952 出版年份之别、原文属纲领性 ICM 综述未附完整筛函数证明，且无独立 DOI/OpenAlex 条目）
- **核心假设**：无条件（`unconditional`）；纲领性综述未给出显式数值常数（`constants_effective: false`）
- **关联本仓障碍与模块**：`B01-rough-pigeonhole`、`B03-gpy-symmetric-truncation`、`B04-eh-parity-shrink` · `SelbergSieveKit`、`SelbergSieveWheelKit`、`FiniteSelbergKernelKit`、`RamareParityIdentityKit`、`PARITY_BARRIERS_AND_2026_ROUTES`

## 2. 核心问题与一页导读

1947 年创立 $\Lambda^2$ 上界筛（见 [`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md)）后，Atle Selberg 在 1950 年剑桥国际数学家大会的七页特邀报告中系统阐述了「一般筛法」在素数理论中的位置与极限。这篇短文最深远的遗产，是**首次明确揭示并构造出著名的 Selberg 奇偶性障碍（parity problem）**：只要一个筛法仅仅利用待筛序列 $\mathcal{A}$ 在等差数列（整除条件 $d \mid n$）上的主项估计 $\sum_{n \le X,\, d \mid n} a(n) = g(d) X + r_d$，而不输入能够区分素因子个数 $\Omega(n)$ 奇偶性的额外双线性或解析信息，它就**原则上无法区分素数（$\Omega(n) = 1$）与两素数之积（$\Omega(n) = 2$）**。

Selberg 用两行极其精炼的反例序列 $a^+(n) = 1 + \lambda(n)$ 与 $a^-(n) = 1 - \lambda(n)$（其中 $\lambda(n) = (-1)^{\Omega(n)}$ 为 Liouville 函数）一锤定音：这两条非负序列对任意模 $d$ 的同余和几乎完全一致（相对误差 $o(1)$），但在素数上分别恒取 $0$ 与 $2$。由此直接判定：**单靠经典筛法本身绝不可能证明二元哥德巴赫猜想或孪生素数猜想**，至多只能导出常数倍数 $2$ 的上界（如 Brun–Titchmarsh）以及 $P_2$（至多两个素因子）级别的殆素数下界。

## 3. 核心定理、边界与定量结果

- **一般筛法抽象框架**：给定非负权序列 $\{a(n)\}_{n \le X}$ 与整除同余条件 $\sum_{n \le X,\, d \mid n} a(n) = \frac{X}{d} + r(d)$（或更一般的乘性密度 $g(d)X + r(d)$），考察筛后和 $S(\mathcal{A}, \mathcal{P}, z) = \sum_{n \le X,\, (n, P(z)) = 1} a(n)$。通过构造满足上界条件 $\sum_{d \mid n} \lambda_d^+ \ge \mathbf{1}_{n=1}$ 或下界条件 $\sum_{d \mid n} \lambda_d^- \le \mathbf{1}_{n=1}$ 且支集截断在 $d \le D$ 的筛权，任何一般筛法都只能通过 $\sum_{d \le D} \lambda_d^{\pm} \frac{X}{d}$ 观测原序列。
- **Selberg 奇偶孪生反例（Parity Problem 核心构造）**：取 Liouville 函数 $\lambda(n) = (-1)^{\Omega(n)}$，定义两条非负权序列
  $$a^+(n) = 1 + \lambda(n) \in \{0, 2\}, \qquad a^-(n) = 1 - \lambda(n) \in \{0, 2\}.$$
  1. **同余不可区分性**：由 $\lambda$ 的完全乘性 $\lambda(dm) = \lambda(d)\lambda(m)$ 与素数定理等价式 $L(y) = \sum_{m \le y} \lambda(m) = o(y)$，对任意 $d \ge 1$ 精确有
     $$\sum_{\substack{n \le X \\ d \mid n}} \bigl(a^+(n) - a^-(n)\bigr) = 2 \sum_{\substack{n \le X \\ d \mid n}} \lambda(n) = 2\lambda(d)\, L\!\left(\left\lfloor\frac{X}{d}\right\rfloor\right) = o\!\left(\frac{X}{d}\right).$$
     换言之，对一切 $d \le D$（甚至高达 $D = X^{1-\varepsilon}$，远超 Elliott–Halberstam 猜想范围），$a^+$ 与 $a^-$ 在所有线性筛同余输入上共享完全相同的主项 $\frac{X}{d}$ 与可忽略余项。
  2. **筛限处的极端分离**：取筛限 $z = \sqrt{X}$，则区间 $(1, X]$ 中满足 $(n, P(z)) = 1$ 的整数**恰为**素数 $p \in (\sqrt{X}, X]$。由于对一切素数 $\lambda(p) = -1$，故
     $$S(\mathcal{A}^+, \mathcal{P}, \sqrt{X}) = 0, \qquad S(\mathcal{A}^-, \mathcal{P}, \sqrt{X}) = 2\bigl(\pi(X) - \pi(\sqrt{X})\bigr),$$
     而在半素数 $n = pq$ 上恰巧完全反转（$a^+(pq) = 2,\; a^-(pq) = 0$）。
- **对线性筛主项函数的刚性锁死**：上述反例直接强制任何纯一维线性筛的下界函数在 $s \le 2$ 处必有 $f(s) = 0$（无法筛出非零素数下界），且上界函数在筛限处至少承受因子 $2$ 的奇偶损失（$F(2) = e^\gamma$，最终上界较素数真值多出经典因子 $2$）。

## 4. 关键方法机制与本仓工具库衔接

1. **奇偶性障碍的现代演进**：Selberg 1950 报告奠定了整个筛法极限理论的基石，随后经 Bombieri 渐近筛、[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) 与 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)（Ch. 16）系统化为严格的奇偶性不可突破定理；同时指明了绕开奇偶性障碍的三大经典出口：（a）引入双线性 Type-II 估计（如 Vinogradov / Friedlander–Iwaniec / Harman 筛）；（b）用陈氏转换（[`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)）把 $1+2$ 的三素数项转为对偶筛；（c）允许平移窗口的多维筛（Maynard–Tao）。
2. **与本仓障碍账本和 Lean 4 模块的直接衔接**：
   - `PARITY_BARRIERS_AND_2026_ROUTES` 与 `B01-rough-pigeonhole`、`B03-gpy-symmetric-truncation`、`B04-eh-parity-shrink` 直接以本文奇偶障碍作为哥猜路线的第一道排雷红线；
   - `SelbergSieveKit`、`SelbergSieveWheelKit`、`FiniteSelbergKernelKit` 形式化了 [`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md) 与本文框架下的 $\Lambda^2$ 上界筛核；
   - `RamareParityIdentityKit` 对应现代奇偶性恒等式与殆素数/素数权重拆分的工具化接口。

## 5. 已知勘误、边界局限与排雷警示

- **1950 宣讲 vs 1952 出版年份辨析**：Selberg 于 1950 年 8–9 月在剑桥（马萨诸塞州）ICM 宣讲此报告，但 AMS 出版的会议录 Vol. 1 正式印行年份为 `1952`（pp. 286–292），后重印于 *Atle Selberg Collected Papers*, Vol. I（Springer）。引用时应写清 ICM 1950 / 出版年 1952，避免误判为两篇不同论文。
- **勿过度夸大奇偶障碍的否决范围**：本文否决的是「仅凭无符号或同余均值输入 $\sum_{d \mid n} a(n)$ 直接分离素数」的纯筛法方案；若路线引入了真正非平凡的双线性指数和抵消、自守谱估计或 $L$-函数显式公式，则不在本文纯同余反例的封杀范围内——但任何声称「靠提升线性筛分布水平 $\theta \to 1$ 或调优 Selberg/GPY 单点权重直接证二元哥猜」的方案，都必撞本文奇偶墙（`B03` / `B04`）。
- **小尺度 Pólya 偏置警示**：在有限数值实验（如 $X \le 10^4$）中，由于 $L(y) = \sum_{m \le y} \lambda(m)$ 在 $y < 9.06 \times 10^8$ 上呈现 Pólya 负偏置，$a^+$ 与 $a^-$ 的同余相对差呈 $O((X/d)^{-1/2})$ 阶缓慢衰减，切勿因小 $X$ 处的非零差值误以为两者在大尺度下可被同余区分。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（ICM 1950 Vol. 1 书目核对 + *Opera de Cribro* Ch. 16 交叉核验 + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §1 独立断言）
- **核查范围声明**：本次核查基于 ICM 1950 会议录（Vol. 1, AMS 1952, pp. 286–292）权威书目信息、[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) 与 [`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md) 对 Selberg 奇偶孪生反例的交叉复核，以及纯标准库 Python 对 $a^\pm(n) = 1 \pm \lambda(n)$ 在 $n \le 10{,}000$ 上的全量精确计算；未对 1952 年印刷原件进行逐页扫描 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 1]`）**：
  - 在 $1 \le n \le 10{,}000$ 上逐项验证 $a^+(n), a^-(n) \in \{0, 2\}$ 且 $a^+(n) + a^-(n) = 2$；全部 `1,229` 个素数满足 $a^-(p) = 2,\; a^+(p) = 0$，全部半素数（$\Omega(n) = 2$，逾 `2,000` 个）精确反转满足 $a^+(n) = 2,\; a^-(n) = 0$；
  - 对全部模 $1 \le d \le 30$ 严格断言精确整数恒等式 $\sum_{n \le X,\, d \mid n} (a^+(n) - a^-(n)) = 2\lambda(d) L(\lfloor X/d \rfloor)$；在 $X = 10{,}000$ 处相对同余差最大值为 `0.0924`（全部满足 $< 2.2 / \sqrt{X/d}$ 且严格小于 $X = 1{,}000$ 对应最大差），在 $d = 1$ 处相对差仅 `0.0188`；
  - 在筛限 $z = \sqrt{X} = 100$（筛去全部 `25` 个小素数）下对 $n \in (1, 10000]$ 精确筛出全部 `1,204` 个素数，测得 $S(a^+, 100) = 0$ 而 $S(a^-, 100) = 2408 = 2 \times 1204$，直观复现 Selberg 奇偶性极端分离。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — $1 \pm \lambda(n)$ 构造对一切 $d$ 的同余误差恒等式完全精确；
  - `log_and_boundary_terms`: `PASS` — 筛限 $z = \sqrt{X}$ 与 $n = 1$ 端点处理清晰无误；
  - `sign_and_parity`: `PASS` — 奇偶孪生反例精确刻画 $\Omega(n)$ 奇偶分离机制；
  - `effectiveness_clarity`: `CAVEAT` — 1950 ICM 纲领性报告未给出显式数值筛函数常数；
  - `circularity_hidden_assumptions`: `PASS` — 仅依赖素数定理等价式 $L(y) = o(y)$，无隐含假设；
  - `scaling_edge_cases`: `PASS` — 验证 $d \le 30$ 尺度衰减与 $z = \sqrt{X}$ 边界行为；
  - `citation_and_errata`: `CAVEAT` — 存在 1950 宣讲年与 1952 出版年之别，且原会议录文章无独立 DOI/OpenAlex 条目；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §1 全部非平凡断言精确通过。

## 7. L3 正文与源码获取指引

- 国际数学联盟（IMU）官方 ICM 会议录档案门户：`https://www.mathunion.org/icm/proceedings`（ICM 1950 Cambridge, Mass. Vol. 1, AMS 1952, pp. 286–292）
- 重印文集书目：*Atle Selberg Collected Papers*, Vol. I (Springer, 1989)
- 关联文献：[`selberg-1947-elementary-sieve`](./selberg-1947-elementary-sieve.md) · [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) · [`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方档案门户指针，绝不镜像原 PDF。
