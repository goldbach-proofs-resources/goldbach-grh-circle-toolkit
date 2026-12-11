# Le crible d'Eratosthène et le théorème de Goldbach (`brun-1920-crible-goldbach`)

## 1. 元信息与适用定位

- **规范 ID**：`brun-1920-crible-goldbach`
- **轨道 / 类型**：`classic` / `journal_paper`（法文历史奠基论文）
- **作者与出处**：Viggo Brun，*Videnskapsselskapets Skrifter. I. Mat.-naturv. Klasse* (Kristiania), 1920, No. 3, 1–36（1919 年 1 月报告，[`JFM 47.0162.02`](https://zbmath.org/47.0162.02)）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（现代组合筛法开山之作，奇偶截断 Möbius 恒等式与布朗常数收敛性完全严谨；其 $9+9$ 哥猜结论与孪生素数上界常数已分别被陈景润 1973 与 Selberg/Wu 定量超越）
- **核心假设**：无条件（`unconditional`），原论文以渐近充分大偶数陈述（`constants_effective: false`，但方法纯初等而原则上可有效化）
- **关联本仓障碍与模块**：[`B01-rough-pigeonhole`](../../route_barriers_2026.json) · [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean)、[`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean)

## 2. 核心问题与一页导读

自古希腊埃拉托斯特尼筛法诞生两千余年以来，Legendre 形式的精确容斥公式 $\sum_{d \mid \gcd(n, P(z))} \mu(d)$ 因项数达 $2^{\pi(z)}$ 而陷入「余项组合爆炸」困境，长期无法推导出关于哥德巴赫猜想或孪生素数的任何非平凡定理。Viggo Brun (1920) 的革命性洞见在于**放弃精确容斥，改为按素因子个数 $\omega(d)$ 的奇偶深度截断**（进一步演化为分段几何区间的 Brun 组合筛）：在指数级大幅削减筛权重支撑项数、压制余项爆炸的同时，仍保持严格的单边上下界。借此，Brun 首次在数学史上无条件证明了每个充分大偶数均为两个至多 $9$ 个素因子之积的和（$2N = P_9 + P_9$），并给出孪生素数上界 $\pi_2(x) \ll x(\log\log x)^2 / (\log x)^2$，从而证明全体孪生素数倒数之和收敛于有限值——**布朗常数 $B_2 \approx 1.90216058$**。

## 3. 可复用定理与引理清单

- **Brun 纯筛奇偶截断恒等式（Combinatorial Möbius Truncation）**：对任意正整数 $n \ge 1$ 及任意整数 $r \ge 1$，记 $\omega(d)$ 为 $d$ 的互异素因子个数，则
  $$\sum_{\substack{d \mid n \\ \omega(d) \le 2r - 1}} \mu(d) \;\le\; \mathbf{1}_{n = 1} \;\le\; \sum_{\substack{d \mid n \\ \omega(d) \le 2r}} \mu(d).$$
  事实上，对 $n > 1$（$k = \omega(n) \ge 1$），截断和有精确的二项式闭合公式：
  $$\sum_{j=0}^{m} (-1)^j \binom{k}{j} = (-1)^m \binom{k - 1}{m},$$
  因此偶数深度 $m = 2r$ 恒非负（给出上界筛权 $\lambda^+$），奇数深度 $m = 2r - 1$ 恒非正（给出下界筛权 $\lambda^-$）。
- **Brun $9+9$ 哥德巴赫定理**：对每个充分大偶数 $2N$，存在整数 $a, b \ge 2$ 满足 $2N = a + b$ 且 $\Omega(a) \le 9,\; \Omega(b) \le 9$（记为 $2N = P_9 + P_9$）。
- **孪生素数上界与布朗常数收敛性**：
  $$\pi_2(x) = \#\{p \le x : p + 2 \text{ prime}\} \ll \frac{x (\log\log x)^2}{(\log x)^2},$$
  由分部求和立得
  $$B_2 = \sum_{\substack{p,\; p+2 \text{ prime}}} \left(\frac{1}{p} + \frac{1}{p+2}\right) = \left(\frac{1}{3}+\frac{1}{5}\right) + \left(\frac{1}{5}+\frac{1}{7}\right) + \left(\frac{1}{11}+\frac{1}{13}\right) + \cdots < \infty.$$

## 4. 核心证明思路与形式化切入点

1. **从精确容斥到分层组合截断**：Brun 纯筛直接截断 $\omega(d) \le t$，在主项相对误差与余项项数 $\sum_{j \le t} \binom{\pi(z)}{j}$ 间权衡；为压低哥猜中的素因子数，Brun 进一步把筛选素数划分为若干递降区间 $P_1, P_2, \dots, P_h$，对每段施加不同的截断深度（即现代 **Brun 组合筛**，详见 [`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md) Ch. 2 与 [`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md) Ch. 6），从而将筛限 $z$ 推至 $N^{c}$ 级别并得 $9+9$。
2. **向现代筛法与本仓 Lean 4 模块的演进**：
   - 在上界筛方面，Selberg $\Lambda^2$ 筛与 Rosser–Iwaniec 线性筛在常数与去除 $(\log\log x)^2$ 因子上全面超越 Brun 筛；本仓 [`SelbergSieveKit`](../../../lean/GoldbachCircleToolkit/SelbergSieveKit.lean) 已在纯 Mathlib 中形式化 `BoundingSieve.IsUpperMoebius` 与二维对筛（`pairSiftedSum`），[`TwinBound`](../../../lean/GoldbachCircleToolkit/TwinBound.lean) 形式化了孪生素数型上界框架；
   - 在哥德巴赫近似谱系上，Brun (1920, $9+9$) 开启了经 Rademacher ($7+7$)、Estermann ($6+6$)、Buchstab ($4+4$)、[`renyi-1948-goldbach-one-plus-c`](./renyi-1948-goldbach-one-plus-c.md) ($1+c$)、[`bombieri-1965-large-sieve`](./bombieri-1965-large-sieve.md) 直至 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md) ($1+2$) 与 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 的百年主线。
3. **形式化切入点**：Brun 截断不等式 $\sum_{j=0}^{m} (-1)^j \binom{k}{j} = (-1)^m \binom{k-1}{m}$ 仅需 `Finset.sum_range_induction` 与 Pascal 恒等式即可在 Lean 4 中十余行完成零公理证明，是构建基本引理（fundamental lemma）最简洁的组合入口。

## 5. 已知勘误、边界局限与排雷警示

- **奇偶性障碍（[`B01-rough-pigeonhole`](../../route_barriers_2026.json)）**：Brun 组合筛只使用同余密度 $\rho(p)/p$ 与余项控制，完全受制于 Selberg 奇偶性壁垒——无法区分具有奇数个或偶数个大素因子的整数，故永远不能单独导出 $1+1$ 二元哥猜或无穷多孪生素数。
- **定量超越关系**：在 $(a,b)$-哥德巴赫问题上已被 [`chen-1973-large-even-integer`](./chen-1973-large-even-integer.md)（$1+2$）超越；在孪生素数上界上已被 Selberg 筛及 [`wu-2004-chen-double-sieve`](./wu-2004-chen-double-sieve.md) 消除 $(\log\log x)^2$ 损失并大幅收紧常数。
- **布朗常数 $B_2$ 的重复素数 $5$ 口径**：$5$ 同时属于 $(3, 5)$ 与 $(5, 7)$ 两对孪生素数。文献标准 $B_2 \approx 1.9021605831$ 按对累加故 $1/5$ 计入两次；若要求对互异素数求和则须减去 $0.2$（约 $1.70216058$）。
- **版权红线**：本仓严格恪守非营利学术导航定位，绝不镜像或托管历史扫描 PDF，仅维护独立推导的核查笔记与官方书目指针。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6A 经典支柱独立纸笔与计算核查（`JFM 47.0162.02` + [`verify_batch_6a.py`](../checks/verify_batch_6a.py) §1 独立断言）
- **核查范围声明**：本次核查基于 `JFM 47.0162.02` 官方书目元信息、现代权威筛法专著（Halberstam–Richert Ch. 2 与 Friedlander–Iwaniec *Opera de Cribro* Ch. 6）的定理复述，以及对核心组合恒等式与数值常数的独立纸笔推导与 Python 逐项断言验证，未对 1920 年挪威科学院原始法文扫描件执行逐页 OCR。
- **Python 独立验证结果（[`verify_batch_6a.py`](../checks/verify_batch_6a.py) `[PASS 1]`）**：
  - **Brun 奇偶截断精确验证**：对全体 $1 \le n \le 5000$ 与 $r \in \{1, 2, 3\}$，直接枚举 $n$ 的全体约数校验 $\sum_{d \mid n, \omega(d) \le 2r} \mu(d) \ge \mathbf{1}_{n=1} \ge \sum_{d \mid n, \omega(d) \le 2r-1} \mu(d)$ 全部精确成立，且对所有 $n > 1$ 与二项式闭合式 $(-1)^m \binom{\omega(n)-1}{m}$ 零误差一致；
  - **孪生素数倒数部分和校验**：截至 $100{,}000$ 共有精确 `1224` 对孪生素数，按对累加部分和 $B_2(10^5) = 1.67279958 < 1.90216058$（去重 $1/5$ 后互异素数和为 $1.47279958$，差值精确为 $0.2$）；
  - **$P_9 + P_9$ 经验核验**：在全体偶数 $4 \le 2N \le 20{,}000$ 上均显式验证存在 $2N = p + m$（$m \ge 2,\; \Omega(m) \le 9$），从而 $P_9 + P_9$ 零例外成立。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 组合截断不等式对一切正整数 $n \ge 1$ 与任意深度 $r \ge 1$ 无条件成立；
  - `log_and_boundary_terms`: `PASS` — 孪生素数上界 $x(\log\log x)^2 / (\log x)^2$ 足以保证由分部求和导出级数绝对收敛；
  - `sign_and_parity`: `CAVEAT` — 精确利用正负交替截断构造上下界筛权，但受 `B01` 奇偶性壁垒限制无法推进至 $1+1$；
  - `effectiveness_clarity`: `CAVEAT` — 纯初等方法原则上有效（无 Siegel 零点依赖），但 1920 原文以非显式大偶数阈值陈述；
  - `circularity_hidden_assumptions`: `PASS` — 完全无条件、零循环依赖；
  - `scaling_edge_cases`: `PASS` — 核对 $n=1$ 边界与孪生素数 $p=5$ 重复口径无歧义；
  - `citation_and_errata`: `PASS` — `JFM 47.0162.02` 与 1919 报告 / 1920 刊印年份清晰核清；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_6a.py` §1 全部非平凡断言零误差通过。

## 7. L3 正文与源码获取指引

- 官方历史书目索引（zbMATH / JFM）：`https://zbmath.org/47.0162.02`
- 现代标准精读替代本：H. Halberstam & H.-E. Richert, *Sieve Methods* (1974), Chapter 2（[`halberstam-richert-1974-sieve-methods`](./halberstam-richert-1974-sieve-methods.md)）；J. B. Friedlander & H. Iwaniec, *Opera de Cribro* (2010), Chapter 6（[`friedlander-iwaniec-2010-opera-de-cribro`](./friedlander-iwaniec-2010-opera-de-cribro.md)）。
- 版权提示：请通过机构图书馆或合法数字档案馆查阅原文，本仓仅提供非营利学术导航与验证笔记。
