# Prime numbers and powers of two (`linnik-1951-primes-powers-two`)

## 1. 元信息与适用定位

- **规范 ID**：`linnik-1951-primes-powers-two`
- **轨道 / 类型**：`classic` / `journal_paper`（俄文经典奠基论文，原题 *Простые числа и степени двойки*）
- **作者与出处**：Yu. V. Linnik，*Trudy Matematicheskogo Instituta imeni V. A. Steklova* 38 (1951), 152–169
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（哥德巴赫–林尼克问题的开山奠基之作，首次在 GRH 下证明 $2N = p_1 + p_2 + 2^{v_1} + \dots + 2^{v_K}$；注意事项为依赖 GRH、常数 $K$ 非显式，且两年后已被 [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) 去条件化、现代纪录已压缩至 $K=6$（GRH）与 $K=8$（无条件））
- **核心假设**：广义黎曼猜想（`grh`）；存在性常数 $K$ 非显式（`constants_effective: false`）
- **关联本仓障碍与模块**：`B09-grh-pointwise-single-log-gap` · `LINNIK_GRH_ROADMAP`、`LinnikMechanism2Mod3Kit`、`LinnikZeroDiagMajorantKit`、`RieszLinnikGRHKit`、`TruncatedLinnikDirichletKit`

## 2. 核心问题与一页导读

在二元哥德巴赫猜想 $2N = p_1 + p_2$ 中，即使假定广义黎曼猜想（GRH），Hardy–Littlewood 圆法在主弧与次弧拼合时仍面临经典单对数逐点缺口（`B09-grh-pointwise-single-log-gap`）：仅凭两个素数的指数和 $S(\alpha)^2$ 无法在次弧上压制积分误差。1951 年，Yu. V. Linnik 在斯捷克洛夫数学研究所集刊的这篇 18 页开创性论文中提出了后来以他命名的**哥德巴赫–林尼克问题**：既然直接加第三个素数（Vinogradov 三素数定理）成本过高，能否仅在两素数之和上附加**固定个数 $K$ 个极稀疏的 $2$ 的幂**，即
$$2N = p_1 + p_2 + 2^{v_1} + 2^{v_2} + \dots + 2^{v_K},$$
以极小密度的二进制平移填平二元哥猜的次弧缺口？

Linnik 在本文中首次给出了肯定回答（在 GRH 条件下）：存在绝对常数 $K \in \mathbb{N}$，使一切充分大的偶数 $2N$ 均可表为两素数与 $K$ 个 $2$ 的幂之和。这一发现开启了跨越七十五年的 $K$ 值压榨史——先由 Linnik 本人于 1953 年去除了 GRH（[`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md)），再经 Gallagher (1975) 精简框架（[`gallagher-1975-primes-powers-two`](./gallagher-1975-primes-powers-two.md)），直至 Heath-Brown–Puchta (2002) 的 $K = 7$（GRH）/ $13$（无条件）、Pintz–Ruzsa (2003/2020) 的 $K = 7$（GRH）/ $8$（无条件）与 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) 的 $K = 6$（GRH）。

## 3. 核心定理、边界与定量结果

- **Linnik (1951) 奠基定理（GRH 条件下）**：假定全部 Dirichlet $L$-函数满足广义黎曼猜想（GRH），则存在绝对常数 $K \in \mathbb{N}$，使一切充分大的偶数 $2N$ 存在素数 $p_1, p_2$ 与正整数 $v_1, \dots, v_K$ 满足
  $$2N = p_1 + p_2 + 2^{v_1} + \dots + 2^{v_K}.$$
- **圆法生成函数卷积表示**：令 $L = \lfloor \log_2(N / K) \rfloor$，定义素数指数和 $S(\alpha) = \sum_{p \le N} (\log p)\, e(p\alpha)$ 与 $2$ 的幂指数和 $G(\alpha) = \sum_{1 \le v \le L} e(2^v \alpha)$，则加权表示数由单位圆积分给出：
  $$R_K(2N) = \int_0^1 S(\alpha)^2\, G(\alpha)^K\, e(-2N\alpha)\, d\alpha.$$
  - **主弧贡献**：在 GRH 下，主弧 $\mathfrak{M}$ 给出正主项 $\asymp N \cdot L^K \cdot \mathfrak{S}_K(2N)$，其中奇异级数在 $2N$ 偶数处保持正下界；
  - **次弧压制**：利用 $S(\alpha)$ 的 $L^2$ 能量 $\int_0^1 |S(\alpha)|^2 d\alpha \sim N \log N$ 与稀疏指数和 $G(\alpha)$ 在次弧上的大幅衰减（$|G(\alpha)| \le \lambda L$，$\lambda < 1$ 在绝大多数次弧上成立），当 $K$ 取充分大时因子 $\lambda^K$ 足以压倒次弧损失，补齐 `B09` 缺口。
- **后世 $K$ 值压缩阶梯**：
  - GRH 路线：Linnik (1951, $\exists K$) $\to$ 刘建亚–刘明炽–王天泽 (1998, $K = 770$) $\to$ [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) & [`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md) ($K = 7$) $\to$ [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md) ($K = 6$)；
  - 无条件路线：[`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) ($\exists K$) $\to$ [`gallagher-1975-primes-powers-two`](./gallagher-1975-primes-powers-two.md) ($\exists K$, 极简证明) $\to$ 刘–刘–王 (1998, $K = 54{,}000$) $\to$ Heath-Brown–Puchta (2002, $K = 13$) $\to$ Pintz–Ruzsa (2020, $K = 8$)。

## 4. 关键方法机制与本仓工具库衔接

1. **稀疏平移替代第三个素数**：在圆法中，$S(\alpha)^2$ 的 Parseval 能量与主项仅相差一个因子 $\log N$ 级别的次弧放大；引入 $K$ 个 $2$ 的幂虽仅向主项乘以 $(\log N)^K$（远小于第三个素数的 $N/\log N$），却在频率空间把高频次弧按指数级 $\rho^K$ 压低，从而以几乎零密度的附加项撬动二元哥猜。
2. **与本仓 Linnik 路线图和 Lean 4 模块的衔接**：
   - `LINNIK_GRH_ROADMAP` 完整追踪了从本文 1951 GRH 出发点到当前冲刺 $K = 5$（GRH）与无条件小 $K$ 的工程化路线；
   - `LinnikMechanism2Mod3Kit` 专门形式化了 $2^v \bmod 3$ 交替震荡导致 $G_L(1/3) = -L/2$ 进而引起奇异级数符号随 $K$ 奇偶翻转的机制；
   - `LinnikZeroDiagMajorantKit`、`RieszLinnikGRHKit` 与 `TruncatedLinnikDirichletKit` 对应现代精细化圆法主/次弧分解与 Riesz 权优化模块。

## 5. 已知勘误、边界局限与排雷警示

- **1951（GRH）与 1953（无条件）版本切勿混淆**：本文（1951, *Trudy Mat. Inst. Steklova* 38, 152–169）**严格依赖 GRH**；彻底去除 GRH 并推广至任意固定底数 $a \ge 2$ 的是 Linnik 两年后发表于 *Mat. Sb.* 的 58 页续作 [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md)。
- **常数非显式且已被大幅超越**：1951 原文仅证明存在绝对常数 $K$，并未计算任何数值上界；在现代 GRH 研究中引用显式界应直接对接 [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md)（$K = 7$）与 [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)（$K = 6$）。
- **小 $K$ 处模 3 奇偶变号陷阱**：虽然当 $K$ 充分大时 $|G_L(1/3)/L|^K = 2^{-K}$ 迅速衰减，但当研究目标压缩到 $K \in \{5, 6, 7\}$ 时，主弧 $q = 3$ 处因 $(-1/2)^K$ 的奇偶变号会直接影响主项下界净余量（`LinnikMechanism2Mod3Kit`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-14` · Wave 10A 经典支柱独立核查（Trudy Steklov 38 书目核对 + `LINNIK_GRH_ROADMAP` & [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) 交叉核验 + [`verify_batch_10a.py`](../checks/verify_batch_10a.py) §2 独立断言）
- **核查范围声明**：本次核查基于 *Trudy Mat. Inst. Steklova* 38 (1951), 152–169 的俄文书目记录、本仓 `LINNIK_GRH_ROADMAP` 与 [`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) / [`gallagher-1975-primes-powers-two`](./gallagher-1975-primes-powers-two.md) 历史谱系交叉核对，以及纯标准库 Python 对 $K=2$ 哥德巴赫–林尼克全覆盖、Romanoff $p+2^k$ 密度与 $G_L(\alpha)$ 模 3 衰减的独立数值验证；未获取 1951 年俄文原文 PDF 作逐页 OCR。
- **Python 独立验证结果（[`verify_batch_10a.py`](../checks/verify_batch_10a.py) `[PASS 2 & 8]`）**：
  - **Linnik $K = 2$ 小尺度全覆盖检验**：在全部 `9,997` 个偶数 $8 \le 2n \le 20{,}000$ 上穷举验证 $2n = p_1 + p_2 + 2^a + 2^b$（$a, b \ge 1$），**零例外**（`0` 个反例）；
  - **Romanoff $p + 2^k$（$k \ge 1$）正密度实测**：在 $1 \le n \le 20{,}000$ 上全部可表整数占比 `0.4711`（严格 $> 0.40$，小尺度素数盈余略高于渐近 Romanoff 常数 $\approx 0.434$；奇数中占比 `0.9408`）；
  - **二进制指数和模 3 精确身份**：对 $L = 12$ 精确核验 $G_{12}(1/3) = -6 = -L/2$，从而 $|G_{12}(1/3)/L|^K = 2^{-K}$ 对 $K = 1..6$ 与精确有理数 `Fraction(1, 2)**K` 误差 $< 10^{-12}$；
  - **历史压缩阶梯断言**：验证无条件链 `54000 > 13 > 8` 与 GRH 链 `770 > 7 > 6` 严格递减。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 充分大偶数 $2N$ 存在绝对常数 $K$ 的陈述严谨清晰；
  - `log_and_boundary_terms`: `PASS` — $L = \lfloor \log_2(N/K) \rfloor$ 与 $2N \ge 8$ 最小边界一致；
  - `sign_and_parity`: `PASS` — $2N$ 偶性匹配 $p_1 + p_2 + \sum 2^{v_j}$ 且 $G_L(1/3) = -L/2$ 符号核验准确；
  - `effectiveness_clarity`: `CAVEAT` — 1951 原文仅证存在常数 $K$，未给出显式数值界；
  - `circularity_hidden_assumptions`: `PASS` — GRH 假设显式前置，无隐藏循环；
  - `scaling_edge_cases`: `PASS` — $2N = 8$ 边界与 $K=2$ 全覆盖无异常；
  - `citation_and_errata`: `CAVEAT` — 1951 俄文原文无 live 核验的 DOI/OpenAlex 条目，且常与 1953 无条件版混淆；
  - `empirical_or_formal_check`: `PASS` — `verify_batch_10a.py` §2 全部断言通过。

## 7. L3 正文与源码获取指引

- Math-Net.Ru *Trudy Mat. Inst. Steklova* 官方期刊门户：`https://www.mathnet.ru/eng/tm`（Vol. 38, 1951, pp. 152–169）
- 关联后续与现代纪录：[`linnik-1953-primes-powers-of-two`](./linnik-1953-primes-powers-of-two.md) · [`gallagher-1975-primes-powers-two`](./gallagher-1975-primes-powers-two.md) · [`heath-brown-puchta-2002-powers-of-two`](./heath-brown-puchta-2002-powers-of-two.md) · [`pintz-ruzsa-2003-linnik-goldbach-i`](./pintz-ruzsa-2003-linnik-goldbach-i.md) · [`li-liu-2026-linnik-six-powers`](./li-liu-2026-linnik-six-powers.md)
- 版权提示：本仓坚持严格非营利公益学术定位，仅收录独立撰写的摘要、核查单与官方门户指针，绝不镜像原 PDF。
