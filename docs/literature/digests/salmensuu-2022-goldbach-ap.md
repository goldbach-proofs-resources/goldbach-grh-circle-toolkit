# The Goldbach conjecture with summands in arithmetic progressions (`salmensuu-2022-goldbach-ap`)

## 1. 元信息与适用定位

- **规范 ID**：`salmensuu-2022-goldbach-ap`
- **轨道 / 类型**：`frontier` / `journal_paper`
- **作者与出处**：Juho Salmensuu，*The Quarterly Journal of Mathematics* **73**(4) (2022), 1375–1401（DOI: `10.1093/qmath/haac008`，预印本 `arXiv:2106.00778v1`，2021-06-01）
- **核查裁决**：`VERIFIED_WITH_CAVEATS`（OUP 同行评审正式期刊论文，核心定理 1.1–1.3 逻辑链清晰且是本仓 `ATTRIBUTION.md` 首条学术参考文献；使用须严格界定三重「几乎所有」量词边界及非有效常数）
- **核心假设**：主定理 1.1–1.3 无条件成立（`unconditional`）；GRH 推论（`grh`）可消去坏模例外集并将双固定剩余类指数推进至 $1/4$；隐含常数非有效（`constants_effective: false`）
- **关联障碍与模块**：障碍 `B09-grh-pointwise-single-log-gap`、`B13-kloosterman-fractions-and-level-gt-half`；模块 [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)、[`FiberGaussCircleKit`](../../../lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean)、[`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)、[`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)、[`WeilDispersionKit`](../../../lean/GoldbachCircleToolkit/WeilDispersionKit.lean)

## 2. 核心问题与一页导读

本文研究**加数受限于大模数等差数列**的二元哥德巴赫例外集问题。对模数 $r \ge 3$ 与互素剩余类 $b_1, b_2 \bmod r$（$(b_i, r) = 1$），定义相容偶数的例外集基数：
$$E_{b_1,b_2,r}(N) := \#\left\{2n \le N \mid 2n \equiv b_1 + b_2 \pmod r,\; 2n \neq p_1 + p_2 \text{ for all primes } p_i \equiv b_i \pmod r\right\}.$$
此前 Bauer (2017) 仅对几乎所有素模 $r \le N^{1/3}/\log^{O(1)} N$ 证明了 $E_{b_1,b_2,r}(N) = o(N/r)$。Salmensuu 通过在次弧中同时利用关于模数 $r$ 与第二剩余类 $b_2$ 的大筛型双平均，去掉了「$r$ 必须为素数」的限制，并把模数尺度一口气推进至完整的**平方根壁垒** $r \le N^{1/2}/\log^{O(1)} N$；在要求极小坏素模集 $O(\log^D N)$ 的更强设定下，亦将双固定类与单平均类指数分别翻倍推进至 $5/24$（GRH 下 $1/4$）与 $5/12$。

## 3. 核心定理、边界与定量结果

| 定理 | 模数范围与类型 | 坏模例外集 | 剩余类 $(b_1, b_2)$ 量化 | 结论 |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1.1** | $3 \le r \le R \le N^{1/2}/\log^A N$（一般整数模） | $O(R / \log^B N)$ | 任意固定 $b_1$，除 $O(r/\log^B r)$ 外几乎所有 $b_2$ | $E_{b_1,b_2,r}(N) = o(N/r)$（突破旧 $1/3$ 壁垒，净增 $+1/6$） |
| **Theorem 1.2** | 素模 $r \le N^{5/24 - \varepsilon}$ | $O(\log^D N)$ | **任意固定** $(b_1, b_2)$ | $E_{b_1,b_2,r}(N) = o(N/r)$（比 Bauer 2012 的 $5/48$ 翻倍） |
| **Theorem 1.3** | 素模 $3 \le r \le N^{5/12 - \varepsilon}$ | $O(\log^D N)$ | 任意固定 $b_1$，几乎所有 $b_2$ | $E_{b_1,b_2,r}(N) = o(N/r)$（比修正后 Bauer–Wang 的 $5/24$ 翻倍） |
| **GRH 推论 (§1.1)** | 同上 | **空集**（完全消去坏模） | 同上；双固定类 $5/24 \to 1/4$ | 仍仅对几乎所有相容偶数 $2n \le N$ 成立 |

- 文末 Remark 同时指出同一圆法框架可扩展至三元哥德巴赫问题（$r \le N^{1/2}/\log^A N$ 几乎所有模数与几乎所有 $b_2, b_3$）。

## 4. 关键方法机制与本仓工具库衔接

- **主次弧拆分与 $b_2$-平均大筛**：主弧（§3）处理低分母有理逼近并借助 Gallagher/零点密度控制非例外模的主项奇异级数；次弧（§4）区分「带 $b_2$ 平均」（§4.1）与「无 $b_2$ 平均」（§4.2）两支，通过 Parseval 与剩余类正交性把第二变量上的加权和转化为模 $r$ 纤维能量，从而把次弧总误差压至平方根尺度 $r \le N^{1/2}/\log^A N$。
- **与本仓纯 Mathlib Lean 4 模块的直接对应**：
  - [`ArithProgCircleKit`](../../../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean)：同余类等差数列 Vaughan Type-I 界、坏模 Markov 提取与指定剩余类素数对桥；
  - [`FiberGaussCircleKit`](../../../lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean)：单位纤维 Plancherel 恒等式、按剩余类 $L^2$ 省满 $\varphi(q)$ 与 $q$-缩放 GRH 配平至 $N^{1/3}$；
  - [`PrescribedResiduePacketsAC`](../../../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean)：全模 $q \ge 1$ 指定剩余类奇异级数一致下界 $> 1/2$ 与 Vaughan 分解；
  - [`CongruenceVarianceCircleKit`](../../../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean)：模 $q$ 切片 Parseval、Ramanujan 和与 6 项次弧配平。

## 5. 已知勘误、边界局限与排雷警示

1. **三重「几乎所有」量词嵌套**：Theorem 1.1 同时在模数 $r$、第二剩余类 $b_2$ 以及相容偶数 $2n$ 三个维度允许例外集；即使假设 GRH，Theorem 1.2 也只是消去坏模并把双固定类指数提升至 $1/4$，绝不可误当作「对每个固定 $(r, b_1, b_2)$ 与每个充分大相容偶数 $2n$ 均成立」的逐点定理（固定单点 $2n$ 仍受 `B09` 与 `B13` 阻塞）。
2. **Bauer (2017) 文献勘误预警**：本文 §1.1 明确揭示 Bauer (2017, Theorem 2) 声称的双固定类 $5/24$ 次弧计算有误；经 Bauer–Wang (2013) 补救后仅得对 $b_2$ 平均的 $5/24$（文称 Theorem A），直至本文 Theorem 1.2 与 1.3 才分别严格给出双固定 $5/24$ 与 $b_2$-平均 $5/12$。
3. **非有效常数**：依赖 Bombieri–Vinogradov 型均值与无有效下界的 Siegel 零点排除，隐含常数与起始 $N$ 均非有效（`constants_effective: false`）。

## 纸笔核查记录

- **核查日期 / 审校者**：`2026-12-11` · Wave 6B 前沿核查（Crossref DOI `10.1093/qmath/haac008` + `arXiv:2106.00778v1` HTML 核心章节核查 + [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 独立验算）
- **核查范围声明**：本次核查核实了 Crossref 正式发表元数据（*Q. J. Math.* 73(4), 1375–1401, 2022-12-10）与 `arXiv:2106.00778v1` HTML 摘要、§1.1 全部主定理 1.1–1.3、对比表及 Remark，并在 Python 中完成指数阶梯精确有理验证与小模实测；**未逐页复算 §§3–6 全部主次弧积分细节**。
- **8 项必检结论**：
  - `quantifiers_uniformity`: `PASS` — 定理 1.1–1.3 对 $A(B), D(\varepsilon)$、坏模集、坏 $b_2$ 集与相容偶数例外集量词分层完全显式；
  - `log_and_boundary_terms`: `PASS` — 明确给出 $A$ 依赖 $B$ 的 $\log^A N$ 缓冲与 $N \ge 3, r \ge 3$ 边界；
  - `sign_and_parity`: `PASS` — 相容条件 $2n \equiv b_1 + b_2 \pmod r$ 与 $(b_i, r) = 1$ 对偶数奇偶性闭合；
  - `effectiveness_clarity`: `CAVEAT` — 隐含常数非有效（受 Siegel 零点与零点密度常数制约）；
  - `circularity_hidden_assumptions`: `PASS` — 无条件定理与 GRH 推论边界分明，无隐藏循环依赖；
  - `scaling_edge_cases`: `PASS` — 各档指数满足 $5/24 < 7/30 < 5/12 < 1/2$，平方根壁垒 $N^{1/2}$ 与小例外集 $5/12$ 尺度自洽；
  - `citation_and_errata`: `PASS` — 主动指明并修正了 Bauer (2017, Thm 2) 的次弧计算错误；
  - `empirical_or_formal_check`: `PASS` — [`verify_batch_6b.py`](../checks/verify_batch_6b.py) 独立核验精确分数差 $1/2 - 1/3 = 1/6$、$5/24 - 5/48 = 5/48$、$1/4 - 5/24 = 1/24$、$5/12 - 5/24 = 5/24$，并对 $r \in \{3, 4, 5, 8\}$、$N \le 10{,}000$ 穷举全部 $\varphi(r)^2$ 对互素剩余类：最大小偶数例外分别为 $r=3 \mapsto 8$、$r=4 \mapsto 62$、$r=5 \mapsto 152$、$r=8 \mapsto 458$，其上直至 $10{,}000$ 零例外。

## 7. L3 正文与源码获取指引

- 正式发表版 DOI：`https://doi.org/10.1093/qmath/haac008`（Oxford University Press，*The Quarterly Journal of Mathematics* **73**(4) (2022), 1375–1401）
- 开放预印本：`https://arxiv.org/abs/2106.00778`（PDF: `https://arxiv.org/pdf/2106.00778.pdf`）
- **版权红线说明**：正式期刊版归 OUP 版权所有；本仓遵循严格非营利公益学术定位与 MIT/Apache-2.0 兼容边界，绝不镜像原 PDF 或链接非授权站点，仅维护独立中文核查摘要与官方指针。
