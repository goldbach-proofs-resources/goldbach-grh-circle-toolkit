> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# OpenAI 张量几何工具的精确说明（供平均 Goldbach 误差项项目参考）

写于 2026-12-13。所有陈述都标了出处（文件、节、定理号、行号）。数学记号沿用原文。

缩写（路径都相对于仓库根 `preprints/`，源码均在各自的 `build/` 下）：

- [EG] Euclidean geometry in the asymptotic spectrum of tensors，`Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/`（main.tex 依次 \input intro, prices, curvature, ew, hilbert, ports, catalysts, protocol, width, compressor, exact, descent, diagonal；另有 crossing-appendix 等文件经嵌套 \input 进入正文）
- [ATG] Arithmetic tensor geometry，`Arithmetic-tensor-geometry-December-11-2026/build/main.tex`（8156 行）
- [ACH] Adelic comparison for tensors and Hodge filtrations，`Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex`（16844 行；技术节用字母编号 A, B, …, H）
- [ERH] The extended Riemann hypothesis for Dedekind zeta functions，`The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex`（11823 行）
- [MM] The matrix multiplication exponent is nine fourths，`The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/`
- [ABC] The abc conjecture，`The-abc-conjecture-December-11-2026/build/main.tex`（7129 行）

注意引用键的对应（ERH 参考文献，第 11643–11790 行）：ERH 里的 `[Arithmetic]`（标签 ACH）指 [ACH]，`[Tensor]`（标签 ATG）指 [ATG]，`[Euclidean]`（标签 Geom）指 [EG]，`[MatrixExponent]` 指 [MM]。ERH 引用的 "Theorem A.1 of [Arithmetic]" 是 [ACH] 的定理 A.1，不是 [ATG] 附录 A 的定理 A.1。

对数约定：[ERH]、[ACH] 用自然对数；[EG] 与 [ATG] 第 I–III 部分用 $\log_2$。

---

## 0 摘要

1. 自 2c4c41b 以来仓库没有新内容。远端 `main` 指向 0a7d702（2026-12-12 09:28 −0800），它只是合并 PR #8，而 PR #8 的唯一提交就是 2c4c41b（2026-12-12 08:59 −0800）。所谓"新论文、新工具"就是 2c4c41b 这批 12 篇里的两篇工具论文 [ATG]、[ACH]，它们建立在 11 月 24 日（提交 92b516e）的 [EG] 上。
2. 工具的核心是一个"几何张量泛函" $H$：把张量的每个指标（腿）放到平面上一点，$H$ 在张量限制下不增、对张量积可加、对放置的伸缩一次齐次，直和按 $\mathrm{soft}_{W(S)}$ 合并；共享标签 $D_S(q)$ 的值是 $W(S)\log q$，$W(S)$ 是凸包的平均宽度（多边形为半周长）。$T\mapsto \exp(H(T)/W(S))$ 是 Strassen 渐近谱的一个点。
3. 新的算术部分是阿德尔比较定理（[ACH] 定理 A.1；[ERH] 定理 4.2）：对每个位 $v$ 有局部泛函 $P_v$，满足 $P_v(T)\le H(T)+\lambda\log F_v(T)$ 且 $\sum_v n_v(\mathbb E P_v(T)-H(T))\ge0$。对整张量、$K=\mathbb Q$、$\lambda=1$ 得 $0\le\sum_p(H(U)-B_p(U))\le\log\|U\|_2$。这一条核对无误，条件见 §2.6。
4. ERH 证明是 Stepanov–Bombieri 型：素数一侧只用单个素数处的 Frobenius 同余，赢得的量是对素数线性、权非负的和 $\sum_v n_v n_i(v)d_p\log p$；精度被预算 $m^{2+O(\xi)}=o(X)$ 卡在 $m\asymp X^{1/2-\delta}$，正好是 RH 强度，而且 [ERH] 定理 3.1 把它写成了与"有偏离临界线的零点"等价的命题。
5. 对我们的问题：这些论文里没有任何关于素数对、$\Lambda$ 的双线性型、超过 RH 精度的短区间素数、零点对关联的结果或技术。旧评估成立，§6 给出逐条核对和阻碍所在。

---

## 1 来源

仓库 github.com/openai/math，本地稀疏检出于 `[path omitted]`，HEAD = 0a7d702（合并 2c4c41b）。`git ls-remote` 显示远端没有比 0a7d702 更新的分支或 PR。

CONTENTS.md 与 history.md（12 月 12 日条目）：2c4c41b 新增 12 篇，分三族。family 382（"Arithmetic tensor geometry, periods and transcendence"）：ATG、ACH、Monodromy and algebraic relations among periods、Schanuel's conjecture、Mumford–Tate、Algebraic independence of odd zeta values、Leopoldt and Gross–Kuz'min、p-adic Schanuel。family 383：abc、Vojta and strong Bombieri–Lang、Effective Zilber–Pink。family 384：ERH。history.md 明说 family 382 建立在 11 月 24 日的 [EG] 之上。引入或实质扩展工具的是 [EG]、[ATG]、[ACH]；Monodromy 一篇"同时比较有限多个滤过"属于对 [ACH] 第二部分（Hodge 滤过）的应用，我没读（见 §7）。

| 论文 | 提交 / 版本日期 | 阅读情况 |
|---|---|---|
| [ATG] | 2c4c41b；\date December 9, 2026（第 32 行） | 本人逐行读：引言与第 I 部分（第 1–909 行）。第 II–IV 部分及附录（910–8156）由一名子读者逐行读完，我核对了定理 8.1（第 2030 行）、定理 16.4（第 5931 行）原文。 |
| [ACH] | 2c4c41b；December 9, 2026 | 本人逐行读：摘要、引言、§A1（第 120–503 行，含定理 A.1）；核对了引理 A.5、A.6、A.10、A.11、命题 A.12 与包络定义（第 751、846、1508–1532、1579、1655–1690、1918–1942 行）。§A2–A10 由子读者逐行读；§B–H 只读了定理陈述（子读者），证明未核。 |
| [EG] | 92b516e；November 24, 2026 | 本人读引言（intro.tex 全文）。其余全部 \input 文件由子读者逐行读；第 I 部分结论经 [ATG] 第 I 部分的复述交叉核对。 |
| [ERH] | 2c4c41b；无 \date | 本人逐行读：第 1–5 节（第 1–3052 行）、第 9 节前半（4983–5322）、第 10 节定理 10.1（5501–5566）、第 11 节全文（5813–6226）、第 12 节到 §12.3 开头（6227–6571）及定理 5.5 的证明（6681–6693）、§14 定理 5.6 证明结尾（7486–7532）、命题 14.3 陈述、§20 后的最终证明（11427–11477）、附录 A（11479–11640）。第 6–8 节与第 13–20 节（3053–4982，6876–11426）由子读者逐行读，我核对了命题 14.3 与 §14 证明结尾。第 9 节后半（5322–5500）、第 10 节证明、§12.3 其余部分我未读。 |
| [MM] | 92b516e；November 24, 2026 | 子读者读 intro, obstruction, consequences, background, prices, valued, motion, sphere 全文，其余只读陈述。本人只读了 [ERH] 与 [ATG] 中引用 [MM] 的段落。 |
| [ABC] | 2c4c41b；December 11, 2026 | 子读者读摘要、引言、提纲和所有使用张量几何的段落（第 9–12 节为主）及主定理陈述。 |

关于子读者：为覆盖约 3 MB 的 LaTeX，我把部分章节交给五个子读者逐行阅读并要求附行号；凡本文作为"精确陈述"给出的结论，我都对照原文核过行号；只来自子读者转述、我未亲自核对的内容，在文中注明"（子读者转述）"。

---

## 2 工具的定义

### 2.1 放置张量、限制、直和、宽度

定义 2.1（放置张量，[ERH] §4.1 第 2191–2214 行；[ACH] §A1 第 337–355 行）。域 $k$ 上的放置张量是 $T\in\bigotimes_{i=1}^b k^{r_i}$ 连同每条腿 $i$ 在欧氏平面上的一个点 $x_i$，用标准基。同一点上的腿按张量积合并。允许重排腿（连同其点）、置换基坐标、插入或删去一维的平凡腿。

定义 2.2（张量限制）。在每个点上对该点合并后的空间各施加一个线性映射（可改变维数），这些映射的张量积称为张量限制；只作用在一个点上的映射称为局部映射。一点上的映射可以联合作用于该点的所有腿，不必拆成单腿映射。

定义 2.3（积与直和）。积与幂是张量积，腿按点合并。直和要先指定一个包含各加项所有点的有限非空集 $S$，补上缺失的平凡腿后，让各加项在 $S$ 的每一点都占不相交的坐标块。单位元是无腿的标量 $1$。

定义 2.4（共享标签）。$r$ 个单位在 $S$ 上的直和是
$$D_S(r)=\sum_{j=1}^r\bigotimes_{x\in S}e_j,$$
即 GHZ 张量；$|S|=2$ 时叫导线（wire）。把导线一端与同维的腿缩并，等于把那条腿移到导线另一端。

定义 2.5（宽度与软最大）。对平面上非空紧集 $S$，支撑函数 $h_S(P)=\max_{x\in S}x\cdot P$，$\mu$ 为单位圆上的半弧长测度，
$$W(S)=\int h_S\,d\mu=\sqrt{2\pi}\,\mathbb E\max_{x\in S}\langle g,x\rangle\quad(g\ \text{为标准高斯向量}).$$
$W$ 只依赖凸包、平移不变，$W(\{x,y\})=|x-y|$；凸多边形的 $W$ 为半周长（线段的"周长"按两倍长度计）。这就是 Bryant–Tupper 的平均宽度 diversity。软最大 $\mathrm{soft}_w(c_j)=w\log\sum_j e^{c_j/w}$（$w>0$），$\mathrm{soft}_0=\max$。（[ERH] 第 2247–2280 行；[ACH] 第 356–366 行。）

### 2.2 Strassen 谱点与谱空间（[EG] §2–§5）

定义 2.6（谱点，[EG] prices.tex 第 23–34 行）。固定有限参与方集合 $J$，$|J|\ge2$。谱点是映射 $F:\{\text{张量}\}\to\mathbb R_{\ge0}$，满足 $F(0)=0$，$F(1)=1$，$X\le Y\Rightarrow F(X)\le F(Y)$（$\le$ 指限制），$F(X\otimes Y)=F(X)F(Y)$，$F(X\oplus Y)=F(X)+F(Y)$。这正是 Strassen 渐近谱的点；对 $T\ne0$ 有 $1\le F(T)\le R(T)$；任一非平凡割的展平秩都是谱点；谱点集合按逐点收敛紧。

引理 2.7（严格谱比较，[EG] 引理 2.2）。若 $X,Y\ne0$ 且在每个谱点上 $F(X)<F(Y)$，则存在整数 $K\ge1$ 使对所有 $m\ge1$，$X^{\otimes m}$ 是 $K$ 份 $Y^{\otimes m}$ 直和的限制。[论文中证明]（Positivstellensatz 式论证，归功于 Strassen、Fritz、Wigderson–Zuiddam。）

定义 2.8（价格、谱空间，[EG] §2.2）。价格 $H=a\log_2F$。$\delta(S)=H(D_S(2))$，$d(x,y)=\delta(\{x,y\})$ 是伪度量，$\mathrm{diam}\,S\le\delta(S)\le$ 连接 $S$ 的树的总长；移动界 $|H(T;x)-H(T;y)|\le\sum_i d(x_i,y_i)\log_2 q_i$。谱空间是度量空间连同所有有限放置上的价格，使二元导线的价格等于距离，且在每个正直径有限集 $S$ 上所有价格都来自同一个谱点 $F_S$：$H=\delta(S)\log_2F_S$。谱平坦（spectral flat）是谱空间中 $\mathbb R^D$ 的等距拷贝。

[EG] 第 I 部分的几何结论（子读者转述，已与 [ATG] 第 3–4 节的复述对照）：

- [EG] 推论 3.4：每个谱空间可保价嵌入完备唯一测地的谱空间；价格沿同时测地线联合凸。
- [EG] 定理 4.3：每个完备测地谱空间是 CAT(0)。依据定理 4.1（"shifted crossing"，自由费米子构造，证明在 crossing-appendix.tex）。
- [EG] 命题 5.2：若 $T$ 在 $I$ 上带一个公共 $q$ 值标签，把它复制到 $z$ 得 $T'$，则 $H(T')\le H(T)+(\delta(I\cup\{z\})-\delta(I))\log q$；从而 $\delta$ 在交非空时次模。
- [EG] 定理 5.3（平坦上的宽度律）：若 $\mathbb R^D$ 等距嵌入某谱空间，则对任意非空有限 $V\subset\mathbb R^D$，$\delta(V)=W(V)$，即 $H(D_V(q))=W(V)\log q$。[ATG] 定理 4.2（第 819 行）把它推广到谱空间中等距嵌入的凸区域。

### 2.3 几何张量泛函 $H$ 的公理

以 [ERH] §4.2（第 2244–2340 行）的公理形式为准，[ACH] 定理 A.1(1)(2) 与之相同（[ACH] 第 386–405 行）。$H$ 对非零放置张量取实值，对零取 $-\infty$，遵守 2.1 中关于腿的约定，并满足：

- (G1) 单调：张量限制不增 $H$。由于非零标量及其逆都是局部映射，$H(cT)=H(T)$（$c\ne0$）。
- (G2) 张量积可加：$H(T\otimes U)=H(T)+H(U)$，即使几条腿在同一点。单位的值为 $0$。
- (G3) 直和规则：$S$ 上的直和按 $\mathrm{soft}_{W(S)}$ 合并各加项的值。由此 $H(D_S(r))=W(S)\log r$，且把 $M$ 个同格式张量相加（先直和再在各点折叠，折叠矩阵是整的）得
$$H\Big(\sum_{j=1}^MT_j\Big)\le\mathrm{soft}_{W(S)}(H(T_j))\le\max_jH(T_j)+W(S)\log M.\qquad([ERH]\ (4.\text{r:fold}),\ 第 2308–2313 行)$$
- (G4) 伸缩齐次：$H(T;tx)=tH(T;x)$，$t>0$（[ACH] 第 367–371 行称之为"几何"泛函的定义性质）。
- (G5) 移动界：$|H(T;x)-H(T;y)|\le\sum_i|x_i-y_i|\log r_i$（$r_i$ 为腿维数）。
- (G6) 联合凸：固定非零 $T$，$H$ 关于所有腿位置联合凸。[ERH] 引理 4.4（第 2555 行）证明 (G6) 可由其余规则推出（外代数构造，"exterior algebra"）。

直接推论（[ERH] 第 2296–2326 行）：$H\ge0$ 于非零张量；所有腿重合时 $H=0$；$H$ 对整体平移不变。

归一化：两腿相距 $\ell$ 的非零矩阵 $M$，$H(M)=\ell\log\mathrm{rank}M$（[ERH] 第 2184–2186、891–897 行；[ACH] 第 371–375 行）。

凸包周长规则：多点共享一个 $q$ 值标签时 $H=W(S)\log q$，平面上即凸包半周长乘 $\log q$；单位等边三角形三顶点共享得 $\tfrac32\log q$，第三个拷贝放在线段上则不增（[ERH] 第 899–904 行）。复制规则：[ERH] 引理 6.1（第 3109 行，子读者转述）——若一个 $d$ 值的值在 $S$ 的每点可得，把它复制到 $T\supseteq S$ 的增量不超过 $(W(T)-W(S))\log d$，对 $H$、$J$ 以及任意有限集上的谱泛函都成立。

与 Strassen 渐近谱的关系（[ERH] 第 2328–2340 行；[EG] 定理 1.1(2)）：对任意正直径有限集 $S$，$T\mapsto\exp(H(T)/W(S))$ 是 $S$ 上的 Strassen 谱点；这些赋值使平面成为 [EG] §2 意义下的谱空间（[ERH] 的 $p$ 对应 [EG] 的 $p/\log2$），二元导线度量欧氏距离。

[EG] 的主定理（intro.tex 第 34–56 行，本人读过）。设 $k$ 为任意域，$K$ 为任意实 Hilbert 空间。存在对 $k$ 上所有张量、所有放置 $x=(x_1,\dots,x_r)\in K^r$ 相容的赋值 $H(T;x)$，满足：(1) 对每个非空有限 $S\subset K$ 与整数 $q\ge1$，$H(\Delta_S(q))=W(S)\log_2q$，特别二元导线的价格是端点距离；(2) 对每个正直径有限 $S$ 存在谱点 $F_S$ 使放在 $S$ 中的张量满足 $H(T;x)=W(S)\log_2F_S(T)$（计算 $F_S$ 时同点合并腿、在未用的点补一维因子；"相容"指扩大 $S$ 不改变 $H(T;x)$）；(3) 对非零 $T$，价格只依赖于带标号的距离 $\|x_i-x_j\|$，且 $H(T;tx)=tH(T;x)$（$t\ge0$）。

### 2.4 存在性与构造

有四条互相衔接的路线，彼此关系如下。

(i) [EG] 路线（子读者转述）。[EG] 定理 1.2：每个域上都有任意有限维的谱平坦。证明（第 II–III 部分）用反证：若存在最大维数 $k$，则"立方体排除"（单位 $(k+1)$-立方体角点的距离矩阵不能被逼近，ports.tex 第 50–59 行，未编号，仅四句论证）；由此造有界度"port graphs"（§11）、用"tagged permutation"门对网络做精确压缩（§14 命题 14.1）、用借来的导线近似这些门（§10 定理 10.1），得到摊还模拟（§15 定理 15.1），最后对角化导出矛盾（§16）。有了各维平坦后：引理 5.1 齐次化 $H_N(T;x)=\lim_{t\to\infty}H(T;tx)/t$；定理 6.1 用高斯随机框架上的集中（方差 $O(1/N)$）和子网极限得到 Hilbert 空间上的等距不变系统；由定理 5.3 确定共享标签值，完成定理 1.1。

(ii) [ATG] 路线。[ATG] 定义 5.1（第 938 行，子读者转述，已核对思路）：对二进有理张量 $X,Y$，记 $X\preceq_{\rm M}Y$，若对每个 $\epsilon>0$ 与正整数 $c$，对充分大的 $n$ 有不超过 $2^{\epsilon n}$ 份 $Y^n$ 的直和的限制 $P_n$，使 $X^n=P_n+G_n+L_n$，$G_n$ 的元属于 $2^{cn}\mathbb Z$，$|L_n$ 的元$|\le2^{-cn}$，且限制映射的元是高 $O(n)$ 的二进有理数。"模谱点"是同时对 $\preceq_{\rm M}$ 单调的 $\mathbb Q$ 上谱点；引理 5.3：$X\preceq_{\rm M}Y$ 当且仅当在每个模谱点上 $\varphi(X)\le\varphi(Y)$（经 Wigderson–Zuiddam 定理 3.22 的 Strassen 对偶）。定理 5.8：对每个正整数 $d$ 存在模谱 $d$-平坦（证明占第 III 部分，按维数归纳，大量改写 [EG] §§8–16）。[ATG] 定理 1.1 的证明在第 5539–5546 行：取模平面（定理 5.8，$d=2$），用命题 3.1 扩张到 $\mathbb C$，紧性得整平面系统，定理 4.2 定归一化。

(iii) [ACH] 路线（本人核对了陈述）。[ACH] 引理 A.5（第 751 行）：在全虚数域 $K$ 上存在平面上齐次的模谱泛函 $H$，使任何被 $H$ 控制的模谱泛函都等于 $H$。构造：[ATG] 定理 5.8（$d=2$）的有理模平面经引理 A.4 扩到 $K$，齐次化，再用链/紧性论证取逐点极小元。这个 $H$ 就是定理 A.1 中的 $H$。

(iv) [ERH] 路线（本人读过）。[ERH] 定理 4.2 的证明（第 2403–2477 行）：对每个全虚数域 $E$ 用 [ACH] 定理 A.1(1)–(3)，再限制到子域 $F\subset E$，然后把"所有 $F,\lambda,T,S$ 上的不等式 (∗)"看作紧区间之积中的闭条件；任一有限组条件只涉及有限多个代数系数，并入 $\mathbb Q(i)$ 得全虚数 $E$ 即可满足；由紧性得 $\overline{\mathbb Q}$ 上一个共同的 $H$。

唯一性：没有一篇论文声称 $H$ 唯一。被迫确定的只有共享标签的值（[EG] 定理 5.3）。[ACH] 的 $H$ 是选出来的极小元，未证明与 $K$ 无关或 Galois 不变（子读者的判断，与引理 A.5 的陈述一致）。这正是 [ERH] 反复强调"$H$ 在选数域、$\lambda$、张量之前一次取定"的原因（第 2391–2394、2693–2696 行）。

### 2.5 有限位泛函 $P_v$、$B_v$、剩余域泛函 $J$

定义 2.9（有限位张量泛函，[ERH] 第 2286–2293 行）。设 $F$ 为数域，$v$ 为有限位，$\lambda>0$。参数为 $\lambda$ 的 $v$ 处张量泛函 $\mathcal P$ 满足 (G2)(G3)(G5)(G6)（直和规则也是 $\mathrm{soft}_{W(S)}$），并且

- 标量规则：$\mathcal P(cT)=\mathcal P(T)+\lambda\log|c|_v$（$c\in F^\times$），$|\cdot|_v$ 延拓通常的 $p$ 进绝对值；
- 整局部映射不增：元在 $v$ 处整的局部映射不增 $\mathcal P$；
- 不要求伸缩律。

所有腿重合时 $\mathcal P(T)=\lambda\log F_v(T)$，$F_v(T)$ 为元的最大 $v$ 进绝对值（第 2318–2320 行）。

[ACH] 定理 A.1(2)（第 397–405 行）对每个位（含无穷位）给出这类泛函的分布：每个 $P_v$ 对积可加，$P_v(c)=\lambda\log|c|_v$；算子范数 $\le1$ 的单点映射不增它；直和规则在有限位是 $\mathrm{soft}_{W(S)}$，在无穷位是 $\mathrm{soft}_{W(S)+\lambda/2}$，因此 $D_S(q)$ 在无穷位取 $(W(S)+\lambda/2)\log q$；$e^{P_v}$ 对系数连续，无穷位处 $P_v$ 多次调和（plurisubharmonic）；移动界同 (G5)。另有 (4)：若 $K$-线性运算 $L$ 使 $H$ 的一致增量至多 $a$，则 $P_v$ 的一致增量至多 $a+\lambda\log\|L\|_v$。

$B_v$ 的定义（[ERH] 定理 4.2，第 2372–2374 行）：固定 $F,\lambda$，$B_v(T)$ 为 $\mathcal P(T)$ 在所有满足"对每个非零张量 $\mathcal P\le H+\lambda\log F_v$"的 $v$ 处泛函上的上确界。

包络（[ACH] §A7，第 1508–1532 行，本人核对）：$c(T)=H(T)+\lambda\log F_v(T)$，$w=W(S)+\lambda$，
$$r(T)=\inf_{T=\sum_iT_i}\mathrm{soft}_w\big(c(T_i)\big),\qquad p_v(T)=\lim_{n\to\infty}\frac{r(T^n)}n,\qquad \lambda\log F_v\le r\le c.$$
[ACH] 引理 A.10：在每个有限点集上，$p_v$ 是容许局部泛函的逐点最大值。

矩阵情形的显式值 [推断，由公理直接推出，原文只给了 $\mathrm{diag}(1,p^m)$ 的例子]：设 $M$ 为非零矩阵，两腿相距 $\ell>0$，在 $v$ 处的 Smith 标准形为 $\mathrm{diag}(d_1,\dots,d_r)$（$r=\mathrm{rank}M$）。整可逆局部映射两个方向都不增 $\mathcal P$，故 $\mathcal P(M)=\mathcal P(\mathrm{diag}(d_i))$；后者是 $r$ 个标量的直和，所以
$$\mathcal P(M)=\ell\log\sum_{i=1}^r|d_i|_v^{\lambda/\ell}.$$
特例 $\ell=1$：$\mathcal P(\mathrm{diag}(1,p^m))=\log(1+p^{-m\lambda})$，与 [ACH] 第 446–451 行、[ERH] 第 963–981 行一致；而 $H(\mathrm{diag}(1,p^m))=\log2$。只看"所有元的公因子"会漏掉这个差距（[ERH] 第 980–981 行）。

剩余域泛函（[ERH] 引理 4.3，第 2488–2535 行）。对 $v$ 处每个如上的 $\mathcal P$，存在剩余域上的几何张量泛函 $J$，使对 $v$ 处整的 $T$
$$J(\bar T)\le\mathcal P(T)\le H(T);$$
更一般地，若 $c$ 是非零 $T$ 中绝对值最大的元，则 $J(\overline{T/c})\le\mathcal P(T)-\lambda\log|c|_v\le H(T)$。构造：对剩余张量 $U$ 取整提升 $T$，令 $\mathcal P_a$ 为把所有点伸缩 $a$ 倍后的值，$J(U)=\lim_{a\downarrow0}\mathcal P_a(T)/a$；与提升无关，因为两提升之差在 $a=0$ 处值严格为负，直和规则给出 $|\mathcal P_a(T)-\mathcal P_a(T')|\le aW\log(1+e^{-b/(2aW)})=o(a)$。[ERH] 一次取定分裂素理想 $(\alpha)$ 处的一个泛函，得到 $\mathbb F_q$ 上的 $J$（第 2537–2542 行）。

一个要点（[ERH] 第 2230–2242 行）：在 $\mathbb F_q$ 上，"只约化系数"与"连标签也约化"不同；前者把取值 $0,\alpha$ 的拷贝保留为秩 2 的矩阵，后者变成秩 1，后者可把 $J$ 在导线上的值从 $\|V\|\log2$ 降到 $0$。[ERH] 计算 $J(T^+)$ 时只约化系数。

### 2.6 阿德尔比较不等式

定理 2.10（[ACH] 定理 A.1，"Adelic comparison theorem for tensors"，第 386–414 行；本人读原文）。设 $K$ 为全虚数域，$n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$；$F_v(T)$ 在无穷位为系数的欧氏范数（每个无穷位取一个嵌入），在有限位为最大范数。存在 $K$ 上放置张量的几何张量泛函 $H$，并且对每个 $\lambda>0$，在每个位 $v$ 上存在 $K_v$ 上张量泛函 $P_v$ 的平移不变 Borel 概率分布，使

1. $H$ 对非零标量乘法不变，对平面正伸缩一次齐次，对积可加，张量限制不增，直和在 $S$ 上按 $\mathrm{soft}_{W(S)}$；
2. $P_v$ 如 §2.5 所述；
3. 对 $K$ 上每个非零 $T$：
$$P_v(T)\le H(T)+\lambda\log F_v(T),\qquad \sum_vn_v\big(\mathbb EP_v(T)-H(T)\big)\ge0;$$
第一式在每个分布的支撑上处处成立；第二式中有限多个位以外各项非正，故和收敛；
4. 一致增量规则（见 §2.5）。

等价写法（第 431–437 行）：$\sum_vn_v\,\mathbb E\big[H(T)+\lambda\log F_v(T)-P_v(T)\big]\le\lambda\sum_vn_v\log F_v(T)$，即期望局部间隙的加权和不超过 $\lambda$ 乘 $T$ 的对数高度。标量 $T=c$ 时两边相等，退化为乘积公式。

定理 2.11（[ERH] 定理 4.2，第 2361–2381 行）。存在 $\overline{\mathbb Q}$ 上放置张量的几何张量泛函 $H$，使对每个数域 $F\subset\overline{\mathbb Q}$、每个 $\lambda>0$、$F$ 的每个有限位 $v$，存在 $(v,\lambda)$ 处的张量泛函 $\mathcal P$，对 $F$ 上每个非零 $T$ 满足 $\mathcal P(T)\le H(T)+\lambda\log F_v(T)$；并且以 $B_v$ 记上确界（§2.5），对每个非零 $T$
$$0\le\sum_{v\ \text{有限}}n_v\big(B_v(T)-H(T)\big)+\lambda\sum_{v\mid\infty}n_v\log F_v(T),$$
有限位之和收敛。

推论 2.12（整张量的形式，[ERH] (r:outline-pf)，第 984–995 行；一般 $F$ 的形式在第 2386–2390 行）。若 $U$ 是元为整数的非零放置张量，$\lambda=1$，则
$$0\le\sum_p\big(H(U)-B_p(U)\big)\le\log\|U\|_2 .$$

核对与条件（本人推导，逐步对应原文）：

- 取 $F=\mathbb Q$，有限位即素数 $p$，$n_p=1$；$\mathbb Q$ 只有一个实位，$n_\infty=1$，$F_\infty(U)=\|U\|_2$（实数组可视为复数组，$F_w=F_v$，[ERH] 第 2431–2432 行）。代入定理 2.11 即得右半不等式。
- 每项非负：$B_p$ 按定义是满足 $\mathcal P\le H+\lambda\log F_p$ 的泛函的上确界，$U$ 整时 $F_p(U)\le1$，故 $B_p(U)\le H(U)$。这需要整性；对非整张量只剩完整的不等式，单项可以为负，最低到 $-\lambda\log F_p$。
- $H$ 必须是定理 2.11 中那个一次取定的 $H$，$B_p$ 用同一个 $H$ 定义；$\lambda$ 一般时右端为 $\lambda\log\|U\|_2$。左端依赖于放置，右端不依赖。
- 标量 $U=n\ne0$：$H(n)=0$，$B_p(n)=\log|n|_p=-v_p(n)\log p$，左端 $=\sum_pv_p(n)\log p=\log|n|$，取等。
- 矩阵情形 [推断]：两腿相距 1 的整矩阵 $M$，用 §2.5 的公式，$H-B_p=\log\big(r/\sum_i p^{-v_p(d_i)}\big)$。由算术–几何平均，这不超过 $\frac1r\sum_iv_p(d_i)\log p$；对 $p$ 求和得 $\le\frac1r\log\prod_i|d_i|$，而 $\prod_i|d_i|$ 整除某个非零 $r\times r$ 子式，由 Hadamard 不等式 $\le(\|M\|_2^2/r)^{r/2}$。所以矩阵情形的推论 2.12 只是 AM–GM 加 Hadamard，真正的新内容在三条腿以上的张量上。

[ACH] 中与此相关的另两个结果（本人核对陈述）：

- 引理 A.6（高度估计，第 846 行）：$T_0\ne0$，$\Sigma$ 为含无穷位、2 上位和 $T_0$ 非整之位的有限集，$\delta>0$，$\sum_{v\in\Sigma}n_va_v<0$。则对充分大的 $m$，不可能对所有 $v\in\Sigma$ 同时有 $T_0^m=E_v+Z_v$，$H(Z_v)\le m(H(T_0)-\delta)$，$\log F_v(E_v)\le ma_v$。由它推出包络形式 $\sum_vn_v(p_v(T)-H(T))\ge0$（第 1657–1673 行）。
- 引理 A.11（第 1683 行）：若 $T$ 含 $k$ 个作为因子的二元共享标签，则 $\sum_vn_v(p_v(T)-H(T))\ge\frac12k\lambda\log2$；这是无穷位 $\lambda/2$ 修正的来源。
- 命题 A.12（"bridge inequality"，第 1920 行）：$T\ne0$ 有总维数各为 $d$ 的左腿和右腿（可有别的腿），把左腿左移 $g>0$、右腿右移 $g$ 得 $T'$，$m=H(T)+2g\log d-H(T')\ge0$，$\Sigma_2=\{v\mid\infty\}\cup\{v\mid2\}$。则
$$\sum_{v\in\Sigma_2}n_v\big(\mathbb EP_v(T)-H(T)\big)+\lambda\sum_{v\notin\Sigma_2}n_v\log F_v(T)\ge\frac\lambda2\log d-2m-g\log_2d\,\log\cosh\Big(\frac{\lambda\log2}g\Big),$$
最后一项不超过 $\frac12\log2\cdot\lambda^2(\log d)/g$。

### 2.7 其他新对象（简要定义）

[ATG]：

- 模比较 $\preceq_{\rm M}$、模谱点、模谱平坦（§2.4(ii)）。
- $\mathcal P=\mathcal P_2$（或 $\mathcal P_k$）：在整个平面（$k$-平坦）上对所有普通复（或实）系统取的逐点上确界（定理 1.1，第 250–251 行；第 1446 行）。
- 多项式证书（定义 16.1，第 5693 行，子读者转述）：$V$ 的界为 $u$ 的多项式证书是 $\mathbb Z$ 上的多项式张量 $\Phi$ 及其参数的一个赋值 $z$，使 $V=\Phi(z)$，且对每个复赋值 $z'$ 都有 $\mathcal P(\Phi(z'))\le u$；次数和系数 $\ell^1$ 范数的对数受多项式控制，$\log^+|z_i|\le2^{\mathrm{poly}}$。

[ACH] §B–C（只看陈述，子读者转述）：

- 由无穷位 $P_v$（$\lambda=B^{-1/2}$）定义的归一化对数体积 $v(T)$（定义 B.1）；
- 张量表示之间的度量 $d(A,C)=\|X_{AC}\|_2$，其完备化是 CAT(0)（定理 B.7）；
- 曲面上的输运能量 $J$（定义 C.1）与亚纯输运界（定理 C.29）；
- Hodge 滤过的算术输运定理 H.1。

[ERH] 第 5–20 节的辅助对象（定义要点）：

- 中心标签张量与信号（定义 4.1，第 2216 行）：$T=\sum_{i\in I}e_i\otimes\bigotimes_ae_{f_a(i)}$，第一条腿在原点 $O$；"一点持有一个信号"指在该点可由可得的基指标解码出它；多面体持有指其各顶点持有。
- 低信号 $x_i$（持有多面体 $K_i\ni O$，残差拷贝点 $V_i=v_iD$）、输出 $y_1,\dots,y_n$（"lanes"）、$T^+$、允许额 $\mathcal B_{\rm low}$、每输出超额 $e(T)$（式 (r:normalized)，见 §4.3）。
- 压强（定义 7.1，子读者转述）：$r_Q(N,D,k)=\big(Q(T_{N,D,k})+b\cdot D+ck\big)/N$，$R_Q(T)=\sup\limsup_{N}r_Q$，$Q$ 为几何泛函或有限位泛函，$T_{N,D,k}$ 是 $N$ 个拷贝在给定次数组上的扇区。
- 读/掩码与归一化增量（定义 6.2、定理 6.3、定理 7.12）。
- 知识规则（定理 6.6，仅对 $J$）。
- Bose 测度 $\nu$（投影密度 $1/(4\sinh^2(y/2))$，定理 7.8）。
- 标签（tag）、谱 $\mathrm{spec}_j$、虚谱代数（定义 5.1）。
- 标签证书（定义 9.1）。
- 传感器与激活度（§11）。
- 探针与深度（定义 8.1）。

---

## 3 主要定理

### 3.1 [EG]

- 定理 1.1（欧氏价格）：见 §2.3 末。
- 定理 1.2：每个域上都有每个正有限维的谱平坦。
- 关键中间结论：引理 2.1（固定放置下的价格上界传到 Zariski 闭包）、引理 2.2（严格谱比较）、引理 2.3（域扩张不改变谱点的联合取值）、定理 3.1（在区间上插入新点）、引理 3.2、命题 3.3（放置的联合凸性）、推论 3.4、定理 4.1（shifted crossing：存在 $d_X,d_Y$，$\log_2d_X=nt+o(n)$，$\log_2d_Y=nu+o(n)$，使 $E_{X_+X_-}(d_X)E_{Y_+Y_-}(d_Y)=T_++T_-$，两项在两个割上的秩分别 $\le2^{n\sqrt{S\pm\delta}+o(n)}$，$S=t^2+u^2$）、定理 4.3（CAT(0)）、引理 4.4（平方中点不等式 $d(z,x)^2+d(z,y)^2\ge2d(z,m)^2+\frac12d(x,y)^2$）、引理 5.1（齐次化）、命题 5.2、定理 5.3、定理 6.1（Hilbert 空间上的等距不变价格）、推论 6.2。（子读者转述，编号经核对与 [ATG]、[ERH] 的引用一致。）
- §5.1（ew.tex 第 120–138 行）的 Behrend 提取：三条 $n$ 维导线可限制出大小 $n^{2-o(1)}$ 的对角，从而 $2\delta(\{a,b,c\})\le d(a,b)+d(b,c)+d(c,a)$。

### 3.2 [ATG]

- 定理 2.1（第 457 行，本人读）：设 $Y$ 为共享指标之积，$Y=Z+G+E$，$Z\in2^{-b}\mathbb Z$，$G\in2^q\mathbb Z$（逐元），$\|E\|_F\le\epsilon\|Y\|_F$，整数 $b\ge0$，$q\ge1$，$0\le\epsilon<1$。固定一个割，$r$ 为 $Y$ 的展平秩，则 $Z$ 的展平秩
$$R\ge(1-\epsilon^2)\,r\,\frac{q-\log_2\big(1+\epsilon/\sqrt{1-\epsilon^2}\big)}{q+b}.$$
证明：取误差小的单位块，非零子式按行展开，用整除性得下界 $2^{q(s-R)-bR}$，用奇异值得上界 $(1+\epsilon\sqrt{r/s})^s$。[论文中证明]
- 定理 1.1（第 234 行，本人读）：存在平面上有限点集 $S$ 上复张量的相容普通谱泛函 $H$，$H(D_I(d))=\Delta(I)\log d$，$\Delta(I)$ 为凸包半周长；$\Delta(S)>0$ 时 $H=\Delta(S)\log\varphi_S$，$\varphi_S$ 单调、乘性、对分块直和可加，且 $\varphi_S(V\otimes\mathbf 1_{S\setminus I})=\varphi_I(V)^{\Delta(I)/\Delta(S)}$。令 $\mathcal P$ 为所有这类系统的逐点上确界，$Y$ 为共享指标之积（每个这样的 $H$ 都给 $H(Y)=w(Y)=\sum_\nu\Delta(I_\nu)\log d_\nu$）。若 $Y=Z+G+L$，$Z\in2^{-b}\mathbb Z$，$G\in2^q\mathbb Z$，$\alpha=\log(1+3\|L\|_F/\|Y\|_F)$，$\beta=b/(b+q)$，$\alpha+\beta<1$，则
$$(1-\alpha-\beta)\big(\mathcal P(Y)-\mathcal P(Z)\big)\le(\alpha+\beta)\,\mathrm{diam}(S)\log D_Y+\Delta(S)\log3,$$
$D_Y$ 为 $Y$ 的元的个数（含零）。
- 推论 1.2（第 279 行）：若 $Y^{\otimes n}=Z_n+G_n+L_n$，$b_n/q_n\to0$，$\|L_n\|_F/\|Y\|_F^n\to0$，则 $\liminf\mathcal P(Z_n)/n\ge w(Y)$；若 $Z_n$ 是 $2^{o(n)}$ 个导线积的张量限制之和，则其中某个积的加权导线长 $\ge nw(Y)-o(n)$。例：单位等边三角形三顶点共享 $n$ 比特，需某个加项的导线容量 $\ge3n/2-o(n)$。
- 定理 8.1（第 2030 行，本人核对原文）："Modular approximation of shared labels"。设存在模谱 $k$-平坦，$Y$ 为 $S$ 上共享标签之积，固定偶数 $D\ge2$，$Y=Z+L+G$，$Z$ 的元属于 $D^{-B}\mathbb Z$，$G$ 的元属于 $D^Q\mathbb Z$，$B\ge0$，$Q\ge1$。令 $\epsilon=\|L\|_F/\|Y\|_F$，$\alpha=\log_2(1+3\epsilon)$，$\beta=B/(B+Q)$，$\theta=1-\alpha-\beta$，$\mathcal P_k$ 为整个 $k$-平坦上普通值的上确界。若 $\theta>0$，则
$$\theta\big(w-\mathcal P_k(Z)\big)\le\alpha K_L+\beta K_G+\Delta(S)\,\mathsf h(\theta,\alpha,\beta),\qquad K_A=\max\{0,\mathcal P_k(A)-w\},$$
$K_L,K_G$ 有共同上界 $\chi=\min_{o}\sum_\nu(\log_2q_\nu)\sum_{x\in P_\nu}\|x-o\|-w$。特别地，与 $Y$ 模 2 同余的整张量 $Z$ 满足 $\mathcal P_k(Z)\ge w$。$[ATG]$ 式 (8.1) 在 $k=2$、$D=2$ 时即定理 1.1 的估计。
- 定理 8.3（第 2381 行，子读者转述）：对与 $Y$ 同格式的 $X$，记 Frobenius 余弦 $\gamma=|\langle X,Y\rangle|/(\|X\|_F\|Y\|_F)>0$，则 $\sup_HH(X)+\Delta(S)\log_2(\gamma^{-2})\ge w(Y)$。
- 定理 5.8（第 1279 行）：每个 $d$ 都有模谱 $d$-平坦（第 III 部分）。
- 定理 16.4（阿基米德传递，第 5931 行，本人核对原文）：设 $1/\mathrm{poly}\le g=o(1)$，$P\le H\le2^{\mathrm{poly}}$。不存在一列 $K$ 上大小 $\le H$、与 $X$ 同格式的张量 $T$ 同时满足：(i) 对每个嵌入 $\sigma$，$\sigma(T)$ 有界为 $w+1$ 的证书；(ii) 在某个嵌入 $\iota$ 处 $\|\iota(T)-X\|_F\le2^{-P^{1/5}}$；(iii) 在除 $\iota$ 所在位之外、总权重 $\rho>0$ 的阿基米德位上，$T$ 可被界为 $w-g$ 的证书张量逼近到 $Q$ 比特，$Q\le2^{\mathrm{poly}}$，$\rho Q\ge H/g^4$。（(ii) 也可换成一个模 $2^q$ 的整数形式。）
- 定理 16.7（经有限素数传递，第 6207 行，子读者转述）：$p$ 进版本，条件为 $P\le H\le P\,\mathrm{poly}$，$Q/P$ 超多项式，$\log Q\le\mathrm{poly}$，在 $p$ 上方总权重 $\ge1/\mathrm{poly}$ 的位集合 $\Sigma$ 上 $T$ 被多项式张量在局部点处的值逼近到 $2^{-Q}$，等等。
- 引理 17.1（第 6558 行）：矩阵乘积型两阶段电路的谱界（给出界为 $w-g$、$g=s^{-52}$ 的证书）。
- 附录 A 定理 A.1（第 7023 行，阿贝尔码的高斯割公式）：码张量 $T_C=\sum_{c\in C}\bigotimes_je_{c_j}$（$C$ 为子群）满足
$$H(T;x)=\frac{\sqrt{2\pi}}2\,\mathbb E_g\int_{\mathbb R}\log r_T\big(\{j:g\cdot x_j>t\}\big)\,dt,\qquad r_{T_C}(S)=\frac{|\pi_SC|\,|\pi_{J\setminus S}C|}{|C|}.$$
- 附录 B 定理 B.1（第 7462 行）：带分数的外幂的 logistic 律。

### 3.3 [ACH]

- 定理 A.1：见 §2.6。依赖：引理 A.4–A.5（构造 $H$）、A.6（高度估计）、A.7–A.9（方格放大与模拟）、§A6（提升与不归一化的迹）、A.10（包络）、A.11（共享比特）、§A9（连续性与多次调和性）。
- 命题 A.12：见 §2.6。
- §B–H 的主要结论（只看陈述，子读者转述）：定理 B.7（表示度量的 CAT(0) 完备化）；定理 B.13（模板定理）；定理 C.29（亚纯输运：$\lim_B\frac{2\pi\lambda}d\mathcal L(T;A,D)\le J$）；定理 H.1（算术输运：在 H1a–H1c 及高度条件 $1+\log k+h_b+A=o(\delta S)$ 下，可在两组嵌入中各选一个，使每个检验的平方位移极限相同）。定理 A.1 在 §B（定义 B.1、§B7、引理 B.16 经命题 A.12）与 §H（命题 H.12、H.16，经命题 A.12）中使用。

### 3.4 [MM] 如何使用工具（子读者转述，本人核对了 [ERH] 第 906–957 行的解释）

- 定理 1.1：每个域 $F$ 上方阵乘法指数 $\omega_F=9/4$。推论 1.2：对每个 $n\ge2$，$T_n$ 的几何边界秩 $\ge n^{9/4}$，渐近秩 $=n^{9/4}$，形式算术电路至少需 $\lceil n^{9/4}/2\rceil$ 个非标量乘除门。上界是引用的。
- 机制：矩阵乘法张量是三条导线（三角形）；秩 $r$ 的分解把它表示为三点共享一个标签的张量的限制，由单调性，三边总长乘 $\log n$ 不超过共享标签速率乘 $\log r$。欧氏平坦只给比值 2（[ERH] 第 946–954 行：$3\log s\le\frac32\log R$，即 $R\ge s^2$）。9/4 来自"三臂为 1 的三脚架"：三端点两两距离 2，共享标签速率 $8/3$，$6/(8/3)=9/4$（intro.tex 第 188–190 行）。
- 所用性质：单调性、乘性、直和可加（$\mathrm{soft}$ 规则）、导线=距离、CAT(0) 结构、联合测地凸性、超极限、严格谱比较（[EG] 引理 2.2）。命题 8.1（三脚架下界 $D(a)\ge a_1+a_2+a_3-(a_1^{-1}+a_2^{-1}+a_3^{-1})^{-1}$）是核心。平均宽度律在 [MM] 中不出现。

### 3.5 [ABC] 如何使用工具（子读者转述）

- 主定理 A（有效 abc）：$\epsilon>0$，$N=1+\lceil1/\epsilon\rceil$，互素正整数 $a+b=c$ 满足 $c\le\max\{\mathrm{tow}_6(10^{15}N),\mathrm{rad}(abc)^{1+\epsilon}\}$。它依赖未读的 Vojta 论文。
- 定理 D（"独立证明"）：使 $\log\mathrm{rad}(abc)\le(1-\eta)\log c$ 的三元组所在的区间 $[2^{2^j},2^{2^{j+1}})$ 至多 $\exp\exp\exp(C/\eta)$ 个。
- 定理 9.1 重述 [ACH] 定理 A.1（参数记 $\theta$）。引理 9.2（高度引理，对应 [ACH] 引理 A.6）用两个不等式得矛盾 $0\le\sum_vn_v(\mathbb EP_v-H)\le\theta\sum n_va_v<0$；命题 9.4 给出 $\mathbb F_p$ 上与 $H$ 在固定列表上差 $o(1)$ 的 $H_p$；命题 10.1（联合凸性）、引理 10.2（复制）、推论 10.3、引理 11.1、命题 11.2、引理 12.1 一路推出命题 8.2，进而推出定理 2.1。张量由大整数的 $b$ 进数字、整探针矩阵、有理输运矩阵和 Witt 向量上的解码数据构成。用到的素数是 $abc$ 的素因子与辅助素数 $\ell$，都是局部的。

### 3.6 [ERH]

见 §4。总结构：定理 1.1（ERH）$\Leftarrow$ 引理 3.3（零点给出素数超额）+ 定理 4.2（阿德尔比较）+ 引理 4.3（$J$）+ 定理 5.5（算术上界）+ 定理 5.6（几何构造）。推论 1.2（第 113 行）：Dirichlet $L$ 函数与任意数域上有限阶 Hecke $L$ 函数也满足 RH。

---

## 4 ERH 证明中工具的用法

### 4.1 参数（定义 3.2，第 1619–1649 行）

$K/\mathbb Q$ 为 Galois，$d=[K:\mathbb Q]$，$G=\mathrm{Gal}(K/\mathbb Q)$。有理素数 $q$ 在 $K$ 中完全分裂，其上有主素理想 $(\alpha)$。固定 $h\in G$ 与 $0<\delta<10^{-3}$，
$$a=\tfrac12-\delta,\qquad\xi=\delta/1000,\qquad X\to\infty,\qquad m=q^u\asymp X^a\ (u\in\mathbb N).$$
"带"$L^\circ\subset L\subset[m^{-\xi},m^\xi]$，$\mathcal H\subset[m^{-\xi},m^\xi]$：每个带是至多 $m^B$ 个闭区间之并，长度与间隙 $\ge m^{-B}$；$\mathcal H$ 有 $\asymp\log m$ 个分支，对数长度与对数间隙上下有正常数界；$L$ 是乘法群 $q^{\mathbb Z}$ 的基本域（端点可重叠），$|L|_{\log}=\log q$，$\mathrm{dist}(L^\circ,\mathbb R\setminus L)\ge m^{-B}$，$|L\setminus L^\circ|_{\log}\le m^{-3}$。

### 4.2 素数一侧

记 $F_C=\mathbf 1_C/|C|$，$|E|_{\log}=\int_Edv/v$，
$$S_C(X,s;E)=\sum_{\substack{p\ \text{非分歧}\\ sp/X\in E}}d_p\log p\;F_C(\mathrm{Frob}_p),\qquad d_p=\frac{p-1}{p^2}\qquad(\text{第 1570–1577 行}).$$
$K=\mathbb Q$ 时即 (r:rh-sum)：$S(X,s;E)=\sum_{sp/X\in E}(p-1)\log p/p^2$。

定理 3.1（一个膨胀区间，第 1584–1608 行）。固定 $b>0$。以下等价：(1) $\zeta_K$ 在开临界带内有偏离临界线的零点；(2) 存在 $0<\delta<10^{-3}$、共轭类 $C$、固定 $\ell>0$，使沿某列 $X\to\infty$、对正实数 $m\asymp X^{1/2-\delta}$，存在可测集 $E$ 和区间 $I$（都在 $[m^{-\xi},m^\xi]$ 中），$|E|_{\log}\le b$，$|I|_{\log}=\ell$，满足
$$\inf_{s\in I}S_C(X,s;E)\ge b/d+m^{-1+\xi}.$$
若 (1) 成立，可选 $\delta,C,\ell$ 使对每个给定的 $m(X)\asymp X^{1/2-\delta}$，对所有充分大的 $X$ 都有这样的 $E,I$。反之，在 $\zeta_K$ 的 RH 下，对所有 $\delta,C,\ell$ 及上述范围内的集合与尺度，
$$\inf_{s\in I}S_C(X,s;E)\le|E|_{\log}\Big(\frac1d+O_{K,\ell}(X^{-1/2}m^\xi)\Big).$$
这是"一侧"的等价：只涉及超额，误差在 RH 下是 $X^{-1/2+O(\xi)}$。

引理 3.3（素数超额，第 1686–1702 行）。若 ERH 不成立，则存在 Galois $K/\mathbb Q$ 与 $\delta$，使对任意大的固定 $q$ 有正则数据，对所有充分大的 $X$ 和每个 $s\in\mathcal H$，
$$\sum_{\substack{p\ \text{非分歧}\\ sp/X\in L^\circ}}d_p\log p\sum_{\substack{v\mid p\\ \mathrm{Frob}_v=h^{-1}}}\frac{[K_v:\mathbb Q_p]}d\ \ge\ \frac{\log q}d+m^{-1+\xi}.$$
内层和等于 $F_C(\mathrm{Frob}_p)$，$C$ 为 $h^{-1}$ 的共轭类（式 (a:placeweight)）。

证明要点（本人读，第 1874–2098 行）：在对数尺度上用方差 $cT$（$T=\log X$）的高斯光滑长 $b$ 的区间，零点 $\rho=\beta+i\gamma$ 的贡献约为 $\exp(Tf_\rho(w))$，$f_\rho(w)=(\beta-1)w+\frac c2((1-\beta)^2-\gamma^2)$，高纵坐标被 $-c\gamma^2/4$ 压制，从而孤立出唯一主导零点（或一对共轭）。其贡献 $A_0e^{Tf_{\rho_0}}\cos(\theta_T-\mathrm{Im}\rho_0\log s)$ 随 $\log s$ 振荡，取余弦 $\ge1/2$ 的分支作为 $\mathcal H$（引理 3.5，$E_X=X^{-1/2+7\delta}$）。实零点时用 $\sum_C|C|r_C(\rho)=0$ 选一个留数为正的类。再把光滑权在每个 $\log q$ 轨道上的值当作概率，对圆周上间距 $\asymp m^{-8}$ 的小区间随机选提升，得到 $L$，修边得 $L^\circ$；Hoeffding 加并集界保证超额在整个 $\mathcal H$ 上同时保持。

### 4.3 每输出超额、预算与标签检验（第 5 节）

$T^+$ 是在 $T$ 上为每个低信号 $x_i$ 在 $V_i$ 加一条 $x_i\bmod\alpha$ 的腿，为每个输出 $y$ 在 $D/100$（$D=(1,0)$）加一条记录精确值的腿。计算 $J$ 时只把系数解释到 $\mathbb F_q$；不同的精确值即使模 $\alpha$ 同余也是不同基向量（第 2707–2712 行）。

$$\mathcal B_{\rm low}=(\log q)\sum_i\int\big(V_i\cdot P-h_{K_i}(P)\big)_+d\mu(P)=(\log q)\sum_i\big(W(K_i\cup\{V_i\})-W(K_i)\big),$$
$$e(T)=\frac{J(T^+)-H(T)-\mathcal B_{\rm low}}n\qquad(\text{式 (r:normalized)，第 2715–2722 行}).$$
它不是"秩超额"，而是按输出平均的 $J$ 增量减去 $H$ 和残差拷贝允许额。由约化 $J(T)\le H(T)$ 得 $ne(T)\le J(T^+)-J(T_{\rm low})$。

高度条件 (r:yheight)：对每个输出与每个嵌入，$\log|\sigma(y)|\le m(\log q)/d+o(\log m)$。

角度预算 (r:budget)：低信号数 / $n$ 有拟多项式界，每个 $x_i$ 有对数宽度界 $h_i\ge0$ 和频带 $S_i$（有限个闭区间之并，$\bigcup_aq^aS_i=\mathbb R_{>0}$，$\int_{S_i}dt/t=\log q$，$\inf S_i\ge s_i>0$），且
$$\sum_i\frac{1+h_i}{s_i}\int_{\{P:\ s(P)>0,\ 2V_i\cdot P\ge h_{K_i}(P)\}}s(P)\,d\mu(P)\le n\,m^{2+50\xi}.$$

虚谱代数（定义 5.1，第 2820–2856 行）。剩余特征 $p$ 的域 $k$ 上的交换幺代数 $\mathcal A$，带幺同态 $k^E\to\mathcal A$；每个 $x$ 有闭谱 $\mathrm{spec}_1(x)\subseteq\dots\subseteq\mathrm{spec}_m(x)\subseteq\mathcal M$（$\mathcal M$ 为动量平面的紧化）；$x=0$ 当且仅当末谱为空，$\mathrm{spec}_m(1)\subseteq\{0\}$，和的谱含于并，$k^\times$ 倍不变；乘积规则
$$\tau(xy,P)\ge\min\Big\{m,\min_{\substack{P=P_1+P_2\\P_1\in\mathrm{spec}_m(x),\,P_2\in\mathrm{spec}_m(y)}}\big(\tau(x,P_1)\oplus\tau(y,P_2)\big)\Big\},$$
$\oplus$ 为加法，但 $P_1=P_2=0$ 时为最大值；对每个仿射割有和为恒等的线性投影 $\pi_\pm$ 使谱落在对应一侧。这一条模仿卷积的赋值 $\nu([T^d]uv)\ge\min_{i+j=d}(\nu(u_i)+\nu(v_j))$。

标签检验（定义 5.3，第 2903–2932 行）。任取非分歧有理素数 $p\ge X/m^{5\xi}$、其上算术 Frobenius 为 $h^{-1}$ 的位、$l\in L^\circ$；$k$ 为剩余域，$G=3/4$。初始条件：(1) $T$ 中多面体 $U$ 上持有的 $k$ 值函数在 $h_U(P)>G$ 处通过标签 $m$；(2) 低信号满足：$l\,s(P)\in\mathrm{int}S_i$ 且 $V_i\cdot P>G$ 时 $h(x_i)$ 通过标签 1。检验要求：对每个这样的选择和每个虚谱代数，每个输出 $y$ 的 $h(y)$ 在所有 $s(P)=1$ 的 $P\in\mathcal M$ 处通过标签 $m$。满足尺寸、持有、预算条件并对所有充分大的 $X$ 通过检验的族称为容许族。

定理 5.5（算术界，第 2977 行）。若正则数据满足素数超额不等式（引理 3.3），对任何按定理 4.2 取的 $H$ 和 $(\alpha)$ 处按引理 4.3 取的 $J$，每个容许族满足 $J(T^+)\le H(T)+\mathcal B_{\rm low}+o(n)$，即 $e(T)\le o(1)$。

定理 5.6（几何构造，第 2988 行）。对 $q$ 充分大的正则数据（不需要素数超额），对同样的 $H,J$，存在容许族满足
$$e(T)\ge\frac{\Delta\log q}{100}A-o(A),\qquad A=\lfloor\sqrt{\log m}\rfloor,\qquad\Delta=\frac12\int_2^3\frac{dt}{(1+t^2)^{3/2}}>0.$$
（$\Delta=\frac12(3/\sqrt{10}-2/\sqrt5)\approx0.0271$，子读者算出。）两者矛盾即证定理 1.1（第 3013–3022、11427–11450 行）。

指数 1/2 的来源（第 3035–3049 行）：每个频率 $\asymp1/m$ 的信号对 (r:budget) 贡献 $\asymp m$；$m$ 个数字各一个这样的信号，开销 $\asymp m^2$；要求 $m^{2+50\xi}=o(X)$，即 $(2+50\xi)(1/2-\delta)<1$。

### 4.4 单个素数处的局部不等式（第 9 节）

标签证书规则（定义 9.1，第 5030–5052 行），固定 $1\le m<p$：(1) 实际读出的轮廓在所有标签处有效，$p$ 的倍数在所有标签处接受任何轮廓；(2) 若 $x^p\equiv z\pmod p$ 且 $z$ 在 $M$ 上有实际读出，则 $x$ 有标签 1 轮廓 $L(P)=M(pP)/p$；(3) 和取最小、单信号可取最大或降低；(4)(5) 乘积规则，含式 (r:twotag)。

定理 9.2（标签压强不等式，第 5084–5103 行）。在含 $\pi$（$\pi^{p-1}=-p$）的域上，令 $d_p=(p-1)/p^2$，$\lambda=c/t$，$\beta_p=c\,d_p\log p$，$\mathcal P$ 为满足 $\mathcal P\le H+\lambda\log F_v$ 的 $v$ 处泛函。对有限 $H$ 压强的整 Bose 系统加有限个掩码，每个掩码的输入 $x$ 在初始系统中有标签 $n$ 证书，轮廓 $L$ 满足 $\inf_P(L(P)-F(P))>0$。把每个掩码的截距降低 $n\beta_p$ 得系统 "$-$"，则
$$R_{\mathcal P}(+)\le R_H(-)+O\big(t^{-1}\log(2+t)\big)\qquad(t\to\infty),$$
对 $\mathcal P$ 一致。每个有 $n$ 个标签的掩码，每个幂次的得分减少 $nd_p\log p$（以 $\lambda$ 为单位），而信号本身在 $v$ 处可以全是单位。

$d_p$ 的来源（第 5137–5302 行）：用相位 $e(z)=\exp(\pi z)$ 把标记从抽头转到权重；Legendre 公式 $v_p(\pi^j/j!)$ 的误差为 $O(\log(1+j))$；Frobenius 一步用 Dwork 分裂函数与 Artin–Hasse 指数 $E_p(T)=\exp(\sum_jT^{p^j}/p^j)\in\mathbb Z_p[[T]]$，得 $e(Z-Z^p)$ 的系数满足 $v_p([S^k]W)\ge kd_p$（式 (r:dworkgain)）。

### 4.5 从虚谱代数到有限证书（第 10 节）

定理 10.1（第 5532–5550 行）。在 $p$ 上非分歧位 $v$，对紧集 $D_0\subseteq\mathcal M$、连续 $g:D_0\to(0,\infty)$、整标签函数 $z$、标签 $1\le n\le m$：若对每个 $P\in D_0$，以 $G=g(P)$ 为间隙的初始约束迫使 $z\bmod p$ 在每个虚谱代数中于 $P$ 通过标签 $n$，则对每个 $\epsilon>0$，存在积分界 $\le\epsilon$ 的虚程序给 $z$ 一个单一轮廓 $L_z>g$（于 $D_0$）上的标签 $n$ 证书。证明用反证和失败点的极限代数；本人未读证明。

### 4.6 激活不等式：乘积公式在这里使用（第 11 节）

数据（第 5834–5850 行）：数域 $K$，中心标签张量 $T$，有限个 $\mathcal O_K$ 值标签函数，标签上限 $m$，按定理 4.2 取 $H$；此处既不需要素数计数，也不需要选数字素数。传感器是带两个分段线性子句 $f,g$ 的掩码，激活度 $k=(\text{总抽头次数}-\text{行次数})/(tN)$，$D_f=(f$ 上抽头总次数$)/(tN)$，系数 $[Y^e] (z+Y)^aY^b=\binom a{a+b-e}z^{a+b-e}$，故 $0\le k\le D_f$。

引理 11.1（第 5902–5917 行）：近最优扇区 $A$ 是整的，在每个无穷位
$$\overline{\frac{\log F_v(A)}{tN}}\le\sum_{\text{所有传感器}}\Big(\bar kh_z+\bar k\log\frac{e\overline{D_f}}{\bar k}\Big).$$

增益（第 6025–6037 行）：选 $p>m$ 上的有限个位 $v$，对每个新面 $i$ 取 $n_i(v)\in\{0,\dots,m\}$（正值需要相应的证书），
$$\gamma_i=\sum_vn_v\,n_i(v)\,d_p\log p .$$

定理 11.2（激活不等式，第 6041–6051 行）。在可微点与相应近最优扇区上，
$$\sum_ib_i\gamma_i\le\sum_{\text{所有传感器}}\Big(\bar kh_z+\bar k\log\frac{e\overline{D_f}}{\bar k}\Big),\qquad b_i=\partial_iB\ge0,\quad\sum_{i\in\text{一个传感器}}b_i=\bar k .$$
证明（第 6053–6158 行）：在每个选定位上用定理 9.2 与推论 9.4 做局部比较，然后把定理 4.2 的 (r:PF) 用于同一个在特征零中近最优的扇区 $A$，未选定的有限位因整性贡献非正项，丢掉；无穷位用引理 11.1；除以 $c$ 并令 $c\downarrow0$。

推论 11.3（第 6172–6191 行）：设每个新传感器的激活面上 $\gamma_i\ge\Gamma_W$。对任意 $a>0$，$a\sum_{\rm new}\bar k\le U+\sum_{\rm new}\overline{D_f}\exp(h_z+a-\Gamma_W)$；若 $\Gamma_W\ge h_z+r$，$r>0$，则 $\frac r2\sum_{\rm new}\bar k\le U+e^{-r/2}\sum_{\rm new}\overline{D_f}$，且归一化压强增量 $B\le\sum_{\rm new}P_W\bar k$。单个传感器时 $\bar k\le e\overline{D_f}\exp(h_z-\Gamma_W)$，即"零点多于极点"在这里变成"使用的次数比例随 $\Gamma_W-h_z$ 指数衰减"（第 6202–6212 行）。

### 4.7 超额只在第一阶段使用（第 12 节）

第 6243–6249 行：在 $X^{-1}\mathcal H$ 中的尺度上，重数 $m$ 给出
$$\Gamma_W\ge m\Big(\frac{\log q}d+m^{-1+\xi}\Big)\qquad\text{对比}\qquad h_z\le m\frac{\log q}d+o(\log m),$$
所以余量 $r=m^\xi/2$。三阶段表（第 6398–6408 行）：

| 阶段 | 深度 | 批数 | 余量 $r$ | 余量来源 |
|---|---|---|---|---|
| 1 | 1/2 | $\asymp\log m$ | $m^\xi/2$ | 素数超额 |
| 2 | 1/5 | $\lceil C_0\log m\rceil$ | $\gg\log m$ | 第一阶段的读出 |
| 3 | 1/16 | $O(m^2)$ | $\gg C_0\log m$ | 第二阶段的读出 |

第一阶段的增量（第 6467–6477 行）：
$$\ll\frac{m^\xi}{Xr}\Big(nm^{2+60\xi}+e^{-r/2}nXm^\xi\log m\Big)=o(n),$$
用到引理 12.1（低传感器对 (r:arch) 的贡献 $\le nm^{2+60\xi}$）与 $1/(1/2-\delta)-2>60\xi$。原文："Only this stage uses the excess in the prime sum."

第二、三阶段（第 6480–6557 行）：在更小尺度上用固定域的 Chebotarev 素数定理（只要极限，不要误差项）恢复主项，再用两组不相交的素数——Frobenius 为 $h^{-1}$ 的位和完全分裂素数——借前一阶段的读出得到余量 $m(\log q)/d-1+\kappa B_0$，$\kappa=r_1/(2d)$。最后取辅助完全分裂素数 $\ell$，$m^2\le\log\ell\le2m^2$，让第三阶段的核心覆盖 $\mathbb R_{>0}/\ell^{\mathbb Z}$。§12.3 用 $\mathbb F_\ell$ 插值恢复精确输出，再在 $(\alpha)$ 处约化；定理 5.5 的证明在第 6681–6692 行。

### 4.8 几何构造（第 13–20 节，子读者转述，命题 14.3 与 §14 结尾经本人核对）

- 输出写成 $y=Y_0+\beta_mY_1$，$Y_1$ 是 $A$ 个额外的 $q$ 进数字（受 (r:yheight) 允许，因 $A\log q=o(\log m)$）；$w=y-\sum_{j=m}^{N-1}z_j$，$N=\lfloor m^{1+2\xi}\rfloor$，每个 $z_j$ 依赖独立的标签组，需要在 $p$ 处得到全部 $m$ 个标签，又要在模 $q^N$ 意义下可换成 $\beta_jo_j$ 而不改变读出 $J$ 增量。
- 孔径 $\Omega=\{s>0,\ 2\le r/s\le3\}$，$\Delta=\int_\Omega s\,d\mu$；允许轮廓 $0\le F\le s_+$，$F=s$ 于 $\Omega$（式 (a:F)）。
- 定义 13.1（全数字电路）与定理 13.2（数字定理：对 $m\le j<N$ 存在全数字电路），由定理 17.1（低数字直接给出；$j\ge N/2$ 给出"高种子"）与定理 20.1（种子升级为全数字电路）推出。
- 命题 14.3（组装估计，第 7302–7312 行，本人核对）：
$$e_v(T)\ge vA\Delta\log q-N(I_F-\Delta)\log q-\log|\mathcal C|-\sum_{j=m}^{N-1}\Big(b_j+\frac{\varepsilon_j}{\tau_j}+\tau_jI_F\log q\Big),$$
$\mathcal C$ 为进位的取值集。取 $v=1/100$，各误差为 $o(1)$，$\log|\mathcal C|=O((1+\log\log m)^{C_0})=o(A)$，得定理 5.6（第 7516–7520 行）。原文还指出任意正整数 $A=o(\log m)$ 都可以（第 7528–7531 行）。
- 用到的 $H,J$ 性质：复制界（引理 6.1）、读出的归一化增量与基线公式（定理 6.3）、知识规则中的最大规则（定理 6.6，需要特征 $q$）、$\mathrm{soft}$ 和规则（引理 7.2）、平坦宽度律（引理 16.2，引 [EG] 定理 5.3）、CAT(0) 扩张与联合凸性（第 16 节，引 [EG] §§2.1–2.3、命题 3.3、推论 3.4、定理 4.3）、反射（推论 16.9：在两页上放同一标签，$t(\Delta_{A_1\cup B_2}(D))=W(A\cup B')\log D$，$B'$ 为 $B$ 的反射）。

### 4.9 对委托中四条描述的核对

| 原描述 | 核对结果 |
|---|---|
| 素数处的重数来自 Fermat 同余 $z^p\equiv z\pmod p$ | 基本对，需补充。所用同余是在 Frobenius 为 $h^{-1}$ 的位 $v\mid p$ 处 $h(x)^p\equiv x\pmod v$（第 1668–1670、6367–6371 行）。它只给每个因子一个标签（定义 9.1 规则 2）。$m$ 个标签来自 $q$ 处的 Frobenius（$b^m\equiv b\pmod q$，$m$ 是 $q$ 的幂）加上乘积规则与角度分离（第 1253–1407 行）。每个标签的价值 $d_p\log p$ 来自 Dwork/Artin–Hasse 估计（定理 9.2）。 |
| $S(X,s;E)=\sum_{sp/X\in E}(p-1)\log p/p^2$，$E$ 为区间之并，$\int_Edt/t=\log q$，对带中每个膨胀 $s$ 都要求 | 对（式 (r:rh-sum)，第 666–673 行）。一般数域时带 Frobenius 类权 $F_C(\mathrm{Frob}_p)$（第 1570–1577 行），比较的主项是 $(\log q)/d$。$E=L^\circ$ 是 $q^{\mathbb Z}$ 基本域修边后的核心，$|L|_{\log}=\log q$，$s$ 跑遍 $\mathcal H\subset[m^{-\xi},m^\xi]$（$\asymp\log m$ 个分支）。 |
| 偏离零点给出 $S\ge\log q+m^{-1+\xi}$，$m\asymp X^{1/2-\delta}$ | 对（引理 3.3）。精确形式是 $S\ge(\log q)/d+m^{-1+\xi}$，对所有 $s\in\mathcal H$ 同时成立；$\xi=\delta/1000$；$m=q^u$。定理 3.1 给出等价，以及 RH 下的反向界 $X^{-1/2}m^\xi$。 |
| 张量几何从 $A=\lfloor\sqrt{\log m}\rfloor$ 个额外数字得到秩超额 $e(T)\ge c_0A-o(A)$ | 量的名称要改：$e(T)$ 是"每输出超额"（式 (r:normalized)），是 $J$ 的增量减 $H$ 减残差允许额，不是秩。常数 $c_0=\Delta\log q/100$，$\Delta=\frac12\int_2^3(1+t^2)^{-3/2}dt$，$1/100$ 来自末拷贝点 $D/100$。这是定理 5.6，构造中不使用素数超额。与之对立的定理 5.5 给出 $e(T)\le o(1)$。 |

---

## 5 证明结构（带标注）

标注：[论文中证明]；[论文中引用]（注明引自何处）；[论文中只是断言/未给出]。

### 5.1 [ERH] 定理 1.1

1. 归约到 Galois 域：命题 3.4（Heilbronn 特征、Foote–Murty）。[论文中证明，引 Brauer、Hecke 理论]
2. 显式公式 (a:explicit) 及余项估计。[论文中证明，引 Lagarias–Odlyzko 与 Neukirch 的标准解析理论]
3. 引理 3.5（高斯光滑孤立一个零点）与引理 3.3（随机构造 $L^\circ$）。[论文中证明，引 Hoeffding]
4. 定理 4.2（阿德尔比较）。[论文中证明，核心引 [ACH] 定理 A.1(1)–(3)]
5. 引理 4.3（$J$）、引理 4.4（联合凸性）。[论文中证明]
6. 定理 5.5：第 6–8 节（读出、压强、探针）→ 定理 9.2（局部不等式）→ 定理 10.1 → 定理 11.2 与推论 11.3 → 第 12 节三阶段与插值。[论文中证明]；其中第 6 节引 [EG] 引理 2.1、2.3 与 CHNVZ，引理 6.5 引 Hesselholt 的 Witt 向量引理。
7. 定理 5.6：定理 17.1 + 定理 20.1 ⇒ 定理 13.2 ⇒ 命题 14.3 + 引理 14.1 ⇒ 定理 5.6。[论文中证明]；第 16 节依赖 [EG] 的谱空间工具（CAT(0) 扩张等）。[论文中引用]
8. 最终矛盾（第 11427–11450 行）。[论文中证明]

子读者标出的简略处：引理 16.4 的切锥论证（第 8259–8266 行，推给 [EG] 引理 4.4 的证明）；命题 14.3 中"三份额掩码相当于逐位带进位读出"一句是断言（第 7390–7393 行）[论文中只是断言]；第 10834 行一处不等式写成 $m\eta\gg m^{1+\xi}$，按定义两者同阶，但实际需要的较弱比较成立。

### 5.2 [ACH] 定理 A.1 与 [ERH] 定理 4.2

1. $H$ 的构造：引理 A.4（引 Strassen；Wigderson–Zuiddam 定义 2.4、3.1、定理 3.22 与 4.16）、引理 A.5（引 [ATG] 定理 5.8、引理 5.5、命题 5.7）。[论文中证明，依赖引用]
2. 高度估计引理 A.6：§A3–A6，方格放大（引理 A.7，用 Sturm 的 CAT(0) 重心）、边界张量（引理 A.8）、分块模拟（推论 A.9）、随机化提升与不归一化的迹。[论文中证明]；子读者认为这是最密的部分，量词顺序只在行文中交代（第 1305–1311 行）。
3. 包络 $p_v$ 与引理 A.10。[论文中证明，改写 [MM] §5.2]
4. 包络乘积不等式（第 1657–1673 行）与引理 A.11（奇偶校验构造给出每个共享比特 $\frac12\lambda\log2$）。[论文中证明，引 [ATG] 定理 A.1 与 §8.2]
5. 同时选取分布：闭条件 + 紧性。[论文中证明，改写 [ATG] 推论 8.4]
6. 连续性、多次调和性、平移平均（§A9）。[论文中证明]
7. [ERH] 定理 4.2：限制到子域 + 紧性。[论文中证明]

### 5.3 [ATG] 定理 1.1

定义 5.1 → 引理 5.2、5.3 [论文中证明，关键步引 Wigderson–Zuiddam 定理 3.22] → 命题 3.1、引理 6.2 → 定理 6.1 → 引理 7.1（引 Kirszbraun 型 CAT(0) 扩张：Lang–Schroeder、AKP 定理 5.4）→ 引理 8.2 → 定理 8.1 → 式 (8.1)，再加定理 5.8（第 III 部分）去掉"存在模平面"的假设。[论文中证明]；第 III 部分大量依赖"同 [EG] §§8–16"的改写，[EG] 引理 10.2、14.2 等直接引用 [论文中引用]；port graphs 从有限域谱空间到 CAT(0) 模空间的转移只用约 30 行论证（第 3247–3278 行）。

### 5.4 [EG] 定理 1.1

定理 1.2（存在各维谱平坦）[论文中证明]，其中立方体排除只有四句论证 [论文中只是断言/简略]；第 9–16 节的 RAM 控制与计数高度压缩。然后引理 5.1、定理 5.3、定理 6.1 ⇒ 定理 1.1。[论文中证明]；定理 5.3 一般情形依赖的 $t\downarrow0$ 版齐次化只是断言（ew.tex 第 236–242 行，子读者转述）[论文中只是断言]。

---

## 6 与我们问题的关系

### 6.1 问题

对高度 $t$ 处的窗口 $[t,t+H]$，$H\asymp2\sqrt t$，$x=e^dt/(2\pi)$，$d\in[1.5,3.5]$，需要
$$\sum_{0<|h|\lesssim x/H}w(h)\,e^{-iht/x}\sum_{n\asymp x}\frac{\Lambda(n)\Lambda(n+h)}n$$
在每个窗口上相对精度约 $\log t/\sqrt t$ 的抵消。这是带振荡权的平均 Hardy–Littlewood 命题，精度超出 RH；等价于 $\alpha=1+d/\log(t/2\pi)$ 处、逐窗口的零点对关联。

### 6.2 旧评估逐条核对

旧评估说：这些工具对"随膨胀保持的区间并"上的加权素数和给出一侧的、对素数线性的上界，强度为 RH（精度 $X^{-1/2+\delta}$）；对素数对、双线性素数和、对关联一无所得。

- "一侧"：对。[论文原文] 定理 5.5 只排除超额；定理 3.1 的 (2) 只写 $\ge b/d+m^{-1+\xi}$。亏缺一侧不是由张量方法处理的，而是在引理 3.5 中通过显式公式里主导零点的余弦相位选出贡献为正的膨胀带（第 1957–1975 行），实零点时选一个留数为正的 Frobenius 类（(a:realclass)）。
- "对素数线性"：对。[论文原文] 所有进入的素数量都是 $\sum_pc_p\log p$ 型，$c_p\ge0$：$S_C$ 中 $c_p=d_pF_C(\mathrm{Frob}_p)\mathbf 1_E(sp/X)$；激活不等式里 $\gamma_i=\sum_vn_vn_i(v)d_p\log p$，$n_i(v)\in\{0,\dots,m\}$；乘积公式（定理 4.2）是各位局部间隙之和，每项只依赖一个位。
- "RH 强度"：对，而且是设计上的。[论文原文] 定理 3.1 是等价命题，RH 下误差为 $O(X^{-1/2}m^\xi)$；指数 1/2 来自预算 $m^{2+50\xi}=o(X)$（第 3035–3049 行）与第一阶段增量 $\ll m^\xi\cdot nm^{2+60\xi}/(Xr)$（第 6467–6477 行）。
- "随膨胀保持"：对。[论文原文] 同一个 $E$ 要对整个带 $\mathcal H$（$\asymp\log m$ 个分支）上的每个 $s$ 都有超额，因为同一张量的不同部分（不同面）用不同的膨胀（第 682–684、1196–1199、6453–6465 行）。
- 需要补充的一点 [论文原文]：第二、三阶段还用到不带误差项的 Chebotarev 素数定理（$s\downarrow0$ 时的极限，第 6510–6522 行），以及完全分裂素数在 Frobenius $w^p\equiv w$ 下借用早期读出。这些都仍是对单个素数线性、权非负的。
- "对素数对、双线性和、对关联一无所得"：对。证据见 6.3。

### 6.3 (a) 是否有关于素数对、$\Lambda$ 的双线性型、超 RH 精度短区间、零点对关联的结果或技术

结论：没有。

- [论文原文] [ERH] 中唯一的定量素数结论是定理 3.1、引理 3.3、引理 3.5 和附录推论 A.1。推论 A.1（第 11501 行起）是在已证 RH 的前提下的标准推论：Galois 扩张 $L/F$、共轭类 $C$，当 $0<h\le x$ 且 $h\ge c\sqrt x(H_L+n_L\log(x/h))$ 时，$\#\{\mathfrak p\in\mathcal P_C:x<N\mathfrak p<x+h\}\gg\delta_Ch/\log(2x)$。这就是 RH 的 $\sqrt x\log x$ 级别，没有超出 RH。
- [论文原文] [ERH] 第 13–20 节（几何构造）明说不需要素数超额（第 6882–6883 行）；第 6–8 节、13–20 节中出现的素数只有固定素数 $q$、辅助素数 $\ell$ 和标签检验中的单个检验素数 $p$（子读者全文检索与阅读）。
- [论文原文] [ATG]、[ACH]、[EG] 都不计数素数。三名子读者分别对全文检索 prime、zeta、L-function、bilinear、correlation 等词：[ATG] 中的"素数"只作为 $p$ 进位出现（第 16.2 节以后），"correlation"指 Frobenius 余弦（定理 8.3）；[ACH] 中只出现 $\mathrm{diag}(1,p)$ 的例子和"添加两个新素数的平方根"以造不相交的采样位；[EG] 中只有 Behrend 无 3 项等差子集和特征 $p$。我本人读过的部分（[ATG] 第 I 部分、[ACH] §A1、[ERH] 第 1–5、9、11、12 节）与此一致。
- [论文原文] [ABC] 与 [MM] 同样没有素数和、素数对或零点（子读者核查）。[ABC] 中用到的素数是 $abc$ 的素因子，作用于局部节省。
- [推断] 零点对关联：[ERH] 对零点的使用只是"用方差 $\propto\log X$ 的高斯光滑孤立出实部最大的那个零点（或一对共轭零点）"（引理 3.5），用的是单个零点的贡献 $e^{(\rho-1)t}$ 的符号。没有对零点对 $\gamma-\gamma'$ 的任何统计，也没有逐窗口（固定高度 $t$ 附近）的分辨。

### 6.4 (b) 要得到双线性或成对信息，方法需要改变什么，阻碍在哪里

1. 局部性（每个位单独）。[论文原文] 乘积公式的形式是 $\sum_vn_v(\text{第 }v\text{ 处的间隙})\le\lambda\cdot\text{高度}$，每处间隙只由该位的泛函 $P_v$ 决定；证书规则（定义 9.1）全部在单个位 $v$ 上，节省来自该位的同余 $h(x)^p\equiv x\pmod v$。[推断] 因此方法能"计数"的素数集合，只能是由单个素数本身的条件刻画的集合：Frobenius 类（经 Chebotarev，可含同余条件）与大小窗口 $sp/X\in E$。$\sum_n\Lambda(n)\Lambda(n+h)=\sum_p\log p\cdot\Lambda(p+h)$ 中，权 $\Lambda(p+h)$ 不是 $p$ 在任何固定有限扩张中的 Frobenius 条件，也不由 $p$ 模任何数决定，所以不能写成这类局部证书。要处理成对量，需要一个把两个位（$p$ 与 $p+h$）耦合起来的局部节省机制，即一个"二点"的比较不等式；论文的阿德尔结构里没有这样的项，各位的分布是分别选取的（[ACH] 定理 A.1，"at each place"）。
2. 一侧性与正性。[论文原文] 方法只排除正的超额，节省权 $n_i(v)d_p\log p\ge0$。[推断] 我们需要的是带振荡权 $e^{-iht/x}$ 的抵消，即两侧控制。[ERH] 的另一侧靠线性素数和的显式公式（主导零点给出确定符号的余弦），对二元和 $\sum\Lambda(n)\Lambda(n+h)$，Montgomery 型显式公式把它连到零点对的二次和上，不存在"一个零点给出一个有符号超额"的结构，因此第 3 节的"零点 ⇒ 持续超额"一步没有类比。
3. 精度上限。[论文原文] 重数 $m$ 受 $m^{2+O(\xi)}=o(X)$ 限制，可检测的超额是 $m^{-1+\xi}\approx X^{-1/2+\delta'}$，与 RH 等价（定理 3.1）。[推断] 因此对线性和，这套方法从结构上就拿不出比 RH 更多的信息；要超过 $\sqrt X$ 需要新的角度预算（每个频率 $1/m$ 的信号付出 $\asymp m$ 的代价是第 5 节明写的瓶颈）。
4. 主项的匹配。[论文原文] 证明里主项相消依赖一个巧合：长为 $\log q$ 的对数区间上 $\sum d_p\log p$ 的平均 $(\log q)/d$ 恰好等于 $(\alpha)$ 处每个数字的对数大小（§3.6 与第 3024–3033 行）。[推断] 成对和的主项含奇异级数 $\mathfrak S(h)$ 与权 $w(h)$，没有"每数字高度"那样的对应物，乘积公式的高度一侧无法与之配平。
5. 乘法性。[推断] 底层的不变量是赋值（乘积公式 $\sum_vn_v\log|c|_v=0$ 的张量推广），是乘法的。[ERH] 中唯一的加法结构在辅助整数上：Vandermonde 行列式 $\prod_{i<j}(y_j-y_i)$ 的素因子（§2.1）、数字与进位。[我的判断] §2.1 的模型在形式上与 Gallagher 的 larger sieve（用差的乘积加乘积公式）同类，张量几何的作用是在保持非零（"秩增长"）的同时给每个素数加上重数。这类筛法式上界受奇偶性障碍限制，与一侧性一致。论文本身没有提 Gallagher，这一类比是我的判断。
6. 窗口局部化。[推断] [ERH] 在对数尺度上用宏观的高斯光滑（方差 $cT$），只看实部最大的零点，不对固定高度 $t$ 的零点分布作分辨，因此即使把方法推广到二元和，也还需要逐窗口的局部化机制。

[我的判断] 这些论文对我们问题的实际用处是间接的：RH 与 Dirichlet/Hecke $L$ 函数的 GRH 在这里作为定理给出（[ERH] 定理 1.1、推论 1.2），我们推导中凡以 RH 为前提的部分都可以去掉"在 RH 下"；附录推论 A.1 给出 Chebotarev 型短区间素数的显式形式。但我们卡住的那一步——逐窗口、带振荡权、精度超过 RH 的平均 Hardy–Littlewood，即 $\alpha$ 略大于 1 处的局部对关联——在这些论文中既没有结果，也没有可移植的技术。

### 6.5 一段话结论

旧评估经原文核对成立。这些论文的算术核心是一个张量版乘积公式（[ACH] 定理 A.1，[ERH] 定理 4.2），每个位的局部间隙非负、加权和不超过高度；ERH 的证明用它把"每个位 $p$ 上由单素数 Frobenius 同余得到的节省 $n(v)d_p\log p$"加起来，与输出的高度 $m(\log q)/d+o(\log m)$ 比较，而素数超额 $m^{-1+\xi}$、$m\asymp X^{1/2-\delta}$ 是 RH 强度，且由定理 3.1 与偏离零点等价。素数只以非负线性组合进入，每项只依赖一个素数；张量几何（$H$、$J$、宽度律、复制界、反射）全用在"保留额外数字带来的增量"这一构造侧，与素数无关。没有任何素数对、$\Lambda$ 的双线性型、超 RH 短区间或零点对关联的内容。要触及成对信息，至少需要一个耦合两个位的局部节省机制（$\Lambda(p+h)$ 不是 Chebotarev 条件）、两侧而非只排除超额的输出、突破 $m^2\ll X$ 的预算，以及与奇异级数主项配平的高度一侧；这些都不在现有框架内。

---

## 7 没读的部分及原因

- 2c4c41b 中其余论文：Monodromy and algebraic relations among periods、Schanuel's conjecture、Mumford–Tate、Algebraic independence of odd zeta values（只读了 README：它用 Monodromy 一篇的单值轨道定理）、Leopoldt and Gross–Kuz'min、p-adic Schanuel、Vojta and strong Bombieri–Lang、Effective Zilber–Pink。原因：它们是工具的应用而非工具本身；按 history.md，它们用的是 [ATG]/[ACH]（特别是 [ACH] 的 Hodge 滤过部分），且都不涉及素数分布。Vojta 一篇是 [ABC] 定理 A（显式界）的依赖，未读。
- 11 月 24 日 family 379 的其他论文（VP 与 VNP、Hamiltonian cycle 与 permanent 的电路下界、有限 Fourier 变换、带上整数乘法、sunflower 界）：使用 [EG]，与本问题无关。
- [ACH] §B–H 的证明（约 14800 行，Hodge 滤过的比较）：只看了定理陈述（子读者）。原因：篇幅大，且与素数无关。
- [ATG] 第 III 部分的证明细节：子读者读过，但其中大量步骤是"同 [EG] §§8–16"，要真正核实需对照 [EG] 逐段检查，未做。
- [EG] 第 II–III 部分（立方体排除到对角论证）：子读者读过，我未核对。
- [MM] 第 II–IV 部分（排序、查表、arity 集中、网络体积）：只读陈述（子读者）。
- [ABC] 第 2–8、13–17 节的证明：只读了与张量几何相关的部分与陈述（子读者）。
- [ERH] 中由子读者代读、我未亲自核对的部分：第 6–8 节、第 13 节、第 15–20 节的证明；第 9 节后半（5322–5500，两因子标签相加）、第 10 节定理 10.1 的证明、§12.3 抽取的大部分（6571–6680）、§12.4（6694–6877）。
- Lean 文件：没有打开，也没有运行任何代码。`lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean` 是 ERH 的形式化陈述（116 行），未读；CONTENTS 中 family 384 链接的 `lean/docs/384.md` 未读。
- paper.pdf：未读、未编译，所有阅读都基于 LaTeX 源码；涉及页码的引用（如 [EG] "§5.1 pp. 24–25"）未在 PDF 上核对。
