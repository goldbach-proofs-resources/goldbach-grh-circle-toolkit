> **镜野诗缇SiTsk.、小王123 · 研究手稿 v1**　[目录](../../attempts/2026-12-16-triangle-log-saving-v1.md) · [来源与 MIT 许可](../../attribution.d/2026-12-16-triangle-log-saving-v1.md)　文中结论及证明状态为原稿记录，未经本库认证。

# 算术一侧的引理：奇异级数在频带里的能量

放大律把零点对带的方差拆成算术部分和随机部分。本文件处理算术部分，即奇异级数在一个频带里的均方。数值核对见 arith_lemma_check.py 和 arith_lemma_check_out.txt；研究记录见 rs_maier.md 的条目"算术一侧的引理"。

## 0. 结论

- [引理 1，已证] $K'$ 是 Farey 分数权重 $\mu^2(q)\varphi(q)^{-4}$ 在 $0$ 附近的密度常数：$\nu((0,\beta])=\tfrac{K'}{3}\beta^3+O_\varepsilon(\beta^{7/2-\varepsilon})$。
- [引理 2，已证] 带里的 Farey 分数彼此分辨得开时，加窗奇异级数在该带的能量等于对角和，相对误差 $O(N^{-\varepsilon})$。条件是 $\theta\ge N^{-1/2+3\varepsilon}$，换成带高是 $h\ge\pi N^{1/2+3\varepsilon}$。
  放大律的算术部分在这一段严格成立，而这正是算术部分大的一段。
- [命题 3，已证，弱] 对一切带，能量 $\ll(\log N)(\log\log N)^2(N\theta^3+\theta\log N)$。
  在分辨不开的带里，这只说明算术部分不超过随机部分的 $(\log\log N)^2$ 倍。
- [启发 + 数值] 分辨不开的带（$z:=\theta\sqrt N\ll1$）里，能量比对角和小，比值约为 $c_*z$。
  数值上斜率 $1.00\pm0.08$，$c_*\approx1.3$；在没用过的 $N_0=2\cdot10^7$ 上先登记再检验，斜率 $1.08\pm0.10$。机制是无平方因子数在短区间里的方差按 $H^{1/2}$ 增长。
- 缺口：论文表述要用 $h\le T_b\approx1.35\sqrt N/\log N$ 的带，那里 $z\lesssim0.43/\log N$，只有命题 3 的弱界。
  要把启发变成定理，需要加权无平方因子数的短区间方差上界。对无权的 $\mu^2$，GMRR 定理 3 在黎曼假设下给出全范围的界；推广到我们的权重之后，所有带都能覆盖（§5.3，未做）。随机一侧（零点的四点关联）不在本文件范围内，缺口不变。

## 1. 记号

- $e(x):=e^{2\pi ix}$；$c_q(n):=\sum_{1\le a\le q,(a,q)=1}e(an/q)$ 是 Ramanujan 和。
- 奇异级数 $\mathfrak S(n):=\sum_{q\ge1}\mu^2(q)\varphi(q)^{-2}c_q(n)$，$n\ge1$。
  - 对偶数 $n$，$\mathfrak S(n)=2C_2\prod_{p\mid n,\,p>2}\frac{p-1}{p-2}$；对奇数 $n$，$\mathfrak S(n)=0$。其中 $C_2:=\prod_{p>2}(1-(p-1)^{-2})=0.6601618\ldots$。
  - 记 $g(d):=2C_2\prod_{p\mid m}(p-2)^{-1}$，$d=2m$，$m$ 为奇的无平方因子数；其余 $d$ 记 $g(d):=0$。则 $\mathfrak S(n)=\sum_{d\mid n}g(d)$，且 $\sum_dg(d)/d=1$。
- Farey 测度 $\nu:=\sum_{q\ge2}\mu^2(q)\varphi(q)^{-4}\sum_{1\le a<q,\,(a,q)=1}\delta_{a/q}$，是 $(0,1)$ 上的有限测度。
- 常数：
  - $f_p:=(p/(p-1))^4$，$\lambda_p:=(1+f_p/p)^{-1}$；
  - $\kappa_4:=\prod_p(1-1/p)(1+f_p/p)=11.54293\ldots$；
  - $K':=\kappa_4\prod_p\bigl(1+\lambda_p/(p^3-1)\bigr)=12.00582\ldots$。
- 窗与变换：
  - $\Phi\in C_c^\infty((0,\infty))$，实值；$\widehat\Phi(\xi):=\int\Phi(t)e(-t\xi)\,dt$。Φ 是实值，所以 $|\widehat\Phi|$ 是偶函数，且 $\|\widehat\Phi\|_2=\|\Phi\|_2$。
  - 对 $N\ge2$：$F_N(x):=\sum_{n\ge1}\Phi(n/N)\bigl(\mathfrak S(n)-1\bigr)e(nx)$。
- 带权：
  - 取 $\delta\in(0,1]$，$W\in C_c^\infty((1,1+\delta))$，$0\le W\le1$；令 $w_\theta(x):=W(x/\theta)$。
  - 带能量 $\mathcal E_N(\theta):=\int_0^1|F_N(x)|^2w_\theta(x)\,dx$；对角和 $\mathcal D_N(\theta):=N\|\Phi\|_2^2\int w_\theta\,d\nu$。
- 分辨参数 $z:=\theta\sqrt N$。在放大律的记法里，第 $m$ 带在 $N$ 处对应 $\theta\in[e_m,e_{m+1}]/(\pi N)$，所以 $z=h/(\pi\sqrt N)$。

与放大律的对应：第二期登记里的
$$\mathrm{MS}_{\rm arith}(m,N)=\frac{K'}2\int_{I(N)}\frac{\theta^2}{\sin^2\pi\theta}\,d\theta$$
来自这样的计算：$A(N)/N$ 在 $\pm\theta$ 处的分量振幅为 $\mu^2(q)/(\varphi(q)^2\sin\pi\theta)$。
它对应的加窗量是 $\frac1{2N\|\Phi\|_2^2}\int|F_N(x)|^2\frac{w_\theta(x)}{\sin^2\pi x}dx$；式中 $F_N$ 的窗是 $t\Phi(t)$，对应 $(n-1)/N$ 这个因子。
推论 2.1 处理的就是这个量。

## 2. 引理 1：$K'$ 的来源

**引理 1.** 对 $0<\beta\le1/2$ 和任意 $\varepsilon>0$，
$$\nu((0,\beta])=\frac{K'}3\beta^3+O_\varepsilon\bigl(\beta^{7/2-\varepsilon}\bigr).$$

**证明.**

(i) 改写求和顺序。分数 $a/q\in(0,\beta]$ 化到最简后 $a\ge1$、$q\ge a/\beta$；因为 $\beta\le1/2$，自动有 $q\ge2a\ge2$ 和 $a<q$。各项非负，可以交换求和：
$$\nu((0,\beta])=\sum_{a\ge1}\ \sum_{q\ge a/\beta}g_a(q)\,q^{-4},\qquad g_a(q):=\mu^2(q)\Bigl(\frac q{\varphi(q)}\Bigr)^4\mathbf 1_{(q,a)=1}.$$

(ii) $g_a$ 的均值。$g_a$ 是积性函数，$g_a(p)=f_p\mathbf 1_{p\nmid a}$，且 $k\ge2$ 时 $g_a(p^k)=0$。
令 $h_a:=g_a*\mu$，则 $h_a(p)=g_a(p)-1$，$h_a(p^2)=-g_a(p)$，$k\ge3$ 时 $h_a(p^k)=0$。
由 $f_p-1\le30/p$ 和 $f_p\le16$，对 $\sigma>1/2$ 有
$$\sum_d|h_a(d)|d^{-\sigma}\le\prod_{p\mid a}(1+p^{-\sigma})\prod_p\bigl(1+30p^{-1-\sigma}+16p^{-2\sigma}\bigr)\le\tau(a)B_\sigma,\qquad B_\sigma<\infty.$$
于是 $G_a(x):=\sum_{q\le x}g_a(q)=\sum_{d\le x}h_a(d)\lfloor x/d\rfloor=c(a)x+R_a(x)$，其中
$$c(a):=\sum_d\frac{h_a(d)}d=\prod_p\Bigl(1-\frac1p\Bigr)\Bigl(1+\frac{g_a(p)}p\Bigr)=\kappa_4\prod_{p\mid a}\lambda_p,\qquad |R_a(x)|\le2\tau(a)B_\sigma x^\sigma\quad(x\ge1).$$
余项的估计：$|x\sum_{d>x}h_a(d)/d|$ 和 $\sum_{d\le x}|h_a(d)|$ 都不超过 $x^\sigma\sum_d|h_a(d)|d^{-\sigma}$。

(iii) 分部求和。对 $Q\ge1$，
$$\sum_{q\ge Q}g_a(q)q^{-4}=-G_a(Q^-)Q^{-4}+4\int_Q^\infty G_a(t)t^{-5}dt=\frac{c(a)}{3Q^3}+O\bigl(\tau(a)B_\sigma Q^{\sigma-4}\bigr).$$
取 $Q=a/\beta$，得内层和为 $\dfrac{c(a)\beta^3}{3a^3}+O\bigl(\tau(a)(\beta/a)^{4-\sigma}\bigr)$。

(iv) 对 $a$ 求和，取 $\sigma=1/2+\varepsilon$：
$$\nu((0,\beta])=\frac{\beta^3}3\sum_{a\ge1}\frac{c(a)}{a^3}+O\Bigl(\beta^{7/2-\varepsilon}\sum_a\tau(a)a^{-7/2+\varepsilon}\Bigr).$$
而
$$\sum_a\frac{c(a)}{a^3}=\kappa_4\sum_a a^{-3}\prod_{p\mid a}\lambda_p=\kappa_4\prod_p\Bigl(1+\lambda_p\sum_{k\ge1}p^{-3k}\Bigr)=K'.\qquad\blacksquare$$

**推论 1.1.** 对 $W$ 如上和 $0<\theta\le1/8$：
$$\int w_\theta\,d\nu=K'\theta^3\!\int W(t)t^2dt+O_{\varepsilon,W}(\theta^{7/2-\varepsilon});$$
同理
$$\int\frac{w_\theta}{\sin^2\pi x}d\nu=K'\!\int\frac{w_\theta(x)x^2}{\sin^2\pi x}dx+O(\theta^{3/2-\varepsilon})。$$
（对 $\nu((0,\theta t])$ 用 Stieltjes 分部积分。）

[数值] 收敛慢：$\nu((0,\beta])/(K'\beta^3/3)$ 在 $\beta=0.005,0.002,0.001$ 处为 1.195、1.058、0.960。
原因是端点附近单个分母的权重 $(q/\varphi(q))^4$ 可以很大，例如 $q=210$ 时为 366。窄带上按带平均后，偏差只有几个百分点（§5.1 表中 $\nu/\text{smooth}$ 一列）。引理 2 用的是精确的 $\nu$，不受影响。

## 3. 引理 2：分辨得开的带

**引理 2.** 设 $\Phi$、$W$、$\delta$ 如 §1，$0<\varepsilon<1/10$。存在 $N_1=N_1(\varepsilon,\Phi,W)$，使得对 $N\ge N_1$ 和 $N^{-1/2+3\varepsilon}\le\theta\le1/8$，
$$\mathcal E_N(\theta)=N\|\Phi\|_2^2\int w_\theta\,d\nu+O_{\varepsilon,\Phi,W}\bigl(N^{1-\varepsilon}\theta^3\bigr).$$
由推论 1.1，主项 $\asymp N\theta^3$，所以这是相对误差 $O(N^{-\varepsilon})$ 的渐近式。

**证明.** 记 $I:=[\theta,(1+\delta)\theta]\supset\operatorname{supp}w_\theta$，$Q:=N^{1/2-\varepsilon}$，权 $\omega_q:=\mu^2(q)\varphi(q)^{-2}$。

(a) 点表示。对每个 $q\ge2$，由 Poisson 求和，
$$T_q(x):=\sum_n\Phi(n/N)c_q(n)e(nx)=N\sum_{r\in\mathbb Z,\,(r,q)=1}\widehat\Phi\bigl(N(r/q-x)\bigr),$$
关于 $r$ 绝对收敛。另一方面，设 $\operatorname{supp}\Phi\subset(0,C_\Phi]$，则 $|T_q(x)|\le\|\Phi\|_\infty\sum_{n\le C_\Phi N}(q,n)\le C_\Phi\|\Phi\|_\infty N\tau(q)$。
所以 $F_N=\sum_{q\ge2}\omega_qT_q$，关于 $q$ 绝对收敛。

拆成 $F_N=F_{\le}+F_{>}$，分别取 $q\le Q$ 和 $q>Q$ 的项。

(b) $F_\le$ 的对角部分。记 $X_{\le}:=\{r/q:2\le q\le Q,(r,q)=1\}$，则
$$\int|F_\le|^2w_\theta=N^2\sum_{y,y'\in X_\le}\omega_y\omega_{y'}\int\widehat\Phi(N(y-x))\overline{\widehat\Phi(N(y'-x))}w_\theta(x)\,dx.$$
$|\widehat\Phi|^2$ 是偶函数，所以 $\int|\widehat\Phi(N(y-x))|^2w_\theta(x)dx=N^{-1}\bigl(\|\Phi\|_2^2w_\theta(y)+O(\|W''\|_\infty\theta^{-2}N^{-2})\bigr)$：一阶项因对称消失。
落在 $I$ 附近的点 $y=a/q$ 满足 $a\ge1$、$a<q/2$，与 $\nu$ 的原子一一对应，且 $\omega_y^2=\mu^2(q)\varphi(q)^{-4}$。
所以对角部分为 $N\|\Phi\|_2^2\int w_\theta\,d\nu_{\le Q}+O(\theta/N)$，其中 $\nu_{\le Q}$ 是 $\nu$ 只取 $q\le Q$ 的部分。

(c) $F_\le$ 的非对角部分。对不同的 $y,y'\in X_\le$，有 $|y-y'|\ge1/(qq')\ge Q^{-2}=N^{-1+2\varepsilon}$。由 $|\widehat\Phi(u)|\ll_A(1+|u|)^{-A}$，
$$\Bigl|\int\widehat\Phi(N(y-x))\overline{\widehat\Phi(N(y'-x))}w_\theta\Bigr|\ll_A N^{-1}(1+N|y-y'|)^{-A}(1+N\operatorname{dist}(y,I))^{-A}\le N^{-1-\varepsilon A}(1+N|y-y'|)^{-A/2}(1+N\operatorname{dist}(y,I))^{-A}.$$
又有 $\sum_{y'}\omega_{y'}(1+N|y-y'|)^{-A/2}\ll\sum_{q\le Q}\omega_q(1+q/N)\ll1$，以及 $\sum_y\omega_y(1+N\operatorname{dist}(y,I))^{-A}\ll|I|\log Q+1$。
所以非对角部分 $\ll_A N^{1-\varepsilon A}\log N$；取 $A$ 足够大，它 $\le N^{-10}$。

(d) 截断的对角和。$a/q\in I$ 且 $q>Q$ 时，$a\ge\theta Q\ge N^{2\varepsilon}$。由 (iii)，
$$\nu_{>Q}(I)\le\sum_{a\ge\theta Q}\ \sum_{q\ge a/((1+\delta)\theta)}g_a(q)q^{-4}\ll\sum_{a\ge\theta Q}\tau(a)\Bigl(\frac{2\theta}a\Bigr)^3\ll\theta^3(\theta Q)^{-2+\varepsilon}\le\theta^3N^{-3\varepsilon}.$$

(e) 尾部 $F_>$。按 $q\in(R,2R]$ 分二进块 $F_R$，$Q\le R<N^3$。$q>N^3$ 的部分按 (a) 的逐项界为 $\ll N\sum_{q>N^3}\tau(q)\varphi(q)^{-2}\ll N^{-2+\varepsilon}$。
块内的点 $Y_R:=\{r/q:R<q\le2R\}$ 两两相距 $\ge(4R)^{-2}$，所以长为 $1/N$ 的区间里至多 $1+4R^2/N$ 个。由 $\omega_q\ll(\log\log R)^2R^{-2}$ 和正性，
$$\int_I|F_R|^2\le N^2\!\!\sum_{y,y'\in Y_R}\omega_y\omega_{y'}\!\int_I|\widehat\Phi(N(y-x))\widehat\Phi(N(y'-x))|\,dx\ll(\log\log R)^2\Bigl(\frac N{R^2}+1\Bigr)\Bigl(|I|+\frac1N+\frac1R\Bigr).$$
最后一个因子用了 $\sum_{R<q\le2R}q\varphi(q)^{-2}\ll1$ 和 $\sum_{R<q\le2R}\varphi(q)^{-2}\ll R^{-1}$。
对 $R$ 求和，再对至多 $4\log_2N$ 个块用 Cauchy–Schwarz：
$$\|F_>\|_{L^2(I)}^2\ll(\log N)(\log\log N)^2\bigl(\theta N^{2\varepsilon}+N^{-1/2+3\varepsilon}\bigr)\ll N\theta^3\cdot N^{-3\varepsilon}.$$
最后一步用了 $\theta\ge N^{-1/2+3\varepsilon}$：$\theta N^{2\varepsilon}/(N\theta^3)\le N^{-4\varepsilon}$，$N^{-1/2+3\varepsilon}/(N\theta^3)\le N^{-6\varepsilon}$。

(f) 合并。由 $|\,\|F_\le+F_>\|-\|F_\le\|\,|\le\|F_>\|$（在 $L^2(w_\theta\,dx)$ 中），
$$\mathcal E_N(\theta)=N\|\Phi\|_2^2\int w_\theta d\nu+O\bigl(N\theta^3N^{-3\varepsilon}+N\theta^3N^{-3\varepsilon/2}\bigr)。\qquad\blacksquare$$

**推论 2.1（放大律的算术部分）.** 在同样的条件下，把 $W(t)$ 换成 $W(t)(\pi\theta t)^2/\sin^2(\pi\theta t)$。对 $\theta\le1/8$ 这仍是光滑的带权，导数界一致。于是
$$\frac1{2N\|\Phi\|_2^2}\int|F_N(x)|^2\frac{w_\theta(x)}{\sin^2\pi x}dx=\frac{K'}2\int\frac{w_\theta(x)x^2}{\sin^2\pi x}dx\,\bigl(1+O(N^{-\varepsilon})+O(\theta^{1/2-\varepsilon})\bigr).$$
即 §1 末尾那个加窗的 $\mathrm{MS}_{\rm arith}$，在 $h\ge\pi N^{1/2+3\varepsilon}$ 的带里严格等于放大律的值。

## 4. 命题 3：对一切带的弱上界

**命题 3.** 设 $\Phi$、$W$ 如 §1，$c>0$。对 $N\ge3$ 和 $N^{-1+c}\le\theta\le1/8$，
$$\mathcal E_N(\theta)\ll_{\Phi,W,c}(\log N)(\log\log N)^2\bigl(N\theta^3+\theta\log N\bigr).$$

**证明.** 同引理 2 的 (e)，只是对所有二进块 $R\ge(6\theta)^{-1}$ 都用正性界。
- 分母更小的块，在 $I$ 的 $\theta$ 邻域内没有点（$a\ge1$ 迫使 $q\ge1/(3\theta)$）。它们的贡献由 $(1+N\theta)^{-A}\le N^{-cA}$ 控制。
- 对 $R\ge(6\theta)^{-1}$ 求和：$\sum_R(N/R^2+1)(|I|+1/N+1/R)\ll N\theta^3+\theta\log N$。
- 块数 $\ll\log N$，用 Cauchy–Schwarz。$\blacksquare$

推论：$z\le1$ 时 $\mathcal E_N(\theta)\ll(\log N)^2(\log\log N)^2\theta$。换算成放大律的记法：
- 算术部分的带均方 $\ll(\log N)^2(\log\log N)^2/h$；
- 随机部分是 $\Delta h\,L^2/(\pi h^2)$，其中 $\Delta h=\delta h$；
- 所以 $\mathcal A^2-1\ll(\log N/L)^2(\log\log N)^2/\delta$。

$h=N^c$ 时，这是 $O_c((\log\log N)^2/\delta)$：有界到 $\log\log$ 的量级，但不趋于 0。

## 5. 分辨不开的带

### 5.1 数值

脚本 arith_lemma_check.py，$\Phi$ 取 $[1,2]$ 上的光滑鼓包，带取 1/8 八度的锐带 $[\theta,2^{1/8}\theta]$，$\nu(I)$ 精确枚举。
下表是 $N_0\in\{10^6,10^7\}$ 上的比值 $\mathcal E/\mathcal D$，按 $z$ 分组取中位数，只用带内至少 20 个网格点的带。$N_0=10^5$ 的结果在输出文件里，结论相同。

| $z$ | $N_0=10^6$ | $N_0=10^7$ |
|---|---|---|
| $[0.02,0.04)$ | | 0.057 |
| $[0.04,0.07)$ | 0.065 | 0.044 |
| $[0.07,0.10)$ | 0.118 | 0.123 |
| $[0.10,0.15)$ | 0.327 | 0.376 |
| $[0.15,0.20)$ | 0.139 | 0.154 |
| $[0.20,0.30)$ | 0.375 | 0.335 |
| $[0.30,0.45)$ | 0.512 | 0.644 |
| $[0.45,0.70)$ | 0.528 | 0.504 |
| $[0.70,1.0)$ | 0.831 | 0.870 |
| $[1.0,1.5)$ | 0.966 | 0.885 |
| $[1.5,2.2)$ | 0.955 | 0.960 |
| $[2.2,3.3)$ | 0.981 | 0.979 |
| $[3.3,5)$ | 0.992 | 0.988 |
| $[5,8)$ | 0.993 | 0.995 |
| $[8,12)$ | 0.998 | 0.997 |
| $[12,20)$ | 0.998 | 0.999 |
| $[20,40)$ | 0.9994 | 0.9995 |
| $[40,80)$ | 0.9996 | 0.9999 |
| $[80,200)$ | 1.0000 | 1.0000 |

- [数值] 分辨得开的一侧：$z>2$ 的 123 带上，$(1-\mathcal E/\mathcal D)z^2$ 的中位数为 0.198，四分位 0.10–0.47。偏离按 $z^{-2}$ 收敛，与引理 2 一致。
- [数值] 分辨不开的一侧：$N_0\in\{10^6,10^7\}$、$z<0.5$ 的 66 带上做最小二乘，
  $$\log(\mathcal E/\mathcal D)=0.335+1.001\log z,$$
  斜率标准差 0.076。$\mathcal E/(\mathcal Dz)$ 的几何平均 1.40，中位数 1.29，四分位 0.87–2.02。单带散布大（残差约 1.8 倍），因为窄带在 $\theta$ 方向只覆盖约 $\delta h/\pi$ 个独立样本。
- [数值] 独立检验：$N_0=2\cdot10^7$，$n\in[2\cdot10^7,4\cdot10^7]$，预测先登记在 rs_maier.md，三条都对（arith_lemma_check2_out.txt）。
  - $z\in[0.02,0.5)$ 的 37 带：斜率 $1.075\pm0.098$，$\mathcal E/(\mathcal Dz)$ 的几何平均 1.33；
  - $z\in[2,50)$：$(1-\mathcal E/\mathcal D)z^2$ 的中位数 0.216；$z\ge20$ 的 45 带，$\mathcal E/\mathcal D\in[0.99875,1.00089]$；
  - $z\in[0.7,1.5)$：中位数 0.889。
- 与第二期的对照：bs_arithsplit 在 $D_6$ 上用 $y=\log N$ 的 Hann 带通，$h_c=1334,1633,1781$ 三带的实测/公式为 0.231、0.287、0.317。
  以十进段的几何中点 $N\approx3.16\cdot10^6$ 算，这三带的 $z$ 为 0.24、0.29、0.32。

### 5.2 启发：为什么是 $z$

固定分子 $a$。带里的分数 $a/q$ 的分母在 $Q_a=a/\theta$ 附近，相邻两个相距 $a/q^2\approx\theta^2/a$。
宽 $1/N$ 的窗口里有 $M_a\approx a/(N\theta^2)=a/z^2$ 个连续分母。$z\ll1$ 时 $M_a\gg1$，分辨不开。

写 $\omega_q=Q_a^{-2}v_q$，其中 $v_q:=\mu^2(q)(q/\varphi(q))^2\mathbf 1_{(q,a)=1}$，记 $\bar v$ 为其均值。

- 常数部分 $\bar v$ 给出 $\widehat\Phi$ 的 Riemann 和，主项正比于 $\int\widehat\Phi=\Phi(0)=0$。Poisson 对偶频率落在 $\Phi$ 的支集 $[1,2]$ 之外（$z^2<a/2$ 时），所以这一部分可以忽略。
- 剩下的是 $v_q-\bar v$ 经过核 $\widehat\Phi(\cdot\,s_a)$ 平滑后的窗口和，$s_a:=z^2/a$。这个核在 $q$ 的频率空间里通过 $[s_a,2s_a]$。
- $\mu^2$ 的谱测度在 $0$ 附近的密度 $\asymp|\beta|^{1/2}$：原子在 $b/d^2$，权重约 $d^{-4}$。这正是下面这件事的谱表述：无平方因子数在长为 $H$ 的短区间里，方差 $\asymp H^{1/2}$。
  $(q/\varphi(q))^2$ 和互素条件的原子在小分母处，对 $0$ 附近的贡献是 $O(\beta^2)$。
- 所以带能量 $\asymp s_a^{-1/2}$；若权重是独立的，对角和 $\asymp s_a^{-1}$。两者之比 $\asymp s_a^{1/2}=z/\sqrt a$。对 $a$ 加权求和后得 $\mathcal E/\mathcal D\approx c_*z$。

[启发] $c_*$ 由 $\mu^2$ 谱密度的常数、$v_q$ 的二阶矩和 $\Phi$ 的形状决定，可以写成显式的 Euler 乘积，尚未算出。数值 $c_*\approx1.3$–$1.4$。

### 5.3 文献，以及要证明的是什么

把 5.2 变成定理，需要下面这类结果：对每个 $a$，在 $x\in[Q_a,(1+\delta)Q_a]$ 上平均
$$\Bigl|\sum_q(v_q-\bar v)\,k\bigl((q-x)s_a\bigr)\Bigr|^2,\qquad k=\widehat\Phi,$$
其上界为 $\ll s_a^{-1/2-\delta}$。

**文献**（定理陈述读自 arXiv 的 HTML 版，由取网页的子代理转述并引原式；中间几节的证明没有读）
- [文献] R. R. Hall，Squarefree numbers on short intervals，Mathematika 29 (1982)，no. 1，7–17，doi:10.1112/S0025579300012110。
  - 原文在付费墙后，没有读到。
  - 下一篇论文转述：Hall 证明了下面的渐近式在 $H\le X^{2/9-\varepsilon}$ 上成立。
- [文献] O. Gorodetsky，K. Matomäki，M. Radziwiłł，B. Rodgers，On the variance of squarefree integers in short intervals and arithmetic progressions，Geom. Funct. Anal. 31 (2021)，111–149，arXiv:2006.04060。
  - 定理 1：对 $\varepsilon\in(0,1/100)$、$X\ge1$、$1\le H\le X^{6/11-\varepsilon}$，
    $$\frac1X\int_X^{2X}\Bigl|\sum_{x<m\le x+H}\mu^2(m)-\frac{6H}{\pi^2}\Bigr|^2dx=C\sqrt H+O_\varepsilon\bigl(H^{1/2-\varepsilon/16}\bigr),\qquad C=\frac{\zeta(3/2)}{\pi}\prod_p\Bigl(1-\frac3{p^2}+\frac2{p^3}\Bigr).$$
    在 Lindelöf 假设下，范围是 $H\le X^{2/3-\varepsilon}$。
  - 定理 3：黎曼假设成立，当且仅当对每个 $\varepsilon\in(0,1/100)$ 和 $1\le H\le X^{1-\varepsilon}$，上式左边对每个 $\delta>0$ 都 $\ll_{\varepsilon,\delta}H^{1/2+\delta}$。两个方向都在第 8 节证明。
  - 文中称 $H=X^{1/2}$ 是逐个移位处理的自然门槛，定理 1 越过它靠的是误差项之间的额外相消。文中没有光滑窗或带乘性权重的短区间版本。
- [文献] P. Darbar，M. K. Das，The variance of a general class of multiplicative functions in short intervals，arXiv:2208.13238，v2，未列期刊。
  - 处理形如 $1*_kh$ 的一类函数，含 $\mu^2$；黎曼假设下给出 $H\le X^{1-\varepsilon}$ 上的上界。
  - 我们的 $\mu^2(q)(q/\varphi(q))^2$ 不在这个函数类里：素数平方处的值对不上。

**换到本问题**。固定分子 $a$，方差里的 $H$ 对应 $M_a=a/z^2$，$X$ 对应 $Q_a=a/\theta=a\sqrt N/z$。
- 无条件的 $6/11$ 范围：$a=1$ 时化为 $z\ge N^{-3/16+\varepsilon'}$，即 $h\ge\pi N^{5/16+\varepsilon'}$。
- Hall 的 $2/9$ 范围对应 $h\ge\pi N^{7/16+\varepsilon'}$。
- 黎曼定理下的全范围 $H\le X^{1-\varepsilon}$：$a=1$ 时化为 $z\ge N^{-1/2+\varepsilon'}$，即 $h\ge N^{\varepsilon'}$，覆盖所有带。

**目标命题**（未证）。在黎曼定理下，对每个 $\delta,\varepsilon>0$ 和一切 $h\ge N^{\varepsilon}$ 的带，$\mathcal E\ll_{\delta,\varepsilon}z^{1-\delta}\mathcal D$。由此 $h\le T_b$ 的带里，算术部分 $\ll c^2x^2z^{1-\delta}=O(\log^{-5+\delta}N)$。

需要的四步：
1. 把 GMRR 定理 3 中"黎曼假设 ⟹ 方差 $\ll H^{1/2+\delta}$"推广到 $v_q=\mu^2(q)(q/\varphi(q))^2\mathbf 1_{(q,a)=1}$，并对 $a$ 一致。
   - 它的 Dirichlet 级数是
     $$\frac{\zeta(s)}{\zeta(2s)}\prod_{p\mid a}(1+p^{-s})^{-1}\prod_{p\nmid a}\Bigl(1+\frac{(f_2(p)-1)p^{-s}}{1+p^{-s}}\Bigr),\qquad f_2(p):=\Bigl(\frac p{p-1}\Bigr)^2.$$
     后一个乘积在 $\Re s>0$ 绝对收敛，因为 $f_2(p)-1\sim2/p$。
   - GMRR 的证明靠的正是 $1/\zeta(2s)$ 这个因子和黎曼假设下 $\sum_{d\sim D}\mu(d)d^{-1-2it}\ll D^{-1/2+\delta}$ 这个界，所以有希望照搬。需要逐行核对他们的第 8.1 节。
2. 由所有 $H$ 上的锐窗方差界，推出光滑带通核下的能量界。
   - 带通核在 $q$ 的频率空间里支撑在 $[s,2s]$；取 $H=1/(4s)$，锐窗的传递函数在这一段上 $\gg H^2$。
   - 所以带通能量 $\ll s^2\max|\widehat k|^2\cdot\mathrm{Var}_H\ll H^{1/2+\delta}=s^{-1/2-\delta}$。这一步是初等的。
3. 对分子 $a$ 用三角不等式求和。$\sqrt{\mathcal D_a}$ 按 $a^{-3/2}$ 衰减，和收敛。
4. $q\mapsto a/q$ 在窗口内的线性化误差：窗口内相位偏离线性的量为 $\asymp1/(N\theta)=\pi/h$，可以忽略。

这四步都还没做。第 1 步是主要的工作量和风险所在。

## 6. 对原题的意义

- [已证] $h\ge\pi N^{1/2+3\varepsilon}$ 的带里，奇异级数部分的带能量严格等于放大律给的值。这是算术相干显著的一段，$x\gg1$。
- [已证，弱] 一切带里，$\mathcal A^2-1\ll(\log\log N)^2/\delta$（$h\ge N^c$）。
- [启发 + 数值] $h\lesssim\pi\sqrt N$ 的带里，算术部分约为放大律值的 $c_*z$ 倍。所以 rs_maier.md 条目"BS2 律的后续"(4) 里的 $\mathcal A^2-1\le c^2x^2=O(\log^{-4}N)$ 在 $h\le T_b$ 上是高估。
  更准确的启发值是 $c^2x^2\cdot c_*z=O(\log^{-5}N)$。在黎曼定理下，这一项有希望严格证明：推广 GMRR 定理 3，见 §5.3 的四步。
- 放大律的另一半，即随机部分等于 GUE 水平，依赖零点对相位独立（四点关联），本文件不涉及。缺口照旧：$q=1$ 的弧上、零点在 $\alpha>1$ 处的上界。

## 7. 未解决的问题

1. §5.3 第 1 步：把 GMRR 定理 3（黎曼假设 ⟹ 全范围方差 $\ll H^{1/2+\delta}$）推广到 $\mu^2(q)(q/\varphi(q))^2\mathbf 1_{(q,a)=1}$，对 $a$ 一致。做成后连同第 2–4 步，得到黎曼定理下一切 $h\ge N^\varepsilon$ 的带上 $\mathcal E\ll z^{1-\delta}\mathcal D$。
2. 无条件的渐近式 $\mathcal E\sim c_*z\,\mathcal D$：需要 GMRR 定理 1 的加权版本，按其 $6/11$ 范围可覆盖 $h\ge\pi N^{5/16+\varepsilon}$。
3. $c_*$ 的显式公式，应是 GMRR 常数 $C=\frac{\zeta(3/2)}\pi\prod_p(1-3p^{-2}+2p^{-3})$ 的加权类比。形状在 $N_0=2\cdot10^7$ 上已独立检验过。
4. 命题 3 的 $\log$ 损失来自对二进块用 Cauchy–Schwarz 和最大权重。改进它不影响结论的形状。
